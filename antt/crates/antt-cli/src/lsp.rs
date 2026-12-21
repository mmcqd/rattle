// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Interactive surface-language extension for `antt lsp` (completion, code actions, and the
//! `$/antt/*` proof-assistant protocol).

use antt_elab::ide::{Edit, Surface, SurfaceAnalysis};
use antt_elab::report::{Goal, HcomInfo, constraint_text, goal_json};
use antt_elab::session::Computing;
use antt_ide::{Analysis, DefSite, Span, TokenKind};
use antt_lsp::server::{INVALID_PARAMS, INVALID_REQUEST, diagnostics_json, path_to_uri};
use antt_lsp::{Context, DocView, Extension, LineIndex, RpcError};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// Caches contents of external files referenced by [`DefSite::OtherFile`], invalidated by `(mtime, len)`.
#[derive(Default)]
struct FileCache {
    entries: BTreeMap<PathBuf, (Option<(SystemTime, u64)>, String)>,
}

impl FileCache {
    fn range_json(&mut self, path: &Path, start: usize, end: usize) -> Value {
        let stamp = std::fs::metadata(path)
            .ok()
            .and_then(|m| Some((m.modified().ok()?, m.len())));
        let cached_matches = self
            .entries
            .get(path)
            .is_some_and(|(s, _)| s.is_some() && *s == stamp);
        if !cached_matches {
            match std::fs::read_to_string(path) {
                Ok(text) => {
                    self.entries.insert(path.to_path_buf(), (stamp, text));
                }
                Err(_) => {
                    self.entries.remove(path);
                    return json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}});
                }
            }
        }
        match self.entries.get(path) {
            Some((_, text)) => LineIndex::new(text).range_json(start, end),
            None => {
                json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}})
            }
        }
    }
}

/// Serves interactive surface-language requests atop `antt-lsp`'s core protocol loop.
pub(crate) struct SurfaceExtension<'a> {
    surface: &'a Surface,
    file_cache: FileCache,
}

impl<'a> SurfaceExtension<'a> {
    pub(crate) fn new(surface: &'a Surface) -> Self {
        Self {
            surface,
            file_cache: FileCache::default(),
        }
    }

    fn surface_at<'c>(
        ctx: &'c mut Context<'_, '_>,
        params: &'c Value,
    ) -> Result<(DocView<'c>, &'c SurfaceAnalysis, u32), RpcError> {
        let Some((doc, offset)) = ctx.doc_at(params)? else {
            return Err((
                INVALID_REQUEST,
                "document is not an analyzed AnTT surface file".to_owned(),
            ));
        };
        let Some(sa) = doc
            .analysis
            .as_any()
            .and_then(|a| a.downcast_ref::<SurfaceAnalysis>())
        else {
            return Err((
                INVALID_REQUEST,
                format!("{} is not an analyzed AnTT surface document", doc.uri),
            ));
        };
        Ok((doc, sa, offset))
    }

    fn completion(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let Ok((doc, sa, offset)) = Self::surface_at(ctx, params) else {
            return Ok(json!([]));
        };
        let prefix = identifier_prefix(doc.text, offset as usize);
        let mut seen = BTreeSet::new();
        let mut prefix_items = Vec::new();
        let mut contains_items = Vec::new();
        for (name, kind) in sa.names_at(offset) {
            let is_prefix = prefix.is_empty() || name.starts_with(prefix);
            if !is_prefix && !name.contains(prefix) {
                continue;
            }
            if !seen.insert(name.clone()) {
                continue;
            }
            let item = json!({
                "label": name,
                "kind": completion_item_kind(kind),
                "detail": token_kind_label(kind),
            });
            if is_prefix {
                prefix_items.push(item);
                if prefix_items.len() >= 150 {
                    break;
                }
            } else if contains_items.len() < 150 {
                contains_items.push(item);
            }
        }
        let remaining = 150usize.saturating_sub(prefix_items.len());
        prefix_items.extend(contains_items.into_iter().take(remaining));
        Ok(Value::Array(prefix_items))
    }

    fn code_action(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let Some(uri) = params["textDocument"]["uri"].as_str() else {
            return Ok(json!([]));
        };
        let start = &params["range"]["start"];
        let (Some(line), Some(character)) = (start["line"].as_u64(), start["character"].as_u64())
        else {
            return Ok(json!([]));
        };
        let Ok(raw_text) = ctx.text(uri) else {
            return Ok(json!([]));
        };
        let offset = LineIndex::new(raw_text).offset(line as u32, character as u32) as u32;
        let Ok(Some(doc)) = ctx.doc_at_offset(uri, offset) else {
            return Ok(json!([]));
        };
        let Some(sa) = doc
            .analysis
            .as_any()
            .and_then(|a| a.downcast_ref::<SurfaceAnalysis>())
        else {
            return Ok(json!([]));
        };
        let Some(goal) = innermost_goal(sa, offset) else {
            return Ok(json!([]));
        };
        let hole_text = doc
            .text
            .get(goal.span.start as usize..goal.span.end as usize)
            .unwrap_or("");
        let pos_arg = json!({"uri": uri, "position": {"line": line, "character": character}});
        let can_split = !fast_splittable_vars(sa, goal, hole_text).is_empty();
        let mut actions = vec![
            json!({
                "title": "AnTT: Refine hole",
                "kind": "refactor.rewrite",
                "command": {"title": "Refine", "command": "antt.refine", "arguments": [pos_arg]}
            }),
            json!({
                "title": "AnTT: Auto (proof search)",
                "kind": "quickfix",
                "command": {"title": "Auto", "command": "antt.auto", "arguments": [pos_arg]}
            }),
            json!({
                "title": "AnTT: Solve hole",
                "kind": "quickfix",
                "command": {"title": "Solve", "command": "antt.solve", "arguments": [pos_arg]}
            }),
        ];
        if can_split {
            actions.push(json!({
                "title": "AnTT: Case split variable…",
                "kind": "refactor.rewrite",
                "command": {"title": "Split", "command": "antt.split", "arguments": [pos_arg]}
            }));
        }
        let probe = probe_inner(hole_text);
        let is_probe = probe.is_some();
        let probe_non_empty = probe.is_some_and(|inner| !inner.trim().is_empty());
        if !is_probe {
            actions.push(json!({
                "title": "AnTT: Open hole for editing ({!  !})",
                "kind": "refactor.rewrite",
                "command": {"title": "Open {!  !}", "command": "antt.openHole", "arguments": [pos_arg]}
            }));
        }
        if !goal.boundary.is_empty() {
            actions.push(json!({
                "title": "AnTT: Introduce hcom for boundary",
                "kind": "refactor.rewrite",
                "command": {"title": "Introduce hcom", "command": "antt.introHcom", "arguments": [pos_arg]}
            }));
        }
        if probe_non_empty {
            actions.push(json!({
                "title": "AnTT: Synthesize helper signature",
                "kind": "refactor.extract",
                "command": {"title": "Helper", "command": "antt.helper", "arguments": [pos_arg]}
            }));
        }
        Ok(Value::Array(actions))
    }

    fn state(&mut self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        let span_fn = |s: antt_elab::span::Span| {
            json!({
                "bytes": [s.start, s.end],
                "range": idx.range_json(s.start as usize, s.end as usize),
            })
        };

        let all_goals: Vec<&Goal> = sa.goals().collect();
        let mut active_goal_index: Option<usize> = None;
        let mut active_goal_len: u32 = u32::MAX;
        for (i, g) in all_goals.iter().enumerate() {
            let contains = g.span.start <= offset && offset <= g.span.end;
            let span_len = g.span.end.saturating_sub(g.span.start);
            if contains && span_len < active_goal_len {
                active_goal_index = Some(i);
                active_goal_len = span_len;
            }
        }

        let mut goals_json = Vec::with_capacity(all_goals.len());
        for (i, &g) in all_goals.iter().enumerate() {
            let is_active = active_goal_index == Some(i);
            let hole_text = doc
                .text
                .get(g.span.start as usize..g.span.end as usize)
                .unwrap_or("")
                .to_owned();
            let is_probe = probe_inner(&hole_text).is_some();
            let mut raw = goal_json(g, &span_fn);
            let splittable_vars = if is_active {
                fast_splittable_vars(sa, g, &hole_text)
            } else {
                Vec::new()
            };
            let interactive = if is_active {
                build_goal_interactive(&mut self.file_cache, doc.uri, &idx, sa, g)
            } else {
                empty_goal_interactive()
            };
            if is_active {
                scrub_boundary_metavars(g, &all_goals, &idx, &mut raw);
            }
            let hcom_net = if is_active {
                build_hcom_net(
                    &mut self.file_cache,
                    doc.uri,
                    doc.text,
                    &idx,
                    sa,
                    g,
                    &all_goals,
                )
            } else {
                None
            };

            goals_json.push(json!({
                "index": i,
                "id": g.id,
                "name": g.name,
                "range": idx.range_json(g.span.start as usize, g.span.end as usize),
                "isActive": is_active,
                "holeText": hole_text,
                "isProbe": is_probe,
                "splittableVars": splittable_vars,
                "goal": raw,
                "interactive": interactive,
                "hcomNet": hcom_net,
            }));
        }

        let cursor_info = sa.hover(offset).map(|h| {
            let (declared, instantiated) = h.shown();
            let computed = sa.computed_type(h.span, &declared).map(str::to_owned);
            let declared_names =
                shown_names_json(&mut self.file_cache, doc.uri, &idx, sa, offset, &declared);
            let instantiated_names = instantiated
                .as_deref()
                .map(|t| shown_names_json(&mut self.file_cache, doc.uri, &idx, sa, offset, t))
                .unwrap_or_default();
            json!({
                "range": idx.range_json(h.span.start as usize, h.span.end as usize),
                "declared": declared,
                "instantiated": instantiated,
                "computedType": computed,
                "context": h.context,
                "declaredNames": declared_names,
                "instantiatedNames": instantiated_names,
            })
        });

        let diagnostics = diagnostics_json(doc.uri, doc.text, doc.analysis, &[]);

        Ok(json!({
            "uri": doc.uri,
            "showImplicits": self.surface.implicits_shown(),
            "activeGoalIndex": active_goal_index,
            "goals": goals_json,
            "cursorInfo": cursor_info,
            "diagnostics": diagnostics,
        }))
    }

    fn refine(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        match self.surface.refine((&doc.path, doc.text), sa, offset) {
            Ok(edit) => Ok(json!({"ok": true, "edit": edit_json(&idx, edit)})),
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn split(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let variable = params["variable"]
            .as_str()
            .ok_or((INVALID_PARAMS, "missing variable".to_owned()))?;
        let idx = LineIndex::new(doc.text);
        match self
            .surface
            .split((&doc.path, doc.text), sa, offset, variable)
        {
            Ok(edit) => Ok(json!({"ok": true, "edit": edit_json(&idx, edit)})),
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn auto(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        match self.surface.auto((&doc.path, doc.text), sa, offset) {
            Ok(edit) => Ok(json!({"ok": true, "edit": edit_json(&idx, edit)})),
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn solve(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        match self.surface.solve((&doc.path, doc.text), sa, offset) {
            Ok(edits) => Ok(json!({
                "ok": true,
                "edits": edits.into_iter().map(|e| edit_json(&idx, e)).collect::<Vec<_>>(),
            })),
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn helper(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        match self.surface.helper((&doc.path, doc.text), sa, offset) {
            Ok(helper) => {
                let hole = innermost_goal(sa, offset).map(|g| g.span);
                let hole_range = hole.map(|s| idx.range_json(s.start as usize, s.end as usize));
                let insert_offset = find_decl_insert_offset(
                    doc.text,
                    hole.map_or(offset as usize, |s| s.start as usize),
                );
                Ok(json!({
                    "ok": true,
                    "signature": helper.signature,
                    "call": helper.call,
                    "holeRange": hole_range,
                    "insertPosition": idx.position_json(insert_offset),
                }))
            }
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn normal_form(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let uri = params["textDocument"]["uri"]
            .as_str()
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
        let raw_text = ctx.text(uri)?;
        let span = {
            let idx = LineIndex::new(raw_text);
            if let (Some(s), Some(e)) = (
                params.get("range").and_then(|r| r.get("start")),
                params.get("range").and_then(|r| r.get("end")),
            ) {
                let sl = s["line"].as_u64().unwrap_or(0) as u32;
                let sc = s["character"].as_u64().unwrap_or(0) as u32;
                let el = e["line"].as_u64().unwrap_or(u64::from(sl)) as u32;
                let ec = e["character"].as_u64().unwrap_or(u64::from(sc)) as u32;
                Span::new(idx.offset(sl, sc), idx.offset(el, ec))
            } else {
                let p = &params["position"];
                let (Some(l), Some(c)) = (p["line"].as_u64(), p["character"].as_u64()) else {
                    return Err((INVALID_PARAMS, "missing position or range".to_owned()));
                };
                let off = idx.offset(l as u32, c as u32);
                Span::new(off, off)
            }
        };
        let Some(doc) = ctx.doc_at_offset(uri, span.start)? else {
            return Err((
                INVALID_REQUEST,
                format!("{uri} is not an analyzed AnTT surface document"),
            ));
        };
        let Some(sa) = doc
            .analysis
            .as_any()
            .and_then(|a| a.downcast_ref::<SurfaceAnalysis>())
        else {
            return Err((
                INVALID_REQUEST,
                format!("{uri} is not an analyzed AnTT surface document"),
            ));
        };
        let idx = LineIndex::new(doc.text);
        let typed = params.get("expression").and_then(Value::as_str);
        let how = Computing {
            abstract_definitions: params
                .get("abstractDefinitions")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            proofs: params
                .get("proofs")
                .and_then(Value::as_bool)
                .unwrap_or(false),
        };
        match self
            .surface
            .normal_form((&doc.path, doc.text), sa, span, typed, how)
        {
            Ok(nf) => Ok(json!({
                "ok": true,
                "text": nf.text,
                "proofsLeft": nf.proofs_left,
                "cut": nf.cut.is_some(),
                "ofRange": nf.of.map(|s| idx.range_json(s.start as usize, s.end as usize)),
            })),
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn slice(&mut self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        let goal_id = params.get("goalId").and_then(Value::as_str);
        let target_goal = match goal_id {
            Some(id) => sa.goals().find(|g| g.id == id),
            None => innermost_goal(sa, offset),
        };
        let hole_span = target_goal
            .map(|g| Span::new(g.span.start as usize, g.span.end as usize))
            .unwrap_or_else(|| Span::new(offset as usize, offset as usize));
        let mut pins: Vec<(String, bool)> = Vec::new();
        if let Some(obj) = params.get("pins").and_then(Value::as_object) {
            for (k, v) in obj {
                if let Some(n) = v.as_u64() {
                    if n == 0 || n == 1 {
                        pins.push((k.clone(), n == 1));
                    }
                } else if let Some(s) = v.as_str()
                    && (s == "0" || s == "1")
                {
                    pins.push((k.clone(), s == "1"));
                }
            }
        }
        if pins.is_empty() {
            return Ok(json!({"ok": true, "results": []}));
        }
        match self
            .surface
            .slice_boundary((&doc.path, doc.text), sa, hole_span, goal_id, &pins)
        {
            Ok(sliced) => {
                let results: Vec<Value> = sliced
                    .into_iter()
                    .map(|(face_idx, term)| {
                        let names = shown_names_json(
                            &mut self.file_cache,
                            doc.uri,
                            &idx,
                            sa,
                            hole_span.start,
                            &term,
                        );
                        json!({
                            "idx": face_idx,
                            "term": term,
                            "names": names,
                            "evaluated": true,
                        })
                    })
                    .collect();
                Ok(json!({"ok": true, "results": results}))
            }
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn constraints(&self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let idx = LineIndex::new(doc.text);
        match self.surface.constraints((&doc.path, doc.text), sa, offset) {
            Ok(c) => {
                let solved: Vec<Value> = c
                    .solved
                    .into_iter()
                    .map(|(s, term)| {
                        json!({
                            "range": idx.range_json(s.start as usize, s.end as usize),
                            "term": term,
                        })
                    })
                    .collect();
                let waiting: Vec<Value> = c
                    .waiting
                    .iter()
                    .map(|w| {
                        json!({
                            "range": idx.range_json(w.site.start as usize, w.site.end as usize),
                            "text": constraint_text(w),
                            "lhs": w.lhs,
                            "rhs": w.rhs,
                            "under": w.under,
                        })
                    })
                    .collect();
                let blanks: Vec<Value> = c
                    .blanks
                    .into_iter()
                    .map(|(s, id)| {
                        json!({
                            "range": idx.range_json(s.start as usize, s.end as usize),
                            "id": id,
                        })
                    })
                    .collect();
                Ok(json!({
                    "ok": true,
                    "solved": solved,
                    "waiting": waiting,
                    "blanks": blanks,
                }))
            }
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn contents(&mut self, params: &Value, ctx: &mut Context<'_, '_>) -> Result<Value, RpcError> {
        let (doc, sa, offset) = Self::surface_at(ctx, params)?;
        let name = params.get("name").and_then(Value::as_str).unwrap_or("");
        let idx = LineIndex::new(doc.text);
        match self
            .surface
            .contents((&doc.path, doc.text), sa, offset, name)
        {
            Ok(members) => {
                let items: Vec<Value> = members
                    .into_iter()
                    .map(|m| {
                        json!({
                            "name": m.name,
                            "kind": token_kind_label(m.kind),
                            "declared": m.declared.map(|(t, _)| t),
                            "location": m.site.and_then(|s| def_site_location(&mut self.file_cache, doc.uri, &idx, &s)),
                        })
                    })
                    .collect();
                Ok(json!({"ok": true, "members": items}))
            }
            Err(why) => Ok(json!({"ok": false, "error": why})),
        }
    }

    fn toggle_implicits(
        &self,
        params: &Value,
        ctx: &mut Context<'_, '_>,
    ) -> Result<(Value, Vec<Value>), RpcError> {
        let next = params
            .get("show")
            .and_then(Value::as_bool)
            .unwrap_or(!self.surface.implicits_shown());
        self.surface.set_show_implicits(next);
        let notifications = ctx.reanalyze_all();
        Ok((json!({"showImplicits": next}), notifications))
    }
}

impl Extension for SurfaceExtension<'_> {
    fn capabilities(&self) -> Value {
        json!({
            "completionProvider": {
                "triggerCharacters": ["."]
            },
            "codeActionProvider": true,
        })
    }

    fn handle(
        &mut self,
        method: &str,
        params: &Value,
        ctx: &mut Context<'_, '_>,
    ) -> Option<Result<(Value, Vec<Value>), RpcError>> {
        let plain = |r: Result<Value, RpcError>| r.map(|v| (v, Vec::new()));
        Some(match method {
            "textDocument/completion" => plain(self.completion(params, ctx)),
            "textDocument/codeAction" => plain(self.code_action(params, ctx)),
            "$/antt/state" => plain(self.state(params, ctx)),
            "$/antt/refine" => plain(self.refine(params, ctx)),
            "$/antt/split" => plain(self.split(params, ctx)),
            "$/antt/auto" => plain(self.auto(params, ctx)),
            "$/antt/solve" => plain(self.solve(params, ctx)),
            "$/antt/helper" => plain(self.helper(params, ctx)),
            "$/antt/normalForm" => plain(self.normal_form(params, ctx)),
            "$/antt/slice" => plain(self.slice(params, ctx)),
            "$/antt/constraints" => plain(self.constraints(params, ctx)),
            "$/antt/contents" => plain(self.contents(params, ctx)),
            "$/antt/toggleImplicits" => self.toggle_implicits(params, ctx),
            _ => return None,
        })
    }
}

fn innermost_goal(sa: &SurfaceAnalysis, offset: u32) -> Option<&Goal> {
    sa.goals()
        .filter(|g| g.span.start <= offset && offset <= g.span.end)
        .min_by_key(|g| g.span.end.saturating_sub(g.span.start))
}

fn probe_inner(hole_text: &str) -> Option<&str> {
    hole_text.strip_prefix("{!")?.strip_suffix("!}")
}

/// Builds the structured `hcomNet` payload for an active hole inside a semantic [`HcomInfo`].
fn build_hcom_net(
    cache: &mut FileCache,
    uri: &str,
    text: &str,
    idx: &LineIndex<'_>,
    sa: &SurfaceAnalysis,
    active_goal: &Goal,
    all_goals: &[&Goal],
) -> Option<Value> {
    let g_span = active_goal.span;
    let (hcom, role, active_tube_idx): (&HcomInfo, &str, Option<usize>) = sa
        .hcoms()
        .iter()
        .filter_map(|h| {
            if h.cap.start <= g_span.start && g_span.end <= h.cap.end {
                return Some((h, "cap", None));
            }
            let tube_idx = h
                .tubes
                .iter()
                .position(|t| t.body.start <= g_span.start && g_span.end <= t.body.end)?;
            Some((h, "tube", Some(tube_idx)))
        })
        .min_by_key(|(h, _, _)| h.span.end.saturating_sub(h.span.start))?;

    if hcom.dims.is_empty() {
        return None;
    }

    let slice_ws = |s: antt_elab::span::Span| {
        collapse_ws(text.get(s.start as usize..s.end as usize).unwrap_or(""))
    };
    let from = slice_ws(hcom.from);
    let to = slice_ws(hcom.to);

    let cap_exact_hole = all_goals.iter().copied().find(|og| og.span == hcom.cap);
    let cap_inner_hole = cap_exact_hole.or_else(|| {
        all_goals
            .iter()
            .copied()
            .find(|og| hcom.cap.start <= og.span.start && og.span.end <= hcom.cap.end)
    });
    let cap_range = match cap_inner_hole {
        Some(og) => idx.range_json(og.span.start as usize, og.span.end as usize),
        None => idx.range_json(hcom.cap.start as usize, hcom.cap.end as usize),
    };
    let cap_json = json!({
        "text": slice_ws(hcom.cap),
        "isHole": cap_exact_hole.is_some(),
        "holeLabel": cap_inner_hole.map(goal_short_label),
        "isActive": role == "cap",
        "range": cap_range,
    });

    let tube_var = active_tube_idx
        .and_then(|i| hcom.tubes.get(i))
        .and_then(|t| t.binder.clone())
        .or_else(|| hcom.tubes.iter().find_map(|t| t.binder.clone()));

    let tubes_json: Vec<Value> = hcom
        .tubes
        .iter()
        .enumerate()
        .map(|(ti, t)| {
            let face = collapse_ws(&t.face);
            let (dim, val) = parse_const_face(&face);
            let exact_hole = all_goals.iter().copied().find(|og| og.span == t.body);
            let inner_hole = exact_hole.or_else(|| {
                all_goals
                    .iter()
                    .copied()
                    .find(|og| t.body.start <= og.span.start && og.span.end <= t.body.end)
            });
            let range = match inner_hole {
                Some(og) => idx.range_json(og.span.start as usize, og.span.end as usize),
                None => idx.range_json(t.body.start as usize, t.body.end as usize),
            };
            json!({
                "face": face,
                "dim": dim,
                "val": val,
                "binder": t.binder,
                "body": slice_ws(t.body),
                "isHole": exact_hole.is_some(),
                "holeLabel": inner_hole.map(goal_short_label),
                "isActive": active_tube_idx == Some(ti),
                "range": range,
            })
        })
        .collect();

    let decl_prefix = active_goal.id.split('/').next().unwrap_or("");
    let meta_to_hole = decl_meta_map(decl_prefix, all_goals, idx);
    let targets_json: Vec<Value> = hcom
        .boundary
        .iter()
        .filter_map(|bf| {
            let term = bf.term.as_ref()?;
            let face = collapse_ws(&bf.face);
            let (dim, val) = parse_const_face(&face);
            if let Some(head) = meta_head_token(&term.glued)
                && let Some((lbl, rng)) = meta_to_hole.get(head)
            {
                return Some(json!({
                    "face": face,
                    "dim": dim,
                    "val": val,
                    "term": "",
                    "names": [],
                    "unfilledHole": {"label": lbl, "range": rng},
                }));
            }
            if let Some(mh) = meta_application_head(&term.glued) {
                return Some(json!({
                    "face": face,
                    "dim": dim,
                    "val": val,
                    "term": mh,
                    "names": [],
                }));
            }
            let names = shown_names_json(cache, uri, idx, sa, hcom.span.start, &term.glued);
            Some(json!({
                "face": face,
                "dim": dim,
                "val": val,
                "term": term.glued,
                "names": names,
            }))
        })
        .collect();

    Some(json!({
        "key": format!("{decl_prefix}:{}", hcom.span.start),
        "role": role,
        "activeFace": active_goal.cofibration,
        "from": from,
        "to": to,
        "tubeVar": tube_var,
        "dims": hcom.dims,
        "cap": cap_json,
        "tubes": tubes_json,
        "targets": targets_json,
    }))
}

fn decl_meta_map(
    decl_prefix: &str,
    all_goals: &[&Goal],
    idx: &LineIndex<'_>,
) -> BTreeMap<String, (String, Value)> {
    let mut map = BTreeMap::new();
    for &og in all_goals {
        if og.id.split('/').next().unwrap_or("") != decl_prefix {
            continue;
        }
        if let Some(meta) = goal_meta_head(og) {
            let lbl = goal_short_label(og);
            let rng = idx.range_json(og.span.start as usize, og.span.end as usize);
            map.insert(meta, (lbl, rng));
        }
    }
    map
}

fn scrub_boundary_metavars(g: &Goal, all_goals: &[&Goal], idx: &LineIndex<'_>, raw: &mut Value) {
    let Some(arr) = raw["boundary"].as_array_mut() else {
        return;
    };
    if arr.is_empty() {
        return;
    }
    let decl_prefix = g.id.split('/').next().unwrap_or("");
    let meta_to_hole = decl_meta_map(decl_prefix, all_goals, idx);
    for entry in arr.iter_mut() {
        let glued = entry["term"]["glued"].as_str().unwrap_or("");
        if let Some(head) = meta_head_token(glued)
            && let Some((lbl, rng)) = meta_to_hole.get(head)
        {
            entry["unfilledHole"] = json!({"label": lbl, "range": rng});
        }
    }
}

fn fast_splittable_vars(sa: &SurfaceAnalysis, g: &Goal, hole_text: &str) -> Vec<String> {
    if probe_inner(hole_text).is_some_and(|inner| !inner.trim().is_empty()) {
        return Vec::new();
    }
    g.context
        .iter()
        .filter(|e| e.in_scope && e.kind.name() == "term" && e.name != "_" && e.value.is_none())
        .filter(|e| {
            let Some(ty) = e.ty.as_ref().map(|s| s.glued.trim()) else {
                return false;
            };
            if ty.is_empty() || has_top_level_op(ty, &["→", "->"]) {
                return false;
            }
            if has_top_level_op(ty, &["×"]) {
                return true;
            }
            let stripped = ty.trim_start_matches('(').trim_start();
            let head_offset = ty.len() - stripped.len();
            sa.names_shown(g.span.start, ty).into_iter().any(|n| {
                n.span.start as usize == head_offset
                    && matches!(n.kind, TokenKind::DataType | TokenKind::Record)
            })
        })
        .map(|e| e.name.clone())
        .collect()
}

fn has_top_level_op(s: &str, ops: &[&str]) -> bool {
    let mut depth: i32 = 0;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⦃' => depth += 1,
            ')' | ']' | '}' | '⦄' => depth = (depth - 1).max(0),
            _ if depth == 0 && ops.iter().any(|op| s[idx..].starts_with(op)) => return true,
            _ => {}
        }
    }
    false
}

fn empty_goal_interactive() -> Value {
    json!({
        "goalGlued": [],
        "goalNormal": [],
        "computed": [],
        "context": [],
        "boundary": [],
    })
}

fn build_goal_interactive(
    cache: &mut FileCache,
    uri: &str,
    idx: &LineIndex<'_>,
    sa: &SurfaceAnalysis,
    g: &Goal,
) -> Value {
    let at = g.span.start;
    let goal_glued = g
        .goal
        .as_ref()
        .map(|s| shown_names_json(cache, uri, idx, sa, at, &s.glued))
        .unwrap_or_default();
    let goal_normal = g
        .goal
        .as_ref()
        .and_then(|s| s.normal.as_deref())
        .map(|t| shown_names_json(cache, uri, idx, sa, at, t))
        .unwrap_or_default();
    let computed = g
        .computed
        .as_deref()
        .map(|t| shown_names_json(cache, uri, idx, sa, at, t))
        .unwrap_or_default();
    let context: Vec<Value> = g
        .context
        .iter()
        .map(|e| {
            let ty_names =
                e.ty.as_ref()
                    .map(|s| shown_names_json(cache, uri, idx, sa, at, &s.glued))
                    .unwrap_or_default();
            let val_names = e
                .value
                .as_ref()
                .map(|s| shown_names_json(cache, uri, idx, sa, at, &s.glued))
                .unwrap_or_default();
            json!({"type": ty_names, "value": val_names})
        })
        .collect();
    let boundary: Vec<Vec<Value>> = g
        .boundary
        .iter()
        .map(|f| {
            f.term
                .as_ref()
                .map(|s| shown_names_json(cache, uri, idx, sa, at, &s.glued))
                .unwrap_or_default()
        })
        .collect();

    json!({
        "goalGlued": goal_glued,
        "goalNormal": goal_normal,
        "computed": computed,
        "context": context,
        "boundary": boundary,
    })
}

fn shown_names_json(
    cache: &mut FileCache,
    uri: &str,
    idx: &LineIndex<'_>,
    sa: &SurfaceAnalysis,
    offset: u32,
    text: &str,
) -> Vec<Value> {
    sa.names_shown(offset, text)
        .into_iter()
        .filter_map(|n| {
            let start_b = n.span.start as usize;
            let end_b = n.span.end as usize;
            if start_b >= end_b
                || end_b > text.len()
                || !text.is_char_boundary(start_b)
                || !text.is_char_boundary(end_b)
            {
                return None;
            }
            let signature = n
                .items
                .first()
                .and_then(|(item, _)| sa.declared(*item).map(|(sig, _)| sig));
            let location = n
                .sites
                .iter()
                .find_map(|s| def_site_location(cache, uri, idx, s));
            let builtin = n.sites.iter().find_map(|s| match s {
                DefSite::BuiltIn { name, .. } => Some((*name).to_owned()),
                DefSite::Built { module, name } => Some(match name {
                    Some(n) => format!("{module}.{n}"),
                    None => module.clone(),
                }),
                _ => None,
            });
            Some(json!({
                "start": byte_to_utf16(text, start_b),
                "end": byte_to_utf16(text, end_b),
                "kind": token_kind_label(n.kind),
                "signature": signature,
                "location": location,
                "builtin": builtin,
            }))
        })
        .collect()
}

fn byte_to_utf16(s: &str, byte_off: usize) -> usize {
    let mut b = byte_off.min(s.len());
    while b > 0 && !s.is_char_boundary(b) {
        b -= 1;
    }
    s[..b].chars().map(char::len_utf16).sum()
}

fn edit_json(idx: &LineIndex<'_>, edit: Edit) -> Value {
    json!({
        "range": idx.range_json(edit.span.start as usize, edit.span.end as usize),
        "newText": edit.text,
    })
}

fn find_decl_insert_offset(text: &str, hole_start: usize) -> usize {
    let before = &text[..hole_start.min(text.len())];
    let mut line_starts: Vec<usize> = vec![0];
    for (i, b) in before.bytes().enumerate() {
        if b == b'\n' {
            line_starts.push(i + 1);
        }
    }
    let last = *line_starts.last().unwrap_or(&0);
    let mut decl_start = last;
    for &ls in line_starts.iter().rev() {
        let rest = &text[ls..];
        let line = &rest[..rest.find('\n').unwrap_or(rest.len())];
        if line.trim().is_empty() {
            if decl_start != last {
                break;
            }
            continue;
        }
        if !line.starts_with(' ') && !line.starts_with('\t') {
            decl_start = ls;
        }
    }
    decl_start
}

fn identifier_prefix(text: &str, offset: usize) -> &str {
    let before = &text[..offset.min(text.len())];
    let start = before
        .rfind(|c: char| {
            c.is_whitespace()
                || matches!(
                    c,
                    '(' | ')' | '{' | '}' | '[' | ']' | ',' | ';' | ':' | '⦃' | '⦄'
                )
        })
        .map_or(0, |i| {
            i + before[i..].chars().next().map_or(1, char::len_utf8)
        });
    &before[start..]
}

fn def_site_location(
    cache: &mut FileCache,
    uri: &str,
    idx: &LineIndex<'_>,
    site: &DefSite,
) -> Option<Value> {
    match site {
        DefSite::ThisFile(span) => Some(json!({
            "uri": uri,
            "range": idx.range_json(span.start as usize, span.end as usize),
        })),
        DefSite::OtherFile { path, span } => {
            let range = cache.range_json(Path::new(path), span.start as usize, span.end as usize);
            Some(json!({"uri": path_to_uri(path), "range": range}))
        }
        DefSite::BuiltIn { .. } | DefSite::Built { .. } => None,
    }
}

fn meta_head_token(term: &str) -> Option<&str> {
    let head = term.split_whitespace().next()?;
    let rest = head.strip_prefix('?')?;
    (!rest.is_empty()).then_some(head)
}

fn meta_application_head(term: &str) -> Option<&str> {
    let head = meta_head_token(term)?;
    head[1..]
        .chars()
        .all(|c| c.is_ascii_digit())
        .then_some(head)
}

fn goal_meta_head(og: &Goal) -> Option<String> {
    og.id
        .rsplit('/')
        .next()
        .and_then(|s| s.split('.').next())
        .filter(|s| s.starts_with('?'))
        .map(str::to_owned)
}

fn goal_short_label(og: &Goal) -> String {
    og.name
        .as_ref()
        .map(|n| format!("?{n}"))
        .or_else(|| {
            og.id
                .rsplit('/')
                .next()
                .and_then(|s| s.split('.').next())
                .map(str::to_owned)
        })
        .unwrap_or_else(|| "?".to_owned())
}

fn parse_const_face(face: &str) -> (Option<String>, Option<u8>) {
    if face.contains('∧') || face.contains('∨') {
        return (None, None);
    }
    let Some((lhs, rhs)) = face.split_once('=') else {
        return (None, None);
    };
    let dim = lhs.trim();
    let val = match rhs.trim() {
        "0" => 0,
        "1" => 1,
        _ => return (None, None),
    };
    if dim.is_empty() || dim.contains(char::is_whitespace) {
        return (None, None);
    }
    (Some(dim.to_owned()), Some(val))
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn token_kind_label(k: TokenKind) -> &'static str {
    match k {
        TokenKind::Keyword => "keyword",
        TokenKind::Comment => "comment",
        TokenKind::Number => "number",
        TokenKind::String => "string",
        TokenKind::Variable => "variable",
        TokenKind::Binder => "binder",
        TokenKind::Definition => "definition",
        TokenKind::Constructor => "constructor",
        TokenKind::DataType => "data-type",
        TokenKind::Record => "record",
        TokenKind::Field => "field",
        TokenKind::Projection => "projection",
        TokenKind::Level => "level",
        TokenKind::Dimension => "dimension",
        TokenKind::Cofibration => "cofibration",
        TokenKind::Hole => "hole",
        TokenKind::OperatorPart => "operator",
        TokenKind::Module => "module",
        TokenKind::Ruleset => "ruleset",
    }
}

fn completion_item_kind(k: TokenKind) -> u32 {
    match k {
        TokenKind::Keyword => 14,
        TokenKind::Variable | TokenKind::Binder => 6,
        TokenKind::Definition => 3,
        TokenKind::Constructor => 20,
        TokenKind::DataType => 7,
        TokenKind::Record => 22,
        TokenKind::Field | TokenKind::Projection => 5,
        TokenKind::Level => 25,
        TokenKind::Dimension | TokenKind::Cofibration => 21,
        TokenKind::OperatorPart => 24,
        TokenKind::Module => 9,
        TokenKind::Ruleset => 15,
        _ => 1,
    }
}
