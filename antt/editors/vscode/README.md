# AnTT for VS Code

What should go in a hole of type `S¹`? In the [torus example](../../examples/boundary-holes/src/BoundaryDemo.antt#L19-L27), both components of a pair have that type.

```antt
t2c (square i j) = ({!  !}, {!  !})
```

The faces distinguish them. At `j = 0` and `j = 1`, the first hole must give `loop i`. At `i = 0` and `i = 1`, the second must give `loop j`. Try `(loop i, loop j)`.

This extension uses AnTT’s existing interactive operations and [extends its refiner](../../crates/antt-refiner/src/face.rs) to pass boundaries down to individual holes. It also [recovers face equations](../../crates/antt-refiner/src/hole.rs) from pending constraints. The CLI and the editor receive the same extra goal information. The kernel is unchanged.

## Try it

From `antt/editors/vscode/`, with the [AnTT build prerequisites](../../README.md#getting-started), Node.js (22.18+ to run the tests) and npm installed, run

```sh
./scripts/setup.sh --release
node scripts/test-server.mjs
mkdir -p "$HOME/.vscode/extensions"
ln -s "$(pwd)/extension" "$HOME/.vscode/extensions/mmcqd.vscode-antt-0.1.0"
```

Reload VS Code and open [StdlibDemo.antt](examples/src/StdlibDemo.antt). Put the cursor in the hole in `deform`. Slice at `j = 0` and `j = 1`, return to the cube, then choose **+ hcom** and **0 → j**. The tube at `k = 0` has to reach its target when `m = j`. This is the diagonal plane in the view. Its body is `conn (refl {a = x}) i m`.

To inspect the [boundary examples](../../examples/boundary-holes/src/BoundaryDemo.antt) without VS Code, run the following from `antt/`. These examples leave holes open on purpose.

```sh
cargo run -p antt -- check --allow-holes --no-cache examples/boundary-holes/src/BoundaryDemo.antt
```

## Features

- **Lean-style live InfoView** (`Cmd+Shift+Enter` / `Ctrl+Shift+Enter`)
  - Tracks the cursor live across holes (`?`, `?name`, `{! e !}`) and terms.
  - Displays expected type, computed/normal form, context binders (color-coded by `dim` / `level` / `term`), opened fields, active `unfolding` set, assumed cofibrations, and waiting obligations.
  - Try a term inside `{! e !}`. If another hole blocks a check, expand **Probe Partially Checked** to see what AnTT still needs to verify.
  - **Interactive printed terms (`names_shown`):** hover any identifier or mixfix operator inside a goal to see its declared signature; click it to jump to its definition.
  - **Pin goal** and **Show/hide implicits** (`Surface::show_implicits`) right from the InfoView toolbar.
- **Cubical Boundary Visualizer**
  - Automatically renders AnTT's face-by-face `boundary` data when interval variables (`𝕀`) or faces are present:
    - **1D:** directed path segment (`i = 0 ──▶ i = 1`)
    - **2D:** labeled square (`i = 0/1`, `j = 0/1`, plus diagonal `i = j` faces)
    - **3D:** interactive drag-to-rotate wireframe cube (`i, j, k = 0/1`) with boundary terms on front-facing walls
    - **4D and higher** use a table of faces. Fix dimensions to inspect a lower-dimensional slice.
  - **Unfolded `hcom`/`com` Net & Face views:** switches between the full flush unfolded open-box net (with quarter-circle corner fold arcs, evaluated adjacent seam labels, and aligned axis colors) and a zoomed single-face view matching the active flap's orientation.
  - Hovering any edge/face in the diagram highlights the corresponding face term below.
- **Agda-mode interactive commands** (InfoView buttons, LSP Code Actions, and keybindings)
  - `C-c C-l` — **Load & expand `?` holes** (rewrites `?` / `?name` into editable `{!  !}` holes and refreshes InfoView, just like `agda-mode`)
  - `C-c C-o` — **Open hole `{!  !}`** (convert a single `?` / `?name` hole under the cursor into `{!  !}` and place cursor inside)
  - `C-c C-r` — **Refine** (`Surface::refine`: introduce `λ`/tuple/record or apply `{! f !}` to editable `{!  !}` holes, focusing the first new hole)
  - `C-c C-c` — **Case split** (`Surface::split`: quick-pick any splittable binder or click `split` beside it; emits `{!  !}` holes and jumps inside the first)
  - `C-c C-a` — **Auto** (`Surface::auto`: fill hole via `search`)
  - `C-c C-s` — **Solve** (`Surface::solve`: fill hole(s) with `_`)
  - `C-c C-h` — **Helper** (`Surface::helper`: synthesize a helper signature from `{! h args !}` and insert it above the declaration)
  - `C-c C-k` — **Introduce `hcom`**. Choose a direction and insert a cap and the relevant tubes. The editor uses the probe text as the cap when present.
  - `C-c C-n` — **Normalize** (`Surface::normal_form`: evaluate selection, hole contents, or prompted term in context)
  - `C-c C-g` — **Normalize goal type** (cycles the InfoView goal type between folded → computed/normal → unfold opaque)
  - `C-c C-=` — **Constraints** (`Surface::constraints`: list solvable holes, waiting constraints, and open blanks)
  - `C-c C-f` / `C-c C-b` (or `Alt+]` / `Alt+[`) — Jump to next/previous hole (landing inside `{! | !}`)
- **Scope-aware completions** (`textDocument/completion` via `SurfaceAnalysis::names_at`)
- **Agda/Lean-style Unicode input** (`\to` → `→`, `\mapsto` → `↦`, `\lam` → `λ`, `\equiv` → `≡`, `\I` → `𝕀`, `\F` → `𝔽`, `\N` → `ℕ`, `\o` → `◌`, `\{{` → `⦃`, `\}}` → `⦄`, `\||` → `∥`, `\top` → `⊤`, `\bot` → `⊥`, etc.)
- **Semantic highlighting** (including custom `interval`, `cofibration`, and `hole` scopes) and document formatting via `antt fmt`.

## Architecture

- [`antt lsp`](../../crates/antt-cli/src/lsp.rs) — interactive extension wired into `antt-lsp` via a language-agnostic `Extension` trait (keeping `antt-lsp` independent of `antt-elab`). Speaks LSP 3.17 plus `$/antt/{state,refine,split,auto,solve,helper,normalForm,constraints,contents,slice,toggleImplicits}` over stdio, backed by semantic `HcomInfo` recorded in `antt-refiner` and native boundary slicing (`Surface::slice_boundary`) in `antt-elab`.
- [`extension/`](extension/) — TypeScript VS Code extension (`vscode-languageclient`, InfoView webview, SVG cubical boundary visualizer, Unicode input provider, hole decorations).
- [`examples/`](examples/) — Interactive examples built on [the AnTT standard library](../../lib).
- [`scripts/test-server.mjs`](scripts/test-server.mjs) — End-to-end JSON-RPC tests use a [fixed input](scripts/fixtures/CubicalDemo.antt) so filling the demo holes does not change the tests.

## License

Apache-2.0 (see [`../../LICENSE`](../../LICENSE) and [`../../NOTICE.md`](../../NOTICE.md)).
