/**
 * Agda/Lean-style Unicode abbreviation table and helpers tailored for AnTT's Cartesian cubical syntax.
 * Kept free of `vscode` imports so unit tests can verify every entry directly in Node.
 */
export const UNICODE_MAP: Record<string, string> = {
  // Core AnTT arrows, binders, paths, mixfix placeholder
  "to": "→",
  "r": "→",
  "->": "→",
  "from": "←",
  "l": "←",
  "<-": "←",
  "mapsto": "↦",
  "|->": "↦",
  "lam": "λ",
  "Gl": "λ",
  "equiv": "≡",
  "==": "≡",
  "o": "◌",
  "hole": "◌",
  "placeholder": "◌",
  "comp": "∘",
  "circ": "∘",
  "cdot": "∙",
  ".": "∙",
  "::": "∷",
  "cons": "∷",
  "times": "×",
  "x": "×",

  // Cubical interval, cofibrations, truncations, equivalences
  "I": "𝕀",
  "bI": "𝕀",
  "F": "𝔽",
  "bF": "𝔽",
  "top": "⊤",
  "bot": "⊥",
  "and": "∧",
  "wedge": "∧",
  "or": "∨",
  "vee": "∨",
  "neg": "¬",
  "not": "¬",
  "||": "∥",
  "trunc": "∥",
  "simeq": "≃",
  "~=": "≃",
  "cong": "≅",
  "approx": "≈",
  "vdash": "⊢",
  "|-": "⊢",
  ":=": "≔",
  "defeq": "≔",

  // Brackets (instance arguments, escaped names, angle brackets, semantic brackets)
  "{{": "⦃",
  "}}": "⦄",
  "((": "⦅",
  "))": "⦆",
  "<<": "«",
  ">>": "»",
  "<": "⟨",
  ">": "⟩",
  "[[": "⟦",
  "]]": "⟧",

  // Blackboard bold & common math types
  "N": "ℕ",
  "bN": "ℕ",
  "nat": "ℕ",
  "Z": "ℤ",
  "bZ": "ℤ",
  "int": "ℤ",
  "Q": "ℚ",
  "bQ": "ℚ",
  "R": "ℝ",
  "bR": "ℝ",
  "C": "ℂ",
  "U": "𝒰",
  "ell": "ℓ",

  // Quantifiers, order, lattice, set ops
  "forall": "∀",
  "all": "∀",
  "exists": "∃",
  "ex": "∃",
  "le": "≤",
  "<=": "≤",
  "ge": "≥",
  ">=": "≥",
  "ne": "≠",
  "!=": "≠",
  "in": "∈",
  "notin": "∉",
  "sub": "⊆",
  "cup": "∪",
  "cap": "∩",
  "sqcup": "⊔",
  "sqcap": "⊓",
  "meet": "⊓",
  "join": "⊔",
  "oplus": "⊕",
  "otimes": "⊗",
  "empty": "∅",
  "infty": "∞",
  "inf": "∞",
  "partial": "∂",

  // Superscripts & subscripts (for paths, truncations, inverse, universe levels)
  "inv": "⁻¹",
  "^-1": "⁻¹",
  "^0": "⁰",
  "^1": "¹",
  "^2": "²",
  "^3": "³",
  "_0": "₀",
  "_1": "₁",
  "_2": "₂",
  "_3": "₃",
  "_i": "ᵢ",
  "_j": "ⱼ",
  "_k": "ₖ",

  // Greek letters (matching AnTT stdlib & Agda conventions)
  "alpha": "α",
  "a": "α",
  "beta": "β",
  "b": "β",
  "gamma": "γ",
  "g": "γ",
  "delta": "δ",
  "d": "δ",
  "eps": "ε",
  "epsilon": "ε",
  "zeta": "ζ",
  "eta": "η",
  "theta": "θ",
  "iota": "ι",
  "kappa": "κ",
  "mu": "μ",
  "nu": "ν",
  "xi": "ξ",
  "pi": "π",
  "rho": "ρ",
  "sigma": "σ",
  "s": "σ",
  "tau": "τ",
  "phi": "φ",
  "varphi": "φ",
  "chi": "χ",
  "psi": "ψ",
  "omega": "ω",
  "Gamma": "Γ",
  "Delta": "Δ",
  "Theta": "Θ",
  "Lambda": "Λ",
  "Pi": "Π",
  "Sigma": "Σ",
  "Phi": "Φ",
  "Psi": "Ψ",
  "Omega": "Ω",
};

export const UNICODE_PREFIX_RE = /\\([A-Za-z0-9_<>=|!^.:~{}()[\]-]*)$/;
export const UNICODE_ABBR_RE = /\\([A-Za-z0-9_<>=|!^.:~{}()[\]-]+)$/;

/**
 * Returns `true` if offset `upTo` on `line` lies inside a string literal or a `--` line comment.
 * Properly handles escaped backslashes (`"\\"` closes the string) and escaped quotes (`"\""`).
 */
export function isInStringOrComment(line: string, upTo: number): boolean {
  let inString = false;
  for (let i = 0; i < upTo; i++) {
    const ch = line[i];
    if (inString) {
      if (ch === "\\") {
        i++; // skip escaped char (including `\\` or `\"`)
      } else if (ch === '"') {
        inString = false;
      }
    } else if (ch === '"') {
      inString = true;
    } else if (ch === "-" && i + 1 < upTo && line[i + 1] === "-") {
      return true;
    }
  }
  return inString;
}
