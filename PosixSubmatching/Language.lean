import PosixSubmatching.Regex

universe u

variable {α : Type u}

namespace Regex

inductive Matches : Regex α → List α → Prop
  | epsilon : Matches epsilon []
  | matched {c: α} : Matches (matched c) []
  | char {c : α} : Matches (char c) [c]
  | or_left {s : List α} {r₁ r₂ : Regex α} :
    Matches r₁ s →
    Matches (r₁.or r₂) s
  | or_right {s : List α} {r₁ r₂ : Regex α} :
    Matches r₂ s →
    Matches (r₁.or r₂) s
  | concat {s₁ s₂ s : List α} {r₁ r₂ : Regex α} :
    s₁ ++ s₂ = s →
    Matches r₁ s₁ →
    Matches r₂ s₂ →
    Matches (r₁.concat r₂) s
  | star_nil {r : Regex α} :
    Matches r.star []
  | stars {s₁ s₂ s : List α} {r : Regex α} :
    s₁ ++ s₂ = s →
    Matches r s₁ →
    Matches r.star s₂ →
    Matches r.star s
  | group {n : Nat} {s : List α} {r : Regex α} :
    Matches r s →
    Matches (group n r) s

inductive Matched : Regex α → List α → Prop
  | emptyset : Matched emptyset []
  | epsilon : Matched epsilon []
  | matched {c: α} : Matched (matched c) [c]
  | char {c : α} : Matched (char c) []
  | or_left {s : List α} {r₁ r₂ : Regex α} :
    Matched r₁ s →
    Matched (r₁.or r₂) s
  | or_right {s : List α} {r₁ r₂ : Regex α} :
    Matched r₂ s →
    Matched (r₁.or r₂) s
  | concat {s₁ s₂ s : List α} {r₁ r₂ : Regex α} :
    s₁ ++ s₂ = s →
    Matched r₁ s₁ →
    Matched r₂ s₂ →
    Matched (r₁.concat r₂) s
  | star_nil {r : Regex α} :
    Matched r.star []
  | stars {s₁ s₂ s : List α} {r : Regex α} :
    s₁ ++ s₂ = s →
    Matched r s₁ →
    Matched r.star s₂ →
    Matched r.star s
  | group {n : Nat} {s : List α} {r : Regex α} :
    Matched r s →
    Matched (group n r) s
