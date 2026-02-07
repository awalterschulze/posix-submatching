import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.SimpRw
import Mathlib.Data.Bool.Basic

universe u

variable {α : Type u}

inductive Regex (α :  Type u) : Type u where
  | emptyset : Regex α
  | epsilon : Regex α
  | char : α → Regex α
  | or : Regex α → Regex α → Regex α
  | concat : Regex α → Regex α → Regex α
  | star : Regex α → Regex α
  | group : Nat → List α → Regex α → Regex α
  deriving Repr

namespace Regex

abbrev SubmatchEnv (α : Type u) := List (Nat × List α)

@[simp]
def nullable : Regex α → Bool
  | emptyset => false
  | epsilon => true
  | char _ => false
  | or r₁ r₂ => r₁.nullable || r₂.nullable
  | concat r₁ r₂ => r₁.nullable && r₂.nullable
  | star _ => true
  | group _ _ r => r.nullable

def markEmpty : Regex α → Regex α
  | emptyset => emptyset
  | char _ => emptyset
  | epsilon => epsilon
  | or r₁ r₂ => or r₁.markEmpty r₂.markEmpty
  | concat r₁ r₂ => concat r₁.markEmpty r₂.markEmpty
  | star r => star r.markEmpty
  | group n s r => group n s r.markEmpty

variable [DecidableEq α]

@[simp]
def deriv : Regex α → α → Regex α
  | emptyset, _ => emptyset
  | epsilon, _ => emptyset
  | char d, c => if c = d then epsilon else emptyset
  | or r₁ r₂, c => (r₁.deriv c).or (r₂.deriv c)
  | concat r₁ r₂, c =>
    if r₁.nullable
      then ((r₁.deriv c).concat r₂).or (r₁.markEmpty.concat (r₂.deriv c))
      else (r₁.deriv c).concat r₂
  | star r, c => (r.deriv c).concat r.star
  | group n s r, c => group n (s ++ [c]) (r.deriv c)

@[simp]
def derivs : Regex α → List α → Regex α
  | r, [] => r
  | r, c::s => (r.deriv c).derivs s

def extract : (r : Regex α) → r.nullable → SubmatchEnv α
  | epsilon, _ => []
  | or r₁ r₂, hr =>
    if hr₁ : r₁.nullable
    then extract r₁ hr₁
    else
      have hr₂ := (Bool.or_eq_true_iff.mp hr).resolve_left hr₁
      extract r₂ hr₂
  | concat r₁ r₂, hr => by
    have hr₁ := Bool.and_elim_left hr
    have hr₂ := Bool.and_elim_right hr
    exact extract r₁ hr₁ ++ extract r₂ hr₂
  | star r, _ => []
  | group n s r, hr => ⟨n, s⟩ :: extract r hr

def captures : Regex α → List α → Option (SubmatchEnv α)
  | r, s =>
    let r' := r.derivs s
    if h : r'.nullable then some (extract r' h) else none
