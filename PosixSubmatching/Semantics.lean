import PosixSubmatching.Regex

universe u

variable {α : Type u}

namespace Regex

inductive Matches : Regex α → List α → Prop
  | epsilon : Matches epsilon []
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
  | group {n : Nat} {s cs : List α} {r : Regex α} :
    Matches r s →
    Matches (group n cs r) s

inductive Submatches : List α → Regex α → SubmatchEnv α → Prop
  | epsilon : Submatches [] epsilon []
  | char {c : α} : Submatches [c] (char c) []
  | left {s : List α} {r₁ r₂ : Regex α} {Γ : SubmatchEnv α} :
    Submatches s r₁ Γ →
    Submatches s (r₁.or r₂) Γ
  | right {s : List α} {r₁ r₂ : Regex α} {Γ : SubmatchEnv α} :
    Submatches s r₂ Γ →
    Submatches s (r₁.or r₂) Γ
  | concat {s s₁ s₂ : List α} {r₁ r₂ : Regex α} {Γ Γ₁ Γ₂ : SubmatchEnv α} :
    s₁ ++ s₂ = s →
    Γ₁ ++ Γ₂ = Γ →
    Submatches s₁ r₁ Γ₁ →
    Submatches s₂ r₂ Γ₂ →
    Submatches s (r₁.concat r₂) Γ
  | star_nil {r : Regex α} : Submatches [] r.star []
  | stars {s s₁ s₂ : List α} {r : Regex α} {Γ Γ₁ Γ₂ : SubmatchEnv α} :
    s₁ ++ s₂ = s →
    Γ₁ ++ Γ₂ = Γ →
    Submatches s₁ r Γ₁ →
    Submatches s₂ r.star Γ₂ →
    Submatches s r.star Γ
  | group {n : Nat} {s cs : List α} {r : Regex α} {Γ : SubmatchEnv α} :
    Submatches s r Γ →
    Submatches s (group n cs r) ((n, cs ++ s) :: Γ)

theorem Submatches.matches {r : Regex α} {s : List α} {Γ : SubmatchEnv α} (h : Submatches s r Γ) :
  Matches r s := by
  induction h with
  | epsilon => exact Matches.epsilon
  | char => exact Matches.char
  | left h ih => exact Matches.or_left ih
  | right h ih => exact Matches.or_right ih
  | concat hs _ h₁ h₂ ih₁ ih₂ =>
    exact Matches.concat hs ih₁ ih₂
  | star_nil => exact Matches.star_nil
  | stars hs _ h₁ h₂ ih₁ ih₂ =>
    exact Matches.stars hs ih₁ ih₂
  | group h ih => exact Matches.group ih

theorem Matches.exists_submatches {r : Regex α} {s : List α} (h : Matches r s) :
  ∃ Γ, Submatches s r Γ := by
  induction h with
  | epsilon => exact ⟨[], Submatches.epsilon⟩
  | char => exact ⟨[], Submatches.char⟩
  | or_left h ih =>
    rcases ih with ⟨Γ, ih⟩
    exact ⟨Γ, Submatches.left ih⟩
  | or_right h ih =>
    rcases ih with ⟨Γ, ih⟩
    exact ⟨Γ, Submatches.right ih⟩
  | concat hs h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, ih₁⟩
    rcases ih₂ with ⟨Γ₂, ih₂⟩
    exact ⟨Γ₁ ++ Γ₂, Submatches.concat hs rfl ih₁ ih₂⟩
  | star_nil =>
    exact ⟨[], Submatches.star_nil⟩
  | stars hs h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, ih₁⟩
    rcases ih₂ with ⟨Γ₂, ih₂⟩
    exact ⟨Γ₁ ++ Γ₂, Submatches.stars hs rfl ih₁ ih₂⟩
  | @group n s cs r h ih =>
    rcases ih with ⟨Γ, ih⟩
    exact ⟨(n, cs ++ s) :: Γ, Submatches.group ih⟩

theorem matches_epsilon_iff {s : List α} :
  Matches epsilon s ↔ s = [] := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    rw [h]
    exact Matches.epsilon

theorem matches_char_iff {c : α} {s : List α} :
  Matches (char c) s ↔ s = [c] := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    rw [h]
    exact Matches.char

theorem matches_or_iff {s : List α} {r₁ r₂ : Regex α} :
  Matches (r₁.or r₂) s ↔ Matches r₁ s ∨ Matches r₂ s := by
  constructor
  · intro h
    cases h with
    | or_left h => exact Or.inl h
    | or_right h => exact Or.inr h
  · intro h
    cases h with
    | inl h => exact Matches.or_left h
    | inr h => exact Matches.or_right h

theorem matches_concat_iff {s : List α} {r₁ r₂ : Regex α} :
  Matches (r₁.concat r₂) s ↔ ∃ s₁ s₂, s₁ ++ s₂ = s ∧ Matches r₁ s₁ ∧ Matches r₂ s₂ := by
  constructor
  · intro h
    cases h with
    | concat hs h₁ h₂ => exact ⟨_, _ , hs, h₁, h₂⟩
  · intro ⟨_, _, hs, h₁, h₂⟩
    exact Matches.concat hs h₁ h₂

theorem matches_star_iff {s : List α} {r : Regex α} :
  Matches r.star s ↔ s = [] ∨ (∃ s₁ s₂, s₁ ≠ [] ∧ s₁ ++ s₂ = s ∧ Matches r s₁ ∧ Matches r.star s₂) := by
  generalize hr : r.star = r'
  constructor
  · intro h
    induction h
    any_goals contradiction
    · exact Or.inl rfl
    · case stars s₁ s₂ s _ hs' h₁ h₂ ih₁ ih₂ =>
      simp at hr
      subst hr
      cases s₁ with
      | nil =>
        simp at hs'
        subst hs'
        exact ih₂ rfl
      | cons x xs =>
        exact Or.inr ⟨x::xs, s₂, by simp, hs', h₁, h₂⟩
  · intro h
    subst hr
    match h with
    | Or.inl h =>
      subst h
      exact Matches.star_nil
    | Or.inr ⟨s₁, s₂, _, hs, h₁, h₂⟩ =>
      exact Matches.stars hs h₁ h₂

theorem matches_group_iff {n : Nat} {s k : List α} {r : Regex α} :
  Matches (group n k r) s ↔ Matches r s := by
  constructor
  · intro h
    cases h with
    | group h => exact h
  · intro h
    exact Matches.group h

theorem nullable_iff_matches_nil {r : Regex α} :
  r.nullable ↔ Matches r [] := by
  induction r with
  | emptyset => exact ⟨nofun, nofun⟩
  | epsilon =>
    simp only [nullable, true_iff]
    exact Matches.epsilon
  | char => exact ⟨nofun, nofun⟩
  | or r₁ r₂ ih₁ ih₂ =>
    simp only [nullable, Bool.or_eq_true]
    rw [ih₁, ih₂, matches_or_iff]
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [nullable, Bool.and_eq_true]
    rw [ih₁, ih₂, matches_concat_iff]
    simp [and_assoc]
  | star r =>
    simp only [nullable, true_iff]
    exact Matches.star_nil
  | group _ _ h ih =>
    simp only [nullable]
    rw [ih, matches_group_iff]

theorem markEmpty_nullable {r : Regex α} :
  r.markEmpty.nullable = r.nullable := by
  induction r with
  | emptyset => rfl
  | epsilon => rfl
  | char _ => rfl
  | or r₁ r₂ ih₁ ih₂ =>
    rw [markEmpty, nullable, nullable]
    rw [ih₁, ih₂]
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [markEmpty, nullable, nullable]
    rw [ih₁, ih₂]
  | star r =>
    rw [markEmpty]
    rfl
  | group n s r ih =>
    rw [markEmpty, nullable, nullable]
    exact ih

theorem markEmpty_matches_nil {r : Regex α} {s : List α} :
  Matches r.markEmpty s → s = [] := by
  intro h
  induction r generalizing s with
  | emptyset => nomatch h
  | epsilon =>
    cases h
    rfl
  | char c => nomatch h
  | or r₁ r₂ ih₁ ih₂ =>
    cases h with
    | or_left h => exact ih₁ h
    | or_right h => exact ih₂ h
  | concat r₁ r₂ ih₁ ih₂ =>
    cases h with
    | concat hs h₁ h₂ =>
      rw [←hs, List.append_eq_nil_iff]
      exact ⟨ih₁ h₁, ih₂ h₂⟩
  | star r ih =>
    rw [markEmpty, matches_star_iff] at h
    match h with
    | Or.inl h => exact h
    | Or.inr ⟨s₁, s₂, hs₁, hs, h₁, h₂⟩ =>
      exact absurd (ih h₁) hs₁
  | group n s r ih =>
    cases h with
    | group h => exact ih h

theorem matches_deriv_concat_iff [DecidableEq α] {r₁ r₂ : Regex α} {c : α} {s : List α} :
  Matches (deriv (r₁.concat r₂) c) s ↔ Matches ((r₁.deriv c).concat r₂) s ∨
  (r₁.nullable ∧ Matches (r₁.markEmpty.concat (r₂.deriv c)) s) := by
  rw [deriv]
  split
  · case isTrue hn =>
    rw [matches_or_iff]
    simp [hn]
  · case isFalse hn =>
    simp [hn]

theorem Matches_deriv [DecidableEq α] {r : Regex α} {c : α} {s : List α} :
  Matches r (c::s) ↔ Matches (r.deriv c) s := by
  induction r generalizing s with
  | emptyset => exact ⟨nofun, nofun⟩
  | epsilon => exact ⟨nofun, nofun⟩
  | char c =>
    rw [matches_char_iff, deriv]
    rw [List.cons.injEq]
    constructor
    · intro ⟨hc, hs⟩
      rw [hc, hs]
      simp only [↓reduceIte]
      exact Matches.epsilon
    · intro h
      split at h
      · cases h
        refine ⟨?_, rfl⟩
        assumption
      · nomatch h
  | or r₁ r₂ ih₁ ih₂ =>
    rw [deriv]
    rw [matches_or_iff, matches_or_iff]
    rw [ih₁, ih₂]
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [matches_deriv_concat_iff]
    repeat rw [matches_concat_iff]
    constructor
    · intro ⟨s₁, s₂, hs, h₁, h₂⟩
      rw [List.append_eq_cons_iff] at hs
      match hs with
      | Or.inl ⟨hs₁, hs₂⟩ =>
        subst hs₁ hs₂
        rw [←nullable_iff_matches_nil] at h₁
        rw [←markEmpty_nullable, nullable_iff_matches_nil] at h₁
        rw [←markEmpty_nullable, nullable_iff_matches_nil]
        exact Or.inr ⟨h₁, [], s, rfl, h₁, ih₂.mp h₂⟩
      | Or.inr ⟨as, hs₁, hs⟩ =>
        rw [hs₁, ih₁] at h₁
        exact Or.inl ⟨as, s₂, hs.symm, h₁, h₂⟩
    · intro h
      match h with
      | Or.inl ⟨s₁, s₂, hs, h₁, h₂⟩ =>
        exact ⟨c::s₁, s₂, by simp [hs], ih₁.mpr h₁, h₂⟩
      | Or.inr ⟨hn, s₁, s₂, hs, h₁, h₂⟩ =>
        rw [nullable_iff_matches_nil] at hn
        rw [markEmpty_matches_nil h₁] at hs
        subst hs
        exact ⟨[], c::s₂, rfl, hn, ih₂.mpr h₂⟩
  | star r ih =>
    rw [deriv, matches_star_iff, matches_concat_iff]
    simp [←ih]
    constructor
    · intro ⟨s₁, hs₁, s₂, hs, h₁, h₂⟩
      cases s₁ with
      | nil => contradiction
      | cons x xs =>
        simp at hs
        rw [hs.left] at h₁
        exact ⟨xs, s₂, hs.right, h₁, h₂⟩
    · intro ⟨s₁, s₂, hs, h₁, h₂⟩
      exact ⟨c::s₁, by simp, s₂, by simp [hs], h₁, h₂⟩
  | group n k r ih =>
    rw [deriv, matches_group_iff, matches_group_iff]
    exact ih

theorem Matches_derivs [DecidableEq α] {r : Regex α} {s : List α} :
  Matches r s ↔ Matches (r.derivs s) [] := by
  induction s generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [Matches_deriv, ih]
    rfl
