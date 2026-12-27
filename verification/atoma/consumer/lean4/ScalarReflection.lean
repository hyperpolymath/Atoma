-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Re-proof of finite reflection. No Mathlib; not a Zig parser theorem.
def allBefore : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBefore n p && p n

theorem and_parts (a b : Bool) (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b
  · cases h
  · cases h
  · cases h
  · exact ⟨rfl, rfl⟩

theorem allBefore_sound (n : Nat) (p : Nat → Bool)
    (h : allBefore n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have parts := and_parts (allBefore n p) (p n) h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · cases he
      exact parts.2
    · exact ih parts.1 i hl

theorem reflection_sound {A : Type} (eq : A → A → Bool)
    (eq_sound : ∀ a b, eq a b = true → a = b)
    (n : Nat) (body contract : Nat → A)
    (checked : allBefore n (fun i => eq (body i) (contract i)) = true) :
    ∀ i, i < n → body i = contract i := by
  intro i hi
  exact eq_sound _ _ (allBefore_sound n _ checked i hi)

#print axioms allBefore_sound
#print axioms reflection_sound

namespace ByteRange

def le : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => le a b

theorem strict_flip (a b : Nat) : le (a + 1) b = !(le b a) := by
  induction b generalizing a with
  | zero => cases a <;> rfl
  | succ b ih =>
    cases a with
    | zero => rfl
    | succ a => exact ih a

def pick {A : Type} : Bool → A → A → A
  | true, yes, _ => yes
  | false, _, no => no

theorem range_refines {A : Type} (lo hi x : Nat) (yes no : A) :
    pick (le lo x && le (x + 1) hi) yes no =
    pick (le (x + 1) lo) no (pick (le hi x) no yes) := by
  rw [strict_flip x hi, strict_flip x lo]
  cases le lo x <;> cases le hi x <;> rfl

#print axioms range_refines
end ByteRange
