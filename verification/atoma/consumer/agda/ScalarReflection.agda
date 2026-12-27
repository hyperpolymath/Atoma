-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
{-# OPTIONS --safe --without-K --cubical-compatible --double-check #-}
module ScalarReflection where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

-- An unindexed sum avoids constructor-index injectivity in Cubical matching.
data Step (A : Set) : Set where
  first : Step A
  next : A → Step A

Fin : Nat → Set
Fin zero = Empty
Fin (suc n) = Step (Fin n)

_&&_ : Bool → Bool → Bool
true && b = b
false && b = false

allFin : (n : Nat) → (Fin n → Bool) → Bool
allFin zero p = true
allFin (suc n) p = p first && allFin n (λ i → p (next i))

left : ∀ {a b} → (a && b) ≡ true → a ≡ true
left {true} h = refl
left {false} ()

right : ∀ {a b} → (a && b) ≡ true → b ≡ true
right {true} h = h
right {false} ()

allFin-sound : (n : Nat) (p : Fin n → Bool) →
  allFin n p ≡ true → (i : Fin n) → p i ≡ true
allFin-sound zero p h ()
allFin-sound (suc n) p h first = left h
allFin-sound (suc n) p h (next i) =
  allFin-sound n (λ j → p (next j)) (right {a = p first} h) i

-- A successful exhaustive check establishes equality for every inhabitant,
-- provided the equality test reflects equality. It does not certify a parser.
reflection-sound : {A : Set} (eq : A → A → Bool) →
  ((a b : A) → eq a b ≡ true → a ≡ b) →
  (n : Nat) (body contract : Fin n → A) →
  allFin n (λ i → eq (body i) (contract i)) ≡ true →
  (i : Fin n) → body i ≡ contract i
reflection-sound eq eq-sound n body contract checked i =
  eq-sound (body i) (contract i)
    (allFin-sound n (λ j → eq (body j) (contract j)) checked i)

-- The guard checks membership. The contract checks the two outside
-- intervals. The equivalence is independent of the width and arm values.
le : Nat → Nat → Bool
le zero _ = true
le (suc _) zero = false
le (suc a) (suc b) = le a b

neg : Bool → Bool
neg true = false
neg false = true

strict-flip : (a b : Nat) → le (suc a) b ≡ neg (le b a)
strict-flip a zero = refl
strict-flip zero (suc b) = refl
strict-flip (suc a) (suc b) = strict-flip a b

pick : {A : Set} → Bool → A → A → A
pick true yes no = yes
pick false yes no = no

inside : {A : Set} → Nat → Nat → Nat → A → A → A
inside lo hi x yes no = pick (le lo x && le (suc x) hi) yes no

outside : {A : Set} → Nat → Nat → Nat → A → A → A
outside lo hi x yes no = pick (le (suc x) lo) no (pick (le hi x) no yes)

guard-cases : {A : Set} (lower upper : Bool) (yes no : A) →
  pick (lower && neg upper) yes no ≡ pick (neg lower) no (pick upper no yes)
guard-cases false _ yes no = refl
guard-cases true false yes no = refl
guard-cases true true yes no = refl

guard-flips : {A : Set} (lower upper below before : Bool) (yes no : A) →
  below ≡ neg lower → before ≡ neg upper →
  pick (lower && before) yes no ≡ pick below no (pick upper no yes)
guard-flips lower upper .(neg lower) .(neg upper) yes no refl refl =
  guard-cases lower upper yes no

range-refines : {A : Set} (lo hi x : Nat) (yes no : A) →
  inside lo hi x yes no ≡ outside lo hi x yes no
range-refines lo hi x yes no =
  guard-flips (le lo x) (le hi x) (le (suc x) lo) (le (suc x) hi)
    yes no (strict-flip x lo) (strict-flip x hi)
