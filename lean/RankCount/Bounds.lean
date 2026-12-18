import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The numerical union bound uses integers, with no asymptotic qualifiers.
Here d = k+1 and t = j+2.  There are at most a^t competing cores and
each can rule out at most q^(d-t+1) label assignments. -/
open Finset
namespace RankCount

theorem sum_competitors (a q k : ℕ) (hq : 2*a^2+a ≤ q) :
    2 * (∑ j ∈ range k, a^(j+2) * q^(k-j)) ≤ q^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    have shift : (∑ j ∈ range k, a^(j+1+2) * q^(k+1-(j+1))) =
        a * ∑ j ∈ range k, a^(j+2) * q^(k-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [Nat.add_sub_add_right, show j+1+2=j+2+1 by omega, pow_succ]
      ring
    rw [shift,Nat.sub_zero]
    calc
      _ = a * (2 * ∑ j ∈ range k, a^(j+2) * q^(k-j)) + 2*a^2*q^(k+1) := by ring
      _ ≤ a * q^(k+1) + 2*a^2*q^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
      _ = (2*a^2+a)*q^(k+1) := by ring
      _ ≤ q*q^(k+1) := Nat.mul_le_mul_right _ hq
      _ = _ := by rw [pow_succ q (k+1), mul_comm]

theorem assignments_left {A B : Type} [Fintype B] [DecidableEq B]
    (a q k : ℕ) (hq : 2*a^2+a ≤ q) (G : ℕ → Finset A) (bad : A → Finset B)
    (size : Fintype.card B = q^(k+1))
    (count : ∀ j < k, (G j).card ≤ a^(j+2))
    (cost : ∀ j < k, ∀ i ∈ G j, (bad i).card ≤ q^(k-j)) :
    Fintype.card B ≤ 2 * (univ \ (range k).biUnion (fun j => (G j).biUnion bad)).card := by
  let S := (range k).biUnion (fun j => (G j).biUnion bad)
  have total : S.card ≤ ∑ j ∈ range k, a^(j+2) * q^(k-j) := by
    apply le_trans Finset.card_biUnion_le
    apply sum_le_sum
    intro j hj
    have hk := mem_range.mp hj
    calc
      _ ≤ ∑ i ∈ G j, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ G j, q^(k-j) := sum_le_sum (cost j hk)
      _ = (G j).card * q^(k-j) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (count j hk)
  have half := sum_competitors a q k hq
  have add := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at add
  change Fintype.card B ≤ 2 * (univ \ S).card
  omega

end RankCount
