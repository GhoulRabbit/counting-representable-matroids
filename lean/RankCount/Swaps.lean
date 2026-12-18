import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! Two parts of the neighbourhood argument.  Values of the polynomial and
barycentric coordinates separate exchanges.  A double count then applies to
a regular incidence family even if the neighbourhoods overlap. -/
open Finset
namespace RankCount

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The last scalar of every projected normal is 1. Hence its centre is nonzero.
A test at an old knot and a new column has just one nonzero entry. -/
theorem swap_pivots [Fintype I] [Fintype J]
    (g : Option (I × J) → V) (P : Option (I × J) → I → K)
    (x : Option (I × J) → J → K) (F : I → J → V →ₗ[K] K)
    (fac : ∀ i j t, F i j (g t) = P t i * x t j)
    (old : ∀ i, P none i = 0)
    (hp : ∀ i j k, P (some (i,j)) k ≠ 0 ↔ i = k)
    (hx : ∀ i j k, x (some (i,j)) k ≠ 0 ↔ j = k)
    (hne : g none ≠ 0) : LinearIndependent K g := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have van (i : I) (j : J) : c (some (i,j)) = 0 := by
    have eq := congrArg (F i j) h
    rw [map_sum, map_zero] at eq
    rw [sum_eq_single (some (i,j))] at eq
    · rw [map_smul, smul_eq_mul, fac] at eq
      have nz := mul_ne_zero ((hp i j i).mpr rfl) ((hx i j j).mpr rfl)
      exact (mul_eq_zero.mp eq).resolve_right nz
    · rintro (_|⟨i',j'⟩) _ diff
      · rw [map_smul,fac,old,zero_mul,smul_zero]
      rw [map_smul,fac]
      by_cases ei : i' = i
      · have ej : j' ≠ j := fun h' => diff (by rw [ei,h'])
        have hz : x (some (i',j')) j = 0 := by
          by_contra ht
          exact ej ((hx i' j' j).mp ht)
        rw [hz,mul_zero,smul_zero]
      · have hz : P (some (i',j')) i = 0 := by
          by_contra ht
          exact ei ((hp i' j' i).mp ht)
        rw [hz,zero_mul,smul_zero]
    · simp
  rintro (_|⟨i,j⟩)
  · rw [sum_eq_single none] at h
    · exact (smul_eq_zero.mp h).resolve_right hne
    · rintro (_|⟨i,j⟩) _ diff
      · exact (diff rfl).elim
      rw [van,zero_smul]
    · simp
  · exact van i j

/-- Number of members of an independent family allowed inside a subspace. -/
theorem in_flat (U : Submodule K V) [Module.Finite K U]
    (x : I → V) (s : Finset I) (hs : LinearIndependent K (fun i : s => x i.val))
    (h : ∀ i ∈ s, x i ∈ U) : s.card ≤ Module.finrank K U := by
  let t : s → U := fun i => ⟨x i.val,h i.val i.property⟩
  have hi : LinearIndependent K t := LinearIndependent.of_comp U.subtype hs
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

theorem regular_bound [Fintype I] [DecidableEq I] (B : I → Finset I)
    (d u : ℕ) (sym : ∀ i j, j ∈ B i ↔ i ∈ B j) (hd : ∀ i, (B i).card = d)
    (S : Finset I) (h : ∀ i, (B i ∩ S).card ≤ u) :
    S.card * d ≤ Fintype.card I * u := by
  calc
    S.card * d = ∑ i ∈ S, ∑ j : I, if j ∈ B i then 1 else (0:ℕ) := by
      simp [sum_boole,hd]
    _ = ∑ j : I, ∑ i ∈ S, if j ∈ B i then 1 else (0:ℕ) := sum_comm
    _ ≤ ∑ _ : I, u := by
      apply sum_le_sum
      intro j _
      rw [← Finset.card_filter]
      have eq : S.filter (fun i => j ∈ B i) = B j ∩ S := by
        ext i
        rw [mem_filter,mem_inter,sym i j,and_comm]
      rw [eq]
      exact h j
    _ = _ := by simp

end RankCount
