import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset

/-! Distinct subset sums of the support products.  The evaluation at one
support need not be into the same field as the evaluation at another. -/
open Finset
namespace RankCount

variable {I R : Type} [DecidableEq I] [CommRing R]

theorem support_products (f : I → R) (A B : Finset (Finset I))
    (F : Finset I → Type) [∀ s, Field (F s)] (ev : ∀ s, R →+* F s)
    (realized : ∀ s ∈ A ∪ B, ∀ i, ev s (f i) ≠ 0 ↔ i ∈ s)
    (eq : ∑ s ∈ A, ∏ i ∈ s, f i = ∑ s ∈ B, ∏ i ∈ s, f i) : A = B := by
  classical
  let p : Finset I → R := fun s => ∏ i ∈ s, f i
  let U := A \ (A ∩ B)
  let V := B \ (A ∩ B)
  have same : ∑ s ∈ U, p s = ∑ s ∈ V, p s := by
    dsimp only [U,V]
    rw [sum_sdiff_eq_sub (inter_subset_left : A ∩ B ⊆ A),
        sum_sdiff_eq_sub (inter_subset_right : A ∩ B ⊆ B)]
    exact congrArg (· - ∑ s ∈ A ∩ B, p s) eq
  have hsub : U ∪ V ⊆ A ∪ B :=
    union_subset_union sdiff_subset sdiff_subset
  have dis : ∀ s ∈ U, s ∉ V := by
    intro s u v
    exact (mem_sdiff.mp u).2 (mem_inter.mpr ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp v).1⟩)
  by_contra hne
  have ne : (U ∪ V).Nonempty := by
    by_contra h
    apply hne
    apply Subset.antisymm
    · intro s hs
      by_contra hb
      exact h ⟨s,mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hs,
        fun hm => hb (mem_inter.mp hm).2⟩))⟩
    · intro s hs
      by_contra ha
      exact h ⟨s,mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hs,
        fun hm => ha (mem_inter.mp hm).1⟩))⟩
  obtain ⟨s,hs,minimal⟩ := (U ∪ V).exists_min_image Finset.card ne
  have test (t : Finset I) : ev s (p t) ≠ 0 ↔ t ⊆ s := by
    dsimp only [p]
    rw [map_prod,prod_ne_zero_iff]
    exact forall_congr' (fun i => forall_congr' (fun _ => realized s (hsub hs) i))
  have off (t : Finset I) (ht : t ∈ U ∪ V) (hne' : t ≠ s) : ev s (p t) = 0 := by
    by_contra h
    exact hne' (eq_of_subset_of_card_le ((test t).mp h) (minimal t ht))
  have nz := (test s).mpr (Subset.refl s)
  have at_s := congrArg (ev s) same
  rw [map_sum,map_sum] at at_s
  rcases mem_union.mp hs with hu | hv
  · rw [sum_eq_single_of_mem s hu (fun t ht => off t (mem_union.mpr (.inl ht))),
        sum_eq_zero (fun t ht => off t (mem_union.mpr (.inr ht))
          (fun h => dis s hu (h ▸ ht)))] at at_s
    exact nz at_s
  · rw [sum_eq_single_of_mem s hv (fun t ht => off t (mem_union.mpr (.inr ht))),
        sum_eq_zero (fun t ht => off t (mem_union.mpr (.inl ht))
          (fun h => dis s (h ▸ ht) hv))] at at_s
    exact nz at_s.symm

end RankCount
