import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Powerset

/-! Compression of zero sets on a finite-dimensional space.
The ground field and the field of the matrices are the same, with no order
or cardinality assumptions. -/
open Submodule
namespace RankCount

variable {K V J A : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]

/-- Encode the space of coordinate tests that kill a vector by a tuple
of coordinate indices. A missing entry denotes padding. -/
theorem zero_code (f : J → Module.Dual K V) (x : V) :
    ∃ c : Fin (Module.finrank K V) → Option J, ∀ y : V,
      (∀ i j, c i = some j → f j y = 0) ↔
        ∀ j, f j x = 0 → f j y = 0 := by
  classical
  let P := {j : J // f j x = 0}
  let ev : P → Module.Dual K V := fun j => f j.val
  obtain ⟨B,r,_,sp,li⟩ := exists_linearIndependent' K ev
  let : Finite B := li.finite
  let : Fintype B := Fintype.ofFinite B
  have dim : Fintype.card B ≤ Module.finrank K V := by
    have d := li.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at d
  let code : Fin (Module.finrank K V) → Option J :=
    fun i => if h : i.val < Fintype.card B then
      some (r ((Fintype.equivFin B).symm ⟨i.val,h⟩)).val else none
  refine ⟨code, fun y => ⟨?_,?_⟩⟩
  · intro hit j hj
    let L : Module.Dual K V →ₗ[K] K := LinearMap.applyₗ (R := K) y
    have sub : span K (Set.range ev) ≤ LinearMap.ker L := by
      rw [← sp]
      apply span_le.mpr
      rintro _ ⟨b,rfl⟩
      let n := Fintype.equivFin B b
      let i : Fin (Module.finrank K V) := ⟨n.val,lt_of_lt_of_le n.isLt dim⟩
      change f (r b).val y = 0
      apply hit i
      have ht : i.val < Fintype.card B := n.isLt
      simp only [code,dite_eq_left ht]
      have idn : (⟨i.val,ht⟩ : Fin (Fintype.card B)) = Fintype.equivFin B b := rfl
      rw [idn, Equiv.symm_apply_apply]
    have mem : f j ∈ span K (Set.range ev) :=
      subset_span (show f j ∈ Set.range ev from ⟨⟨j,hj⟩,rfl⟩)
    exact sub mem
  · intro zeros i j e
    apply zeros j
    unfold code at e
    split at e
    · exact Option.some.inj e ▸ (r _).property
    · contradiction

/-- A family identified by its coordinate support inside a space
of dimension t has cardinality at most (m+1)^t. -/
theorem distinct_supports [Fintype A] [Fintype J] (f : J → Module.Dual K V) (x : A → V)
    (h : ∀ a b, (∀ j, f j (x a) = 0 ↔ f j (x b) = 0) → a = b) :
    Fintype.card A ≤ (Fintype.card J + 1) ^ Module.finrank K V := by
  classical
  choose c hc using fun a => zero_code f (x a)
  have oneWay (a b : A) (eq : c a = c b) :
      ∀ j, f j (x a) = 0 → f j (x b) = 0 := by
    apply (hc a (x b)).mp
    rw [eq]
    exact (hc b (x b)).mpr (fun _ p => p)
  have inj : Function.Injective c :=
    fun a b eq => h a b fun j => ⟨oneWay a b eq j,oneWay b a eq.symm j⟩
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    using Fintype.card_le_of_injective c inj

end RankCount
