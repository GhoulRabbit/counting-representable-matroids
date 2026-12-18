import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! A label is decoded from a fixed linear relation after all
off-basis labels have been specified.  The encoding of a label is
allowed to depend on its index, including the label of a competing test. -/
open Finset
namespace RankCount

variable {K M I J L : Type} [Field K] [AddCommGroup M] [Module K M]
variable [Fintype I] {x : I → M} {a : I → K} {tag : I → L → J → K}

/-- The tag coordinates imposed by the one possible expansion of the core projection. -/
def consistentTag (x : I → M) (a : I → K) (tag : I → L → J → K)
    (b : I → L) (z : J → M) : Prop :=
  ∀ j, ∑ i, (a i * tag i (b i) j) • x i = z j

theorem decode (T : Finset I)
    (hx : LinearIndependent K (fun i : T => x i.val))
    (ha : ∀ i ∈ T, a i ≠ 0) (ht : ∀ i, Function.Injective (tag i))
    {b c : I → L} {z : J → M} (hb : consistentTag x a tag b z)
    (hc : consistentTag x a tag c z) (hout : ∀ i ∉ T, b i = c i) : b = c := by
  classical
  funext i
  by_cases hi : i ∈ T
  · apply ht i
    funext j
    let d : I → K := fun l => a l * tag l (b l) j - a l * tag l (c l) j
    have hz : ∑ l ∈ T, d l • x l = 0 := by
      calc
        _ = ∑ l, d l • x l := by
          apply sum_subset (subset_univ T)
          intro l _ hl
          simp [d, hout l hl]
        _ = 0 := by simp only [d, sub_smul, sum_sub_distrib, hb j, hc j, sub_self]
    have he : ∑ l : T, d l.val • x l.val = 0 := by
      change ∑ l ∈ T.attach, d l.val • x l.val = 0
      rw [Finset.sum_attach T (fun l => d l • x l)]
      exact hz
    have hh : d i = 0 :=
      Fintype.linearIndependent_iff.mp hx (fun l => d l.val) he ⟨i,hi⟩
    exact mul_left_cancel₀ (ha i hi) (sub_eq_zero.mp hh)
  · exact hout i hi

theorem collision_count [Fintype L] [DecidableEq I] (T : Finset I)
    (hx : LinearIndependent K (fun i : T => x i.val))
    (ha : ∀ i ∈ T, a i ≠ 0) (ht : ∀ i, Function.Injective (tag i))
    (z : L → J → M) (bad : Finset (I → L))
    (ex : ∀ b ∈ bad, ∃ l, consistentTag x a tag b (z l)) :
    bad.card ≤ Fintype.card L ^ (Fintype.card I - T.card) * Fintype.card L := by
  classical
  choose l hl using (fun b : bad => ex b.val b.property)
  let code : bad → ({i : I // i ∉ T} → L) × L :=
    fun b => (fun i => b.val i.val, l b)
  have inj : Function.Injective code := by
    intro b c h
    apply Subtype.ext
    have h' : l b = l c := congrArg Prod.snd h
    have he := hl b
    rw [h'] at he
    apply decode T hx ha ht he (hl c)
    intro i hi
    exact congrFun (congrArg Prod.fst h) (⟨i,hi⟩ : {i : I // i ∉ T})
  have count := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_subtype_compl (fun i => i ∈ T), Fintype.card_coe] at count
  exact count

theorem many_clear {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (bad : A → Finset B) (weight : A → ℕ)
    (hc : ∀ x, (bad x).card ≤ weight x)
    (h : 2 * ∑ x, weight x ≤ Fintype.card B) :
    Fintype.card B ≤ 2 * (univ \ univ.biUnion bad).card := by
  have le : (univ.biUnion bad).card ≤ ∑ x, weight x :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun x _ => hc x))
  have eq := Finset.card_sdiff_add_card_eq_card (subset_univ (univ.biUnion bad))
  rw [card_univ] at eq
  omega

end RankCount
