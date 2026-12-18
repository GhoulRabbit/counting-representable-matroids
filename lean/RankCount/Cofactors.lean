import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Exact first variation for an arbitrary finite index type. The two
hypotheses on kernels are the normalizations supplied by interpolation. -/
open Matrix Finset
namespace RankCount

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {B : Matrix I I K} {t : I} {u x : I → K}

/-- The (i,j)-cofactor is the corresponding entry of the normalized outer
product, times the cofactor at (t,t). -/
theorem outer_cofactor (sing : B.det = 0)
    (left : ∀ v : I → K, (∀ j, ∑ k, v k * B k j = 0) → ∀ i, v i = v t * u i)
    (right : ∀ v : I → K, (∀ i, ∑ k, B i k * v k = 0) → ∀ j, v j = v t * x j)
    (i j : I) : B.adjugate j i = B.adjugate t t * u i * x j := by
  have l := Matrix.adjugate_mul B
  have r := Matrix.mul_adjugate B
  rw [sing, zero_smul] at l r
  have hx : B.adjugate j i = B.adjugate t i * x j := by
    apply right (fun k => B.adjugate k i) _ j
    intro a
    rw [← Matrix.mul_apply, r, Matrix.zero_apply]
  have hu : B.adjugate t i = B.adjugate t t * u i := by
    apply left (fun k => B.adjugate t k) _ i
    intro b
    rw [← Matrix.mul_apply, l, Matrix.zero_apply]
  exact hx.trans (congrArg (· * x j) hu)

/-- Multilinearity gives the sum of single-column replacements as
the linear term of the determinant. No division by a factorial. -/
theorem first_variation (sing : B.det = 0)
    (left : ∀ v : I → K, (∀ j, ∑ k, v k * B k j = 0) → ∀ i, v i = v t * u i)
    (right : ∀ v : I → K, (∀ i, ∑ k, B i k * v k = 0) → ∀ j, v j = v t * x j)
    (H : Matrix I I K) :
    (∑ j, (B.updateCol j (fun i => H i j)).det) =
      B.adjugate t t * ∑ i, ∑ j, u i * H i j * x j := by
  rw [Finset.sum_comm (f := fun i j => u i * H i j * x j), Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  change (∑ i, B.adjugate j i * H i j) = _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [outer_cofactor sing left right i j]
  ring

end RankCount
