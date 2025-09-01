import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Clopen
import Mathlib.NumberTheory.Padics.MahlerBasis


open Filter
open scoped Topology NNReal

section l1

theorem NormedAddCommGroup.tendsto_atBot {α : Type*} [Nonempty α] [Preorder α]
[IsDirected α (· ≥  ·)]{β : Type*} [SeminormedAddCommGroup β] {f : α → β} {b : β} :
Tendsto f atBot (𝓝 b) ↔ ∀ ε, 0 < ε → ∃ N, ∀ n, N ≥ n → ‖f n - b‖ < ε :=
(atBot_basis.tendsto_iff Metric.nhds_basis_ball).trans (by simp [dist_eq_norm])

end l1

section l2

variable
(p: ℕ )[hp : Fact p.Prime]{E : Type*}[NormedCommRing E]
[Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E][NormOneClass E]

@[simp]
theorem Norm_le_padic (x:ℤ_[p]) : ‖(algebraMap _ _ x : E)‖ ≤ ‖(x:ℤ_[p])‖  :=by
  simpa [← Algebra.algebraMap_eq_smul_one x] using  (dist_smul_pair (x:ℤ_[p]) (1:E) 0)

@[simp]
theorem Norm_le_one (x:ℤ_[p]) : ‖(algebraMap _ _ x : E)‖ ≤ 1  :=by
  refine le_trans (Norm_le_padic _ x) (PadicInt.norm_le_one x)

@[simp]
theorem Z_Norm_le_padic (x:ℤ) : ‖(x : E)‖ ≤ ‖(x:ℤ_[p])‖  :=by
  simpa only [ge_iff_le,← (map_intCast (algebraMap ℤ_[p] E) x), ← Algebra.algebraMap_eq_smul_one (x : ℤ_[p]), smul_zero,
  dist_zero_right, norm_one, mul_one] using (dist_smul_pair (x : ℤ_[p]) (1 : E) 0)

end l2
