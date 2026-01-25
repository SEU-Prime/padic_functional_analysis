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



#check IsUltrametricDist.norm_add_le_max
/-move it-/
lemma IsUltrametricDist.Nonarchimedean {E :  Type*}[SeminormedAddCommGroup E]
  [IsUltrametricDist E]{α : Type*} {F : α → E} {t : ℝ} {s : Finset α} :
    s.Nonempty → (∀ i ∈ s, ‖F i‖  < t) →  ‖(∑ i ∈ s, F i)‖  < t := by
  classical
  refine s.induction_on (by rintro ⟨-, ⟨⟩⟩) ?_
  rintro a S haS IH - ht
  by_cases hs : S.Nonempty
  · rw [Finset.sum_insert haS]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _ )
      (max_lt (ht a (Finset.mem_insert_self a S))
      (IH hs fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)))
  · simp_all

lemma tsum_fun_zero {α : Type*} {β : Type*} [AddCommMonoid α] [TopologicalSpace α] {L : SummationFilter β}
  {f : β → α} (hfg : ∀ (b : β), f b = 0) : ∑'[L] (b : β), f b = 0 := by
  simpa using tsum_congr hfg

end l1
