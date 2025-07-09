/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import PadicFunctionalAnalysis.BoundedSeries
import PadicFunctionalAnalysis.Comp
import Mathlib.RingTheory.PowerSeries.Binomial
/-!
# BoundedPowerSeries



## Main Definitions


## References
-/
set_option maxHeartbeats 0

open Finset Function Filter   PowerSeries LaurentSeries
noncomputable section


namespace PowerSeries

variable  {p : ℕ} [hp : Fact (Nat.Prime p)] {E : Type*} [NormedCommRing E][IsUltrametricDist E]
  [Algebra ℤ_[p] E]

lemma has_comp (c:ℤ_[p])(f:(BoundedPowerSeries E)) :(f.1).HasComp
  ((binomialSeries E c)-1):=by
   refine HasComp_of_constantCoeff_eq_zero ?_
   simp only [map_sub, constantCoeff_one]
   unfold binomialSeries
   simp only [constantCoeff_mk, Ring.choose_zero_right', pow_zero, one_smul, sub_self]


 /-[IsBoundedSMul ℤ_[p] E] [NormMulClass E] [NormOneClass E] [CompleteSpace E]
  [Nontrivial E]-/
variable [IsBoundedSMul ℤ_[p] E] [NormMulClass E]
lemma Bounded_to_Bounded (c:ℤ_[p])(f:(BoundedPowerSeries E)):
∃ C, ∀ x y, dist (coeff E x (f ∘ᶠ ((binomialSeries E c)-1)))
(coeff  E y (f ∘ᶠ ((binomialSeries E c)-1))) ≤ C :=by
 use ‖f‖
 intro x y
 simp only [NormedAddGroup.dist_eq,sub_eq_add_neg]
 refine  le_trans'  ?_ (IsUltrametricDist.norm_add_le_max _ _ )
 simp only [norm_neg, BoundedPowerSeries_norm_eq, sup_le_iff]
 constructor
 simp only [← sub_eq_add_neg, coeff_comp (has_comp c f)]
 rw[← tsum_eq_finsum ?_]
 refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
 intro i
 simp only [norm_mul]
 sorry
 sorry
 sorry


noncomputable def G_action (c:ℤ_[p]):(BoundedPowerSeries E)  →ₐ[E] (BoundedPowerSeries E)
where
  toFun f:=⟨f ∘ᶠ ((binomialSeries E c)-1),Bounded_to_Bounded c f⟩
  map_one' :=by
   simp only [OneMemClass.coe_one, one_comp]
   rfl
  map_mul' a b:=by
   simp only [Subring.coe_mul]
   refine Subtype.eq ?_
   simp only [Subring.coe_mul]
   refine mul_comp (has_comp c _) (has_comp c _)

  map_zero' :=by
    simp only [ZeroMemClass.coe_zero, zero_comp]
    rfl
  map_add' a b:=by
   simp only [Subring.coe_add]
   refine Subtype.eq ?_
   simp only [Subring.coe_add]
   refine add_comp (has_comp c _) (has_comp c _)
  commutes' a:=by

   sorry


noncomputable def varphi :(BoundedPowerSeries E)  →ₐ[E]
 (BoundedPowerSeries E) := (G_action (p:=p) p)


noncomputable def psi: (BoundedPowerSeries E)  →ₗ[E]
 (BoundedPowerSeries E)  :=sorry


 
