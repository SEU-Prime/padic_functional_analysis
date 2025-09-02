/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import PadicFunctionalAnalysis.BoundedSeries
import PadicFunctionalAnalysis.Comp
import Mathlib.RingTheory.PowerSeries.Binomial
import PadicFunctionalAnalysis.Lemmas2
/-!
# BoundedPowerSeries
## Main Definitions
## References
-/

open Finset Function Filter PowerSeries LaurentSeries
noncomputable section
namespace PowerSeries

variable (p:ℕ)[hp:Fact (Nat.Prime p)]{E : Type*}[NormedCommRing E]
[Algebra ℤ_[p] E]

lemma has_comp'(c:ℤ_[p]){f:E⟦X⟧}:f.HasComp
  ((binomialSeries E c)-1):=HasComp_of_constantCoeff_eq_zero (by simp[binomialSeries])
variable [IsUltrametricDist E]
lemma has_comp (c:ℤ_[p])(f:(BoundedPowerSeries E)):(f.1).HasComp
  ((binomialSeries E c)-1):=has_comp' _ _
 /-[IsBoundedSMul ℤ_[p] E] [NormMulClass E] [NormOneClass E] [CompleteSpace E]
  [Nontrivial E]-/
variable [IsBoundedSMul ℤ_[p] E] [NormMulClass E][NormOneClass E]


lemma Bounded_to_Bounded (c:ℤ_[p])(f:(BoundedPowerSeries E)):
∃ C, ∀ x y, dist (coeff E x (f ∘ᶠ ((binomialSeries E c)-1)))
(coeff  E y (f ∘ᶠ ((binomialSeries E c)-1))) ≤ C :=⟨‖f‖,
fun x y => by
  simp only [NormedAddGroup.dist_eq,sub_eq_add_neg]
  refine  le_trans'  ?_ (IsUltrametricDist.norm_add_le_max _ _ )
  simp only [norm_neg, BoundedPowerSeries_norm_eq, sup_le_iff]
  refine ⟨?_ ,?_⟩
  simp only [← sub_eq_add_neg, coeff_comp (has_comp p c f)]
  rw[← tsum_eq_finsum ?_]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
   (fun i => ?_)
  rw[norm_mul,← mul_one ‖norm_mk f‖]
  refine mul_le_mul_of_nonneg (by simpa[← BoundedPowerSeries_norm_mk]  using 
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk f) i) ?_ (norm_nonneg _) (zero_le_one' ℝ)
  have map {f}:(algebraMap ℤ_[p]⟦X⟧ E⟦X⟧) f = PowerSeries.map 
    (algebraMap ℤ_[p] E)  f:=rfl
  have: (coeff E x) (((binomialSeries E c)-1)^i) =(coeff E x) (algebraMap _ _ (
   (((binomialSeries ℤ_[p] c)-1)^i) )):=by 
    refine LinearMap.congr_arg ?_
    simp
    refine (congrFun (congrArg HPow.hPow ?_) i)
    simp 
    refine ext fun t => ?_
    simp only [map, binomialSeries_coeff, coeff_map, smul_eq_mul, mul_one]
    exact Eq.symm (Algebra.algebraMap_eq_smul_one (Ring.choose c t))
  rw[this,map]  
  have:((PowerSeries.map (algebraMap ℤ_[p] E)) ((binomialSeries ℤ_[p] c - 1) ^ i))=
  PowerSeries.map (algebraMap ℤ_[p] E) ((binomialSeries ℤ_[p] c - 1) ^ i) :=by 
    simp only [map_pow, map_sub, map_one]
  rw[← this,PowerSeries.coeff_map]
  exact Norm_le_one _ _
  obtain ⟨d,hc⟩:=has_comp p c f x
  refine BddAbove.finite (bddAbove_def.mpr ⟨d, (fun g hg => ?_ )⟩)
  by_contra hs
  simp only [not_le] at hs
  simp only [mem_support, ne_eq] at hg
  refine hg (hc g (Nat.le_of_succ_le hs))

  simp only [← sub_eq_add_neg, coeff_comp (has_comp p c f)]
  rw[← tsum_eq_finsum ?_]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
   (fun i => ?_)
  rw[norm_mul,← mul_one ‖norm_mk f‖]
  refine mul_le_mul_of_nonneg (by simpa[← BoundedPowerSeries_norm_mk]  using 
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk f) i) ?_ (norm_nonneg _) (zero_le_one' ℝ)
  have map {f}:(algebraMap ℤ_[p]⟦X⟧ E⟦X⟧) f = PowerSeries.map 
    (algebraMap ℤ_[p] E)  f:=rfl
  have: (coeff E y) (((binomialSeries E c)-1)^i) =(coeff E y) (algebraMap _ _ (
   (((binomialSeries ℤ_[p] c)-1)^i) )):=by 
    refine LinearMap.congr_arg ?_
    simp
    refine (congrFun (congrArg HPow.hPow ?_) i)
    simp 
    refine ext fun t => ?_
    simp only [map, binomialSeries_coeff, coeff_map, smul_eq_mul, mul_one]
    exact Eq.symm (Algebra.algebraMap_eq_smul_one (Ring.choose c t))
  rw[this,map]  
  have:((PowerSeries.map (algebraMap ℤ_[p] E)) ((binomialSeries ℤ_[p] c - 1) ^ i))=
  PowerSeries.map (algebraMap ℤ_[p] E) ((binomialSeries ℤ_[p] c - 1) ^ i) :=by 
    simp only [map_pow, map_sub, map_one]
  rw[← this,PowerSeries.coeff_map]
  exact Norm_le_one _ _
  obtain ⟨d,hc⟩:=has_comp p c f y
  refine BddAbove.finite (bddAbove_def.mpr ⟨d, (fun g hg => ?_ )⟩)
  by_contra hs
  simp only [not_le] at hs
  simp only [mem_support, ne_eq] at hg
  refine hg (hc g (Nat.le_of_succ_le hs))  ⟩


lemma G_action_equiv {a b :ℤ_[p]}{f:(BoundedPowerSeries E)} : (f ∘ᶠ ((binomialSeries E b)-1))∘ᶠ ((binomialSeries E a)-1)
=f ∘ᶠ ((binomialSeries E (a*b))-1)  :=by 
  ext s
  simp[comp, has_comp p b f, has_comp p (a * b) f, has_comp' p a ,↓reduceIte, coeff_mk]
  refine finsum_congr fun g => ?_

  sorry

noncomputable def G_action :
ℤ_[p] →* ((BoundedPowerSeries E) →ₐ[E] (BoundedPowerSeries E)) where
  toFun c:={
    toFun f:=⟨f ∘ᶠ ((binomialSeries E c)-1),Bounded_to_Bounded p c f⟩
    map_one' :=by simp; rfl
    map_mul' _ _:=Subtype.eq (mul_comp (has_comp p c _) (has_comp p c _))
    map_zero' :=by simp; rfl
    map_add' _ _:=Subtype.eq (add_comp (has_comp p c _) (has_comp p c _))
    commutes' q:=by
      refine Subtype.eq ?_
      have:(algebraMap E (BoundedPowerSeries E) q).1
        =(algebraMap  E E⟦X⟧) q:=by rfl
      simp only [this, algebraMap_eq, C_comp]
  }
  map_one' :=by
    ext f n
    simp only [AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.one_apply]
    have:(binomialSeries E (1:ℤ_[p]) - 1) = PowerSeries.X (R := E):=by 
      refine ext fun s => ?_
      simp only [map_sub, binomialSeries_coeff, coeff_one]
      rcases (Nat.eq_zero_or_pos s) with j1|j2
      simp only [j1, Ring.choose_zero_right', pow_zero, one_smul, ↓reduceIte, sub_self,
        coeff_zero_X]
      rcases (show s=1 ∨ s>1 by exact LE.le.eq_or_lt' j2) with j3|j4
      simp only [j3, Ring.choose_one_right', one_pow, one_smul, one_ne_zero, ↓reduceIte, sub_zero,
        coeff_one_X]
      simp only [Nat.ne_zero_of_lt j2, ↓reduceIte, sub_zero, coeff_X, Nat.ne_of_lt' j4,
      show (1:ℤ_[p])=(1:ℕ) by rfl ,Ring.choose_eq_nat_choose]
      refine smul_eq_zero_of_left (by simpa using (Nat.choose_eq_zero_iff.mpr j4)) 1
    simp only [this, comp_X]
  map_mul' _ _ := by ext _ ; simp[G_action_equiv]

/-where
  toFun f:=⟨f ∘ᶠ ((binomialSeries E c)-1),Bounded_to_Bounded p c f⟩
  map_one' :=by
   simp only [OneMemClass.coe_one, one_comp]
   rfl
  map_mul' a b:=by
   simp only [Subring.coe_mul]
   refine Subtype.eq ?_
   simp only [Subring.coe_mul]
   refine mul_comp (has_comp p c _) (has_comp p c _)

  map_zero' :=by
    simp only [ZeroMemClass.coe_zero, zero_comp]
    rfl
  map_add' a b:=by
   simp only [Subring.coe_add]
   refine Subtype.eq ?_
   simp only [Subring.coe_add]
   refine add_comp (has_comp p c _) (has_comp p c _)
  commutes' a:=by

   sorry
-/

noncomputable def varphi :(BoundedPowerSeries E)  →ₐ[E]
 (BoundedPowerSeries E) := (G_action (p:=p) p)



noncomputable def psi: (BoundedPowerSeries E)  →ₗ[E]
 (BoundedPowerSeries E)  :=sorry
