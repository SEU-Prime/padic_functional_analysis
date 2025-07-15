/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hanliu Jiang
-/
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Cyclotomic.Gal

universe u v w z

variable {R : Type u}

open Ideal Algebra Finset

open scoped Polynomial

section Cyclotomic

variable (p : ℕ)[hp : Fact p.Prime]

local notation "𝓟" => Submodule.span ℤ_[p] {(p : ℤ_[p])}

set_option maxHeartbeats 0


open Polynomial

theorem cyclotomic_comp_X_add_one_isEisensteinAt :
    ((cyclotomic p ℤ_[p]).comp (X + 1)).IsEisensteinAt 𝓟 := by
  refine Monic.isEisensteinAt_of_mem_of_notMem ?_
      (Ideal.IsPrime.ne_top <| (Ideal.span_singleton_prime (mod_cast hp.out.ne_zero)).2 <|
       ?_) (fun {i hi} => ?_) ?_
  · rw [show (X + 1 : ℤ_[p][X]) = X + C 1 by simp]
    refine (cyclotomic.monic p ℤ_[p]).comp (monic_X_add_C 1) fun h => ?_
    rw [natDegree_X_add_C] at h
    simp at h

  · exact PadicInt.prime_p
  · rw [cyclotomic_prime, geom_sum_X_comp_X_add_one_eq_sum, ← lcoeff_apply, map_sum]
    conv =>
      congr
      congr
      next => skip
      congr
      next => skip
      ext
      rw [lcoeff_apply, ← C_eq_natCast, C_mul_X_pow_eq_monomial, coeff_monomial]
    simp only [submodule_span_eq, sum_ite_eq', mem_range]
    rw [natDegree_comp,show (X + 1 : ℤ_[p][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic, Nat.totient_prime hp.out] at hi
    simp only [hi.trans_le (Nat.sub_le _ _), ↓reduceIte, mem_span_singleton]
    choose u gu using (hp.out.dvd_choose_self i.succ_ne_zero (lt_tsub_iff_right.1 hi))
    simp only [gu, Nat.cast_mul, dvd_mul_right]
  ·
    rw [coeff_zero_eq_eval_zero, eval_comp, cyclotomic_prime, eval_add, eval_X, eval_one, zero_add,
     eval_geom_sum, one_geom_sum, Ideal.submodule_span_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro h
    choose u su using h
    have:¬ ‖(p:ℤ_[p])‖ = (↑p)⁻¹ :=by
     rw[su]
     refine ne_iff_lt_or_gt.mpr (Or.symm (Or.inr ?_))
     simp only [norm_mul, norm_pow, PadicInt.norm_p ]
     rw[← mul_one (p:ℝ)⁻¹]
     refine mul_lt_mul_of_pos_of_nonneg' ?_ ?_ ?_ ?_
     simp only [mul_one]
     refine pow_lt_self_of_lt_one₀ ?_ ?_ ?_
     simp only [inv_pos, Nat.cast_pos]
     exact Nat.pos_of_neZero p
     refine inv_lt_one_of_one_lt₀ ?_
     simp only [Nat.one_lt_cast]
     refine Nat.Prime.one_lt hp.1
     exact Nat.one_lt_two
     exact PadicInt.norm_le_one u
     refine norm_pos_iff.mpr ?_
     by_contra s
     rw[s] at su
     simp only [mul_zero, Nat.cast_eq_zero] at su
     exact (NeZero.ne p) su
     simp only [inv_nonneg, Nat.cast_nonneg]
    exact this (PadicInt.norm_p (p:=p))



theorem cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt  (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)).IsEisensteinAt 𝓟 := by
  refine Monic.isEisensteinAt_of_mem_of_notMem ?_
      (Ideal.IsPrime.ne_top <| (Ideal.span_singleton_prime (mod_cast hp.out.ne_zero)).2 <|
       ?_) ?_ ?_
  · rw [show (X + 1 : ℤ_[p][X]) = X + C 1 by simp]
    refine (cyclotomic.monic _ ℤ_[p]).comp (monic_X_add_C 1) fun h => ?_
    rw [natDegree_X_add_C] at h
    simp at h
  · exact PadicInt.prime_p
  · intro i si
    rcases (Nat.eq_zero_or_pos i) with j1|j2
    rw[j1,(coeff_zero_eq_eval_zero _)]
    simp only [submodule_span_eq, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime_pow, mem_span_singleton,dvd_refl]
    rw[cyclotomic_prime_pow_eq_geom_sum]
    simp only [submodule_span_eq, Polynomial.sum_comp, pow_comp, X_comp, finset_sum_coeff, mem_span_singleton]
    refine dvd_sum ?_
    intro s rs
    simp only [mem_range] at rs
    simp only [← pow_mul,coeff_X_add_one_pow]
    have:p ∣ ((p ^ n * s).choose i) :=by
     sorry
    choose r sr using this
    rw[sr]
    simp only [Nat.cast_mul, dvd_mul_right]
    exact hp.1


  · rw [coeff_zero_eq_eval_zero, eval_comp, cyclotomic_prime_pow_eq_geom_sum hp.out, eval_add,
      eval_X, eval_one, zero_add, eval_finset_sum]
    simp only [eval_pow, eval_X, one_pow, sum_const, card_range, Nat.smul_one_eq_cast,
      submodule_span_eq, Ideal.submodule_span_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro h
    choose u su using h
    have:¬ ‖(p:ℤ_[p])‖ = (↑p)⁻¹ :=by
     rw[su]
     refine ne_iff_lt_or_gt.mpr (Or.symm (Or.inr ?_))
     simp only [norm_mul, norm_pow, PadicInt.norm_p ]
     rw[← mul_one (p:ℝ)⁻¹]
     refine mul_lt_mul_of_pos_of_nonneg' ?_ ?_ ?_ ?_
     simp only [mul_one]
     refine pow_lt_self_of_lt_one₀ ?_ ?_ ?_
     simp only [inv_pos, Nat.cast_pos]
     exact Nat.pos_of_neZero p
     refine inv_lt_one_of_one_lt₀ ?_
     simp only [Nat.one_lt_cast]
     refine Nat.Prime.one_lt hp.1
     exact Nat.one_lt_two
     exact PadicInt.norm_le_one u
     refine norm_pos_iff.mpr ?_
     by_contra s
     rw[s] at su
     simp only [mul_zero, Nat.cast_eq_zero] at su
     exact (NeZero.ne p) su
     simp only [inv_nonneg, Nat.cast_nonneg]
    exact this (PadicInt.norm_p (p:=p))



noncomputable instance: NormalizationMonoid ℤ_[p] :=UniqueFactorizationMonoid.normalizationMonoid


noncomputable instance :NormalizedGCDMonoid ℤ_[p]:=UniqueFactorizationMonoid.toNormalizedGCDMonoid ℤ_[p]

theorem cyclotomic_build (n:ℕ):Irreducible (cyclotomic (p ^ (n + 1)) ℚ_[p]) :=by
  rw[←  map_cyclotomic _ (algebraMap ℤ_[p] ℚ_[p]),←
  Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
   (K:=ℚ_[p]) (cyclotomic.isPrimitive _ ℤ_[p])]
  by_contra sa
  rw[irreducible_iff] at sa
  simp only [not_and, not_forall, not_or] at sa
  have f:Irreducible ((cyclotomic (p ^ (n.succ)) ℤ_[p]).comp (X + 1)) :=by
   refine IsEisensteinAt.irreducible (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt _ _) ?_ ?_ ?_
   simp only [submodule_span_eq]
   refine (span_singleton_prime ?_).mpr ( PadicInt.prime_p)
   simp only [ne_eq, Nat.cast_eq_zero]
   exact NeZero.ne p
   refine Monic.isPrimitive ?_
   rw [show (X + 1 : ℤ_[p][X]) = X + C 1 by simp]
   refine (cyclotomic.monic _ ℤ_[p]).comp (monic_X_add_C 1) fun h => ?_
   rw [natDegree_X_add_C] at h
   simp at h
   rw [natDegree_comp,show (X + 1 : ℤ_[p][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic,Nat.succ_eq_add_one, Nat.totient_pos]
   exact Nat.pos_of_neZero (p ^ (n + 1))
  have:¬IsUnit (cyclotomic (p ^ (n + 1)) ℤ_[p]) :=by
    refine not_isUnit_of_natDegree_pos (cyclotomic _ ℤ_[p]) ?_
    simp only [natDegree_cyclotomic, Nat.totient_pos]
    exact Nat.pos_of_neZero (p ^ (n + 1))
  specialize sa this
  choose l1 l2 sh1 sh2 sh3 using sa
  have:¬ Irreducible ((cyclotomic (p ^ (n.succ)) ℤ_[p]).comp (X + 1)):=by
     rw[irreducible_iff]
     simp only [Nat.succ_eq_add_one, not_and, not_forall, not_or]

     intro s
     use (l1.comp (X + 1))
     use (l2.comp (X + 1))
     simp only [exists_and_left, exists_prop]
     constructor
     · rcases (Nat.eq_zero_or_pos l1.natDegree) with ks1|ks2
       rw[eq_C_of_natDegree_eq_zero ks1,C_comp]
       rw[eq_C_of_natDegree_eq_zero ks1] at sh2
       exact sh2
       refine not_isUnit_of_natDegree_pos (l1.comp (X + 1)) ?_
       rw [natDegree_comp,show (X + 1 : ℤ_[p][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
       exact ks2
     · constructor
       · rw[← mul_comp,← sh1]
       · rcases (Nat.eq_zero_or_pos l2.natDegree) with ks1|ks2
         rw[eq_C_of_natDegree_eq_zero ks1,C_comp]
         rw[eq_C_of_natDegree_eq_zero ks1] at sh3
         exact sh3
         refine not_isUnit_of_natDegree_pos (l2.comp (X + 1)) ?_
         rw [natDegree_comp,show (X + 1 : ℤ_[p][X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
         exact ks2
  exact this f

#check Submonoid.powers p
#check Splits (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))
#check IntermediateField.adjoin ℚ_[p] ((cyclotomic (p ^ 3) ℚ_[p]).rootSet (AlgebraicClosure ℚ_[p]))
#check IsCyclotomicExtension (Submonoid.powers p) ℚ_[p]


def Gamma_equiv (L:Type*)[Field L] [Algebra ℚ_[p] L]
[IsCyclotomicExtension (Submonoid.powers p) ℚ_[p] L]: (L ≃ₐ[ℚ_[p]] L) ≃* (ℤ_[p])ˣ :=sorry


def Gamma_field :IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=sorry


instance :IsCyclotomicExtension (Submonoid.powers p) ℚ_[p] (Gamma_field p) :=sorry
