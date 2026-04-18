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
import Mathlib.FieldTheory.Galois.Profinite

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
  refine Monic.isEisensteinAt_of_mem_of_notMem (by simpa using  (cyclotomic.monic p ℤ_[p]).comp (monic_X_add_C 1) (fun h =>
  by simp only[natDegree_X_add_C, one_ne_zero] at h))
   (Ideal.IsPrime.ne_top <| (Ideal.span_singleton_prime (mod_cast hp.out.ne_zero)).2 <|
  PadicInt.prime_p) (fun {i hi} => ?_) ?_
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
    obtain ⟨u,gu⟩ := (hp.out.dvd_choose_self i.succ_ne_zero (lt_tsub_iff_right.1 hi))
    simp only [gu, Nat.cast_mul, dvd_mul_right]
  · rw [coeff_zero_eq_eval_zero, eval_comp, cyclotomic_prime, eval_add, eval_X, eval_one, zero_add,
     eval_geom_sum, one_geom_sum, Ideal.submodule_span_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine fun x => (FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt
    (FiniteMultiplicity.of_prime_left (PadicInt.prime_p) (NeZero.ne (p:ℤ_[p])))
    (by simp only [multiplicity_self, Nat.one_lt_ofNat])) x

theorem cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt  (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)).IsEisensteinAt 𝓟 := by
  refine Monic.isEisensteinAt_of_mem_of_notMem (by simpa using  (cyclotomic.monic _ ℤ_[p]).comp (monic_X_add_C 1) (fun h =>
  by simp only[natDegree_X_add_C, one_ne_zero] at h))
      (Ideal.IsPrime.ne_top <| (Ideal.span_singleton_prime (mod_cast hp.out.ne_zero)).2 <|
       PadicInt.prime_p) (fun {i} si => ?_) ?_
  · rcases (Nat.eq_zero_or_pos i) with j1|j2
    rw[j1,(coeff_zero_eq_eval_zero _)]
    simp only [submodule_span_eq, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime_pow, mem_span_singleton,dvd_refl]
    rw[cyclotomic_prime_pow_eq_geom_sum hp.1]
    simp only [submodule_span_eq, Polynomial.sum_comp, pow_comp, X_comp, finset_sum_coeff, mem_span_singleton]
    refine dvd_sum fun s rs => ?_
    have:p ∣ ((p ^ n * s).choose i) :=by
           sorry
    obtain⟨r,sr⟩:= this
    simp only [← pow_mul, coeff_X_add_one_pow, sr, Nat.cast_mul, dvd_mul_right]
  · simpa only[coeff_zero_eq_eval_zero, eval_comp, cyclotomic_prime_pow_eq_geom_sum hp.out, eval_add,
      eval_X, eval_one, zero_add, eval_finset_sum,eval_pow, eval_X, one_pow, sum_const, card_range, Nat.smul_one_eq_cast,
      submodule_span_eq, Ideal.submodule_span_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using (FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt
    (FiniteMultiplicity.of_prime_left (PadicInt.prime_p) (NeZero.ne (p:ℤ_[p])))
    (by simp only [multiplicity_self, Nat.one_lt_ofNat]))


noncomputable instance: NormalizationMonoid ℤ_[p] :=UniqueFactorizationMonoid.normalizationMonoid

noncomputable instance :NormalizedGCDMonoid ℤ_[p]:=UniqueFactorizationMonoid.toNormalizedGCDMonoid ℤ_[p]

theorem cyclotomic_build (n:ℕ) : Irreducible (cyclotomic (p ^ (n + 1)) ℚ_[p]) :=by
  rw[← map_cyclotomic _ (algebraMap ℤ_[p] ℚ_[p]),←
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

#check IntermediateField.adjoin ℚ_[p] ((Set.iUnion (fun n => (cyclotomic (p ^ n) ℚ_[p]).rootSet (AlgebraicClosure ℚ_[p]))))
#check IsCyclotomicExtension (Submonoid.powers p) ℚ_[p]


noncomputable abbrev Γ_Field :IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] ((Set.iUnion (fun n => (cyclotomic (p ^ n) ℚ_[p]).rootSet (AlgebraicClosure ℚ_[p]))))

instance  : IsGalois ℚ_[p] (Γ_Field p) := sorry

noncomputable abbrev IntermediateField_deg (K : FiniteGaloisIntermediateField ℚ_[p] (Γ_Field p))
 : ℕ := sSup {n |  Splits (((cyclotomic (p ^ n) ℚ_[p])).map (algebraMap ℚ_[p] K))}



noncomputable abbrev IntermediateField_cyc (n : ℕ)
 :  FiniteGaloisIntermediateField ℚ_[p] (Γ_Field p) :=
  FiniteGaloisIntermediateField.adjoin ℚ_[p] ((cyclotomic (p ^ n) ℚ_[p]).rootSet (Γ_Field p))


lemma deg_Functor {K L : FiniteGaloisIntermediateField ℚ_[p] (Γ_Field p)}(le : K ⟶ L) :
IntermediateField_deg p K ≤ IntermediateField_deg p L := by
  sorry

def cyc_Functor {a b : ℕ} (le : a ≤ b) :
IntermediateField_cyc p a ⟶ IntermediateField_cyc p b := by
  sorry


open CategoryTheory Topology

instance : SmallCategory ℕ := Preorder.smallCategory ℕ

def N2 :  (ℕ)ᵒᵖ ⥤  FiniteGrp where
  obj n :=   FiniteGrp.of ((ZMod (p ^ n.1))ˣ)
  map {x y} f := FiniteGrp.ofHom (Units.map (ZMod.castHom (pow_dvd_pow p (le_of_op_hom f)) (ZMod (p ^ y.1))).1)
  map_id n := by
    refine ConcreteCategory.ext ?_
    simp
    rfl
  map_comp {x y z} f g := sorry

#check SplittingField

noncomputable def N3 : (FiniteGaloisIntermediateField ℚ_[p] (Γ_Field p))ᵒᵖ  ≌ (ℕ)ᵒᵖ where
  functor := {
    obj K:= ⟨IntermediateField_deg p K.1⟩
    map f :=  Quiver.Hom.op (LE.le.hom (deg_Functor _ f.unop))
    map_id n := by simp
    map_comp {x y z} f g := eq_of_comp_right_eq fun {Z} ↦ congrFun rfl
  }
  inverse := {
    obj N := ⟨IntermediateField_cyc p N.1⟩
    map {x y} f := (Quiver.Hom.op (cyc_Functor p (le_of_op_hom f)))
    map_id n := id_of_comp_right_id (cyc_Functor p (le_of_op_hom (𝟙 n))).op fun {Y} ↦ congrFun rfl
    map_comp {x y z} f g := eq_of_comp_right_eq fun {Z} ↦ congrFun rfl
  }
  unitIso := sorry
  counitIso := sorry

noncomputable abbrev N4 :(ℕ)ᵒᵖ ⥤ ProfiniteGrp :=
  N2 p ⋙ forget₂ FiniteGrp ProfiniteGrp

noncomputable def N5 : ProfiniteGrp.limit (N4 p) ≃ₜ* (ℤ_[p])ˣ  where
  toFun x := sorry
  invFun := sorry
  left_inv := sorry
  right_inv := sorry
  continuous_toFun := sorry
  continuous_invFun := sorry
  map_mul' := sorry

lemma N6 :   (InfiniteGalois.asProfiniteGaloisGroupFunctor ℚ_[p]
(Γ_Field p)) =  (N3 p).1 ⋙ N4 p := by
  sorry

noncomputable def Γ_equiv :  (ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor ℚ_[p]
(Γ_Field p))).toProfinite.toTop ≃ₜ*  (ℤ_[p])ˣ  where
  toFun x := sorry
  invFun := sorry
  left_inv := sorry
  right_inv := sorry
  continuous_toFun := sorry
  continuous_invFun := sorry
  map_mul' := sorry

instance :IsCyclotomicExtension (Submonoid.powers p) ℚ_[p] (Γ_Field p) := sorry
