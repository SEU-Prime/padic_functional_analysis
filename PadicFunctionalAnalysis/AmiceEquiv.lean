/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import PadicFunctionalAnalysis.BoundedSeries
import PadicFunctionalAnalysis.Comp
import Mathlib.RingTheory.PowerSeries.Binomial
import PadicFunctionalAnalysis.Lemmas2
import PadicFunctionalAnalysis.PsiandVar
import PadicFunctionalAnalysis.AmiceTrans
import PadicFunctionalAnalysis.ColmezTrans
/-!
# BoundedPowerSeries
## Main Definitions
## References
-/


set_option maxHeartbeats 0
open Finset Function Filter PowerSeries LaurentSeries
noncomputable section
namespace PowerSeries

variable (p:ℕ)[hp:Fact (Nat.Prime p)]{E : Type*}[NormedCommRing E]
[Algebra ℤ_[p] E]

lemma has_comp'(c:ℤ_[p]){f : E⟦X⟧}: f.HasComp ((binomialSeries E c)-1):= HasComp_of_constantCoeff_eq_zero (by simp)

variable [IsUltrametricDist E]
lemma has_comp (c:ℤ_[p])(f:(BoundedPowerSeries E)):(f.1).HasComp
  ((binomialSeries E c)-1):=has_comp' _ _
 /-[IsBoundedSMul ℤ_[p] E] [NormMulClass E] [NormOneClass E] [CompleteSpace E]
  [Nontrivial E]-/
variable [IsBoundedSMul ℤ_[p] E] [NormMulClass E][NormOneClass E]


lemma Bounded_to_Bounded (c:ℤ_[p])(f:(BoundedPowerSeries E)):
∃ C, ∀ x y, dist (coeff x (f ∘ᶠ ((binomialSeries E c)-1)))
(coeff y (f ∘ᶠ ((binomialSeries E c)-1))) ≤ C :=⟨‖f‖,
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
  have: (coeff x) (((binomialSeries E c)-1)^i) =(coeff x) (algebraMap _ _ (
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
  have: (coeff y) (((binomialSeries E c)-1)^i) =(coeff y) (algebraMap _ _ (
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


lemma g_action_equiv {a b :ℤ_[p]}{f:(BoundedPowerSeries E)} : (f ∘ᶠ ((binomialSeries E b)-1)) ∘ᶠ ((binomialSeries E a) - 1)
=f ∘ᶠ ((binomialSeries E (a*b)) - 1)  :=by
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
      show (1:ℤ_[p])=(1:ℕ) by rfl, Ring.choose_natCast]
      refine smul_eq_zero_of_left (by simpa using (Nat.choose_eq_zero_iff.mpr j4)) 1
    simp only [this, comp_X]
  map_mul' _ _ := by ext _ ; simp[g_action_equiv]


noncomputable def varphi :(BoundedPowerSeries E)  →ₐ[E]
 (BoundedPowerSeries E) := (G_action (p:=p) p)


instance :  Algebra ((⊤ :Subalgebra E _).map (varphi p (E:=E))) (BoundedPowerSeries E)
 :=(Subalgebra.map (varphi p) ⊤).toAlgebra


variable[CharZero E][CompleteSpace E]
lemma G_action_equiv (a : ℤ_[p]) :   G_action p a ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E)) =
 (PadicInt.Amice_iso_2 (p:=p) (E:=E)) ∘  (PadicInt.G_action p (E := E) a)  :=by
  refine funext fun f => ?_
  simp[G_action, PadicInt.Amice_iso_2, PadicInt.Amice_iso]
  refine ext fun n => ?_
  have h1 (x: ℕ → C(ℤ_[p], E)) (l1 :(support ((fun i ↦ (x i)))).Finite ): ∑ᶠ (i : ℕ), f (x i)=
  f (∑ᶠ (i : ℕ), x i) :=by
    simp only [finsum]
    have l1: (support ((fun i ↦ (x i)) ∘ PLift.down)).Finite :=by
      have d: support ((fun i ↦ (x i)) ∘ PLift.down) ≃ support ((fun i ↦ (x i))) :=by
        refine Set.BijOn.equiv PLift.down (Set.BijOn.mk (fun ⦃x_1⦄ a ↦ a)
        (Set.injOn_of_eq_iff_eq (support ((fun i ↦ x i) ∘ PLift.down))  fun x y => PLift.down_inj)
        fun s hs => by simpa using hs)
      exact (Equiv.set_finite_iff (id d.symm)).mp l1
    have l3:(support ((fun i ↦ f (x i)) ∘ PLift.down)).Finite :=by
      exact Set.Finite.subset l1 (support_subset_iff'.mpr fun s hs => (by simp[show x s.down = 0 by simpa using hs]))
    simp [l1, ↓reduceDIte, l3]
    have : l3.toFinset ⊆ l1.toFinset  :=by sorry
    have:  ∑ i ∈ l1.toFinset, f (x i.down) = ∑ i ∈ l3.toFinset, f (x i.down) +
     ∑ i ∈ l1.toFinset \l3.toFinset, f (x i.down) :=by sorry
    simp only [this, left_eq_add]
    refine sum_eq_zero fun t ht => (by simp at ht ; exact ht.2)
  have : (support ((fun i => (coeff n) ((binomialSeries E a - (1 :E⟦X⟧)) ^ i)
   • mahler (p:=p) i • (1 : C(ℤ_[p], E))))).Finite :=by
    have: support ((fun i => (coeff n) ((binomialSeries E a - (1 :E⟦X⟧)) ^ i)
    • mahler (p:=p) i • (1 : C(ℤ_[p], E))) ) ⊆ range (n + 1) :=by
      refine support_subset_iff'.mpr fun x hx => ?_
      simp at hx
      refine smul_eq_zero_of_left ?_ (mahler x • 1)
      have (f: E⟦X⟧)(hx : X^ (n+1) ∣  f): (coeff n) f =0 :=by
        refine coeff_of_lt_order n ?_
        simp[PowerSeries.order_eq_emultiplicity_X]
        rcases (Classical.em (FiniteMultiplicity X f)) with j1| j2
        simp only [emultiplicity, j1, ↓reduceDIte, Nat.cast_lt, Nat.lt_find_iff, not_not]
        intro s is
        refine dvd_trans (pow_dvd_pow X (by simpa using is)) hx
        simp[emultiplicity, j2]
      refine this _ ?_
      have: X ∣ (binomialSeries E a - (1 :E⟦X⟧)) :=sorry
      refine dvd_trans ((pow_dvd_pow X hx)) (pow_dvd_pow_of_dvd this x)
    refine Set.Finite.subset (finite_toSet (range (n + 1))) this
  simp only [comp, show ∀ (n : BoundedContinuousFunction ℕ E), mk n = mk n.1.1 by exact fun n ↦ rfl,
  show ∀ f : E⟦X⟧, f.HasComp (binomialSeries E a - 1) by refine fun n ↦ (HasComp_of_constantCoeff_eq_zero (by simp)),
  ↓reduceIte, coeff_mk, PadicInt.G_action, AlgHom.coe_mk, RingHom.coe_mk,
  MonoidHom.coe_mk, OneHom.coe_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,mul_comm,
  ← smul_eq_mul,← (ContinuousLinearMap.map_smul_of_tower f _ _),h1 _ this]
  refine DFunLike.congr rfl ?_

  sorry
lemma A_action_equiv  (a : ℤ_[p]) (μ):    (AdicSeries.binomialSeries p E a) • ((PadicInt.Amice_iso_2 (p:=p) (E:=E)) μ) =
 (PadicInt.Amice_iso_2 (p:=p) (E:=E))  ((PadicInt.Add_action p (E := E) a) μ)  :=by sorry

 
variable [CharZero E][CompleteSpace E]
lemma psi_exsit (f : BoundedPowerSeries E): ∃! x: Fin p → BoundedPowerSeries E ,
f = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi p (x i) :=by
  have :=PadicInt.Measure_decomposition p ((PadicInt.Amice_iso_2 (p:=p) (E:=E)).symm f)
  have (i :Fin p) : ∃ s , (PadicInt.Add_action p i)  ((PadicInt.varphi p (E:=E) ) s) =
   (PadicInt.Measure_decomposition p ((PadicInt.Amice_iso_2 (p:=p) (E:=E)).symm f)) i :=by
     simpa using ((PadicInt.Measure_decomposition p ((PadicInt.Amice_iso_2 (p:=p) (E:=E)).symm f) i).2)
  simp only [Set.top_eq_univ] at this
  choose s1 s2 using this
  refine existsUnique_of_exists_of_unique  ⟨fun i => ((PadicInt.Amice_iso_2 (p:=p) (E:=E))) (s1 i) , ?_ ⟩ ?_
  have : (PadicInt.Amice_iso_2 (p:=p) (E:=E)) ((PadicInt.Amice_iso_2 (p:=p) (E:=E)).symm f) =f  :=by simp
  rw[← this, PadicInt.Measure_sum p ((PadicInt.Amice_iso_2 (p:=p) (E:=E)).symm f)]
  simp only [Set.top_eq_univ, ← s2, map_sum]
  refine sum_equiv (finCongr rfl) (fun i ↦ ⟨fun j => by simp,fun j => by simp⟩) fun i hi => ?_
  simp only [finCongr_refl, Equiv.refl_apply]
  rw[← (A_action_equiv p  (E:= E) _ _)]
  have {f}: (G_action p p ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E))) f =
 ((PadicInt.Amice_iso_2 (p:=p) (E:=E)) ∘  (PadicInt.G_action p (E := E) p))  f :=by
    simp only[G_action_equiv]
  simp at this
  simp only[PadicInt.varphi, varphi, this]
  sorry


noncomputable def psi: (BoundedPowerSeries E)  →ₗ[E]
 (BoundedPowerSeries E)  where
   toFun x := (psi_exsit p x).choose 0
   map_add' x y:=by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p y)
    obtain ⟨h3,l3⟩ :=Exists.choose_spec (psi_exsit p (x+y))
    have : x+y = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi p (((psi_exsit p x).choose i) +
     ((psi_exsit p y).choose i)) :=by simpa[h1, h2, map_add, LeftDistribClass.left_distrib] using Eq.symm sum_add_distrib
    simp[← (l3 _ this)]
   map_smul' a x:= by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p (a•x))
    have : a • x = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi p (a • (psi_exsit p x).choose i)  :=by
      simp[map_smul, Algebra.mul_smul_comm, h1, smul_sum]
    simp[← (l2 _ this)]


lemma varphi_is_inverse  : (psi p (E:=E)) ∘ (varphi p (E:=E))  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, comp_apply, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (varphi p f))
  have : (varphi p f) =∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi p (if i = 0 then f else 0) :=by sorry
  simp[← (l1 _ this)]


lemma varphi_equiv  :   psi p ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E)) =
 (PadicInt.Amice_iso_2 (p:=p) (E:=E)) ∘  (PadicInt.psi p (E:=E) )  :=by
  have: (psi p (E:=E)) ∘ (varphi p (E:=E))  ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E)) =
 (PadicInt.Amice_iso_2 (p:=p) (E:=E)) ∘  (PadicInt.psi p (E:=E) ) ∘  (PadicInt.varphi p (E:=E) )  :=by
    have: (psi p (E:=E)) ∘ (varphi p (E:=E))  ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E)) =
     ((psi p (E:=E)) ∘ (varphi p (E:=E)))  ∘ (PadicInt.Amice_iso_2 (p:=p) (E:=E)) :=by exact
       rfl
    simp[this,varphi_is_inverse ,PadicInt.varphi_is_inverse]


  sorry
