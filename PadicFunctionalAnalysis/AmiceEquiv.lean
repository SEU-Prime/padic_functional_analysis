/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import PadicFunctionalAnalysis.PowerSeriesNorm
import PadicFunctionalAnalysis.Comp
import Mathlib.RingTheory.PowerSeries.Binomial
import PadicFunctionalAnalysis.Lemmas2
import PadicFunctionalAnalysis.PsiandVar
import PadicFunctionalAnalysis.AmiceTrans
import PadicFunctionalAnalysis.ColmezTrans
import PadicFunctionalAnalysis.Summable
/-!
# BoundedPowerSeries
## Main Definitions
## References
-/


set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0
open Finset Function Filter PowerSeries LaurentSeries ValuativeRel Valued.integer
noncomputable section
namespace PowerSeries

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
  [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K]

lemma has_comp (c : ℤ_[p]) {f : 𝒪[K]⟦X⟧}: f.HasComp (binomialSeries 𝒪[K] c - 1) :=
 HasComp_of_constantCoeff_eq_zero (by simp)


def SummableFamily.comp (a : ℤ_[p]) (f : SummableFamily 𝒪[K] ℕ) : SummableFamily 𝒪[K] ℕ where
    toFun n := (f n) ∘ᶠ (binomialSeries 𝒪[K] a - 1)
    finite_co_support' := sorry

def SummableFamily.self (f : 𝒪[K]⟦X⟧) : SummableFamily 𝒪[K] ℕ where
    toFun n := f.coeff n • X ^ n
    finite_co_support' g := by
      sorry

lemma Self.equiv (f : 𝒪[K]⟦X⟧) : (SummableFamily.self _ f).hsum  =  f :=by sorry

lemma Comp.equiv (a : ℤ_[p]) (f : 𝒪[K]⟦X⟧) : (SummableFamily.comp _  _ a (SummableFamily.self _ f)).hsum
 =  f ∘ᶠ (binomialSeries 𝒪[K] a - 1) := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp only[comp,has_comp,  SummableFamily.hsum, SummableFamily.self, SummableFamily.comp]
  simp only [↓reduceIte, SummableFamily.coe_mk, coeff_mk]
  sorry

lemma comp_equiv_if_equiv (a : ℤ_[p]) (l k: SummableFamily 𝒪[K] ℕ) (sl : l.hsum = k.hsum):
(SummableFamily.comp _  _ a l).hsum =  (SummableFamily.comp _  _ a k).hsum :=by sorry

lemma Compplus.equiv (a b: ℤ_[p]) (f : 𝒪[K]⟦X⟧) : (SummableFamily.comp _  _ a (SummableFamily.comp _  _ b (SummableFamily.self _ f))).hsum
 =  (f ∘ᶠ (binomialSeries 𝒪[K] b - 1)) ∘ᶠ (binomialSeries 𝒪[K] a - 1):= by
  simp only [← Comp.equiv _ _ a _ ]
  refine comp_equiv_if_equiv _ _ _ _ _ ?_
  simp[Comp.equiv, Self.equiv]

lemma binomialmul (a b :ℤ_[p]) : (binomialSeries 𝒪[K] b - 1) ∘ᶠ
 (binomialSeries 𝒪[K] a - 1) =  (binomialSeries 𝒪[K] (a * b) - 1) := by sorry

lemma G_action_equiv (a b :ℤ_[p])  {f : 𝒪[K]⟦X⟧} : (f ∘ᶠ (binomialSeries 𝒪[K] b - 1)) ∘ᶠ
 (binomialSeries 𝒪[K] a - 1) = f ∘ᶠ (binomialSeries 𝒪[K] (a * b) - 1)  :=by
  simp only [← Compplus.equiv , ← Comp.equiv _ _ (a * b) _]
  refine SummableFamily.hsum_equiv _ _  (SummableFamily.ext fun a1 => ?_)
  simp [SummableFamily.self, SummableFamily.comp, SummableFamily.PS_Smul, mul_comp (has_comp p K _) (has_comp p K _),
  pow_comp (has_comp p K _)]
  refine Or.symm (Or.inr ?_)
  rw[binomialmul]


noncomputable def G_action :
ℤ_[p] →* (𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧) where
  toFun c:={
    toFun f:=f ∘ᶠ (binomialSeries 𝒪[K] c - 1)
    map_one' :=by simp
    map_mul' _ _ := mul_comp (has_comp p _ c) (has_comp p _ c)
    map_zero' :=by simp
    map_add' _ _ := add_comp (has_comp p _ c) (has_comp p _ c)
    commutes' q:=by
      simp only [algebraMap_eq, C_comp]
  }
  map_one' :=by
    ext f n
    simp only [AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.one_apply]
    have:(binomialSeries 𝒪[K] (1:ℤ_[p]) - 1) = PowerSeries.X (R := 𝒪[K]):=by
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
  map_mul' _ _ := by ext _ ; simp[G_action_equiv]

noncomputable def Gal_action :
(ℤ_[p])ˣ →* (𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧) where
  toFun c:= G_action p _ c.1
  map_one' :=by simp
  map_mul' _ _ := by simp



noncomputable def varphi : 𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧ := (G_action p _ p)

variable[CharZero K] [CompleteSpace K]


instance : SMulWithZero 𝒪[K] C(ℤ_[p], 𝒪[K]) :=sorry


lemma G_action_commute_with_Amice (a : ℤ_[p]) :   G_action p K a ∘ (PadicInt.Amice_Transform p K) =
 PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p a)  :=by
  refine funext fun f => ?_
  simp[G_action, PadicInt.Amice_Transform, PadicInt.Amice_iso]
  refine ext fun n => ?_
  have h1 (x: ℕ → C(ℤ_[p], 𝒪[K])) (l1 :(support ((fun i ↦ (x i)))).Finite ): ∑ᶠ (i : ℕ), f (x i)=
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
  have : (support ((fun i => (coeff n) ((binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) ^ i)
   • mahler (p:=p) i • (1 : C(ℤ_[p], 𝒪[K]))))).Finite :=by
    have: support ((fun i => (coeff n) ((binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) ^ i)
    • mahler (p:=p) i • (1 : C(ℤ_[p], 𝒪[K]))) ) ⊆ range (n + 1) :=by
      refine support_subset_iff'.mpr fun x hx => ?_
      simp at hx
      have : (coeff n) ((binomialSeries 𝒪[K] a - 1) ^ x) = 0 :=by
        have (f: 𝒪[K]⟦X⟧)(hx : X ^ (n+1) ∣  f): (coeff n) f =0 :=by
          refine coeff_of_lt_order n ?_
          simp[PowerSeries.order_eq_emultiplicity_X]
          rcases (Classical.em (FiniteMultiplicity X f)) with j1| j2
          simp only [emultiplicity, j1, ↓reduceDIte, Nat.cast_lt, Nat.lt_find_iff, not_not]
          intro s is
          refine dvd_trans (pow_dvd_pow X (by simpa using is)) hx
          simp[emultiplicity, j2]
        refine this _ ?_
        have: X ∣ (binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) :=sorry
        refine dvd_trans ((pow_dvd_pow X hx)) (pow_dvd_pow_of_dvd this x)
      rw[this]
      have  (f : C(ℤ_[p], 𝒪[K])) :  (0 : 𝒪[K]) • f = 0  :=by
        ext c
        simp
      exact this _
    refine Set.Finite.subset (finite_toSet (range (n + 1))) this
  simp only [comp, show ∀ f : 𝒪[K]⟦X⟧, f.HasComp (binomialSeries 𝒪[K] a - 1) by refine fun n ↦ (HasComp_of_constantCoeff_eq_zero (by simp)),
  ↓reduceIte, coeff_mk, PadicInt.G_action, AlgHom.coe_mk, RingHom.coe_mk,
  MonoidHom.coe_mk, OneHom.coe_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
  ← smul_eq_mul]
  sorry

lemma psi_exsit (f : 𝒪[K]⟦X⟧): ∃! x: Fin p → 𝒪[K]⟦X⟧ ,
f = ∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p _ (x i) :=by
  have :=PadicInt.Measure_decomposition p ((PadicInt.Amice_Transform p K).symm f)
  have (i :Fin p) : ∃ s : D(ℤ_[p], 𝒪[K]) , (PadicInt.Add_action p i)  ((PadicInt.varphi p (E := 𝒪[K])) s) =
   (PadicInt.Measure_decomposition p (E := 𝒪[K]) ((PadicInt.Amice_Transform p K).symm f)) i :=by
     simpa using ((PadicInt.Measure_decomposition p ((PadicInt.Amice_Transform p K).symm f) i).2)
  simp only [Set.top_eq_univ] at this
  choose s1 s2 using this
  have m1(f : D(ℤ_[p], 𝒪[K])) (i : Fin p): (PadicInt.Amice_Transform p K) ((PadicInt.Add_action p i) f)
   = binomialSeries 𝒪[K] (i.1 : ℤ) • ((PadicInt.Amice_Transform p K) f) := sorry
  refine existsUnique_of_exists_of_unique  ⟨fun i => ((PadicInt.Amice_Transform p K)) (s1 i) , ?_ ⟩ ?_
  simp only [smul_eq_mul]
  have : (PadicInt.Amice_Transform p K) ((PadicInt.Amice_Transform p K).symm f) =f  :=by simp
  rw[← this, PadicInt.Measure_sum p ((PadicInt.Amice_Transform p K).symm f)]
  simp only [Set.top_eq_univ, ← s2, map_sum]
  refine sum_equiv (finCongr rfl) (fun i ↦ ⟨fun j => by simp,fun j => by simp⟩) fun i hi => ?_
  simp only [finCongr_refl, Equiv.refl_apply]
  rw[m1]
  simp
  refine Or.symm (Or.inr ?_)
  simp[PadicInt.varphi, varphi]
  sorry
  intro y1 y2 sy1 sy2
  have sy1 := congrArg ((PadicInt.Amice_Transform p K).symm) sy1
  have sy2 := congrArg ((PadicInt.Amice_Transform p K).symm) sy2
  simp only [map_sum] at sy1
  have m2 (f : 𝒪[K]⟦X⟧) (i : Fin p): (PadicInt.Add_action p i) ((PadicInt.Amice_Transform p K).symm f)
   = (PadicInt.Amice_Transform p K).symm (binomialSeries 𝒪[K] (i.1 : ℤ) • f) := sorry
  simp only[← m2] at sy1
  sorry



noncomputable def psi: 𝒪[K]⟦X⟧  →ₗ[𝒪[K]] 𝒪[K]⟦X⟧  where
   toFun x := (psi_exsit p K x).choose 0
   map_add' x y := by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p K x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p K y)
    obtain ⟨h3,l3⟩ :=Exists.choose_spec (psi_exsit p K (x+y))
    have : x + y = ∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p K (((psi_exsit p K x).choose i) +
     ((psi_exsit p K y).choose i)) :=by simpa[h1, h2, map_add, LeftDistribClass.left_distrib] using Eq.symm sum_add_distrib
    simp[← (l3 _ this)]

   map_smul' a x := by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p K x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p K (a•x))
    have : a • x = ∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p K (a • (psi_exsit p K x).choose i)  :=by
      simp[map_smul, Algebra.mul_smul_comm, h1, smul_sum]
      sorry
    simp[← (l2 _ this)]
    sorry


lemma varphi_is_inverse  : (psi p K) ∘ (varphi p K)  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, comp_apply, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p K (varphi p K f))
  have : (varphi p K f) =∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p K (if i = 0 then f else 0) :=by sorry
  simp[← (l1 _ this)]

lemma varphi_equiv  :   psi p K ∘ (PadicInt.Amice_Transform p K) =
 (PadicInt.Amice_Transform p K) ∘  (PadicInt.psi p)  :=by
  sorry
