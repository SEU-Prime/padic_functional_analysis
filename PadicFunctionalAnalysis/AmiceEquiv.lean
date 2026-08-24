/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import PadicFunctionalAnalysis.PowerSeriesNorm
import PadicFunctionalAnalysis.Comp
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import PadicFunctionalAnalysis.Lemmas2
import PadicFunctionalAnalysis.PsiandVar
import PadicFunctionalAnalysis.AmiceTrans
import PadicFunctionalAnalysis.ColmezTrans
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# BoundedPowerSeries
## Main Definitions
## References
-/



open Finset Function Filter PowerSeries LaurentSeries ValuativeRel
noncomputable section
namespace PowerSeries

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
  [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K]

lemma has_comp (c : ℤ_[p]) {f : 𝒪[K]⟦X⟧}: f.HasComp (binomialSeries 𝒪[K] c - 1) :=
 HasComp_of_constantCoeff_eq_zero (by simp)

noncomputable def G_action1 (c : ℤ_[p]) :
 (𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧) where
    toFun f:= f ∘ᶠ (binomialSeries 𝒪[K] c - 1)
    map_one' :=by simp
    map_mul' _ _ := mul_comp (has_comp p _ c) (has_comp p _ c)
    map_zero' :=by simp
    map_add' _ _ := add_comp (has_comp p _ c) (has_comp p _ c)
    commutes' q:=by
      simp only [algebraMap_eq, C_comp]


variable[CharZero K][CompleteSpace K]

instance : SMulWithZero 𝒪[K] C(ℤ_[p], 𝒪[K]) := inferInstance

set_option maxHeartbeats 0


lemma G_action1_commute_with_Amice (a : ℤ_[p]) :   G_action1 p K a ∘ (PadicInt.Amice_Transform p K) =
 PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p a)  :=by
  refine funext fun f => ?_
  simp[G_action1 , PadicInt.Amice_Transform, PadicInt.Amice_iso]
  refine ext fun n => ?_
  have h1 (x: ℕ → C(ℤ_[p], 𝒪[K]))
      (l1 : (Function.support (fun i ↦ x i)).Finite) : ∑ᶠ (i : ℕ), f (x i)=
  f (∑ᶠ (i : ℕ), x i) :=by
    simp only [finsum]
    have l1: Function.HasFiniteSupport ((fun i ↦ x i) ∘ PLift.down) := by
      have d: Function.support ((fun i ↦ x i) ∘ PLift.down) ≃
          Function.support (fun i ↦ x i) :=by
        refine Set.BijOn.equiv PLift.down (Set.BijOn.mk (fun ⦃x_1⦄ a ↦ a)
        (Set.injOn_of_eq_iff_eq (Function.support ((fun i ↦ x i) ∘ PLift.down))
          fun x y => PLift.down_inj)
        fun s hs => by simpa using hs)
      exact (Equiv.set_finite_iff (id d.symm)).mp l1
    have l3: Function.HasFiniteSupport ((fun i ↦ f (x i)) ∘ PLift.down) := by
      exact Set.Finite.subset l1 (Function.support_subset_iff'.mpr fun s hs =>
        (by simp [show x s.down = 0 by simpa using hs]))
    simp [l1, ↓reduceDIte, l3]
    have hsub : l3.toFinset ⊆ l1.toFinset := by
      intro i hi
      apply l1.mem_toFinset.mpr
      have hi' := l3.mem_toFinset.mp hi
      simp only [Function.mem_support, Function.comp_apply] at hi'
      simp only [Function.mem_support, Function.comp_apply]
      intro hx
      exact hi' (by simp [hx])
    have:  ∑ i ∈ l1.toFinset, f (x i.down) = ∑ i ∈ l3.toFinset, f (x i.down) +
     ∑ i ∈ l1.toFinset \l3.toFinset, f (x i.down) :=by
      rw [← Finset.sum_sdiff hsub]
      exact add_comm _ _
    simp only [this, left_eq_add]
    refine sum_eq_zero fun t ht => ?_
    have ht' : t ∉ l3.toFinset := (Finset.mem_sdiff.mp ht).2
    have ht_support : t ∉ Function.support ((fun i ↦ f (x i)) ∘ PLift.down) := by
      intro ht_support
      exact ht' (l3.mem_toFinset.mpr ht_support)
    simpa [Function.mem_support] using ht_support
  have : (Function.support ((fun i => (coeff n) ((binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) ^ i)
   • mahler (p:=p) i • (1 : C(ℤ_[p], 𝒪[K]))))).Finite :=by
    have: Function.support ((fun i => (coeff n) ((binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) ^ i)
    • mahler (p:=p) i • (1 : C(ℤ_[p], 𝒪[K]))) ) ⊆
        (↑(Finset.range (n + 1)) : Set ℕ) :=by
      refine Function.support_subset_iff'.mpr fun x hx => ?_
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
        have: X ∣ (binomialSeries 𝒪[K] a - (1 : 𝒪[K]⟦X⟧)) := by
          rw [PowerSeries.X_dvd_iff]
          simp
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

lemma G1 (a : ℤ_[p]): G_action1 p K a = PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p a) ∘
(PadicInt.Amice_Transform p K).symm := by
  funext f
  have h := congrFun (G_action1_commute_with_Amice p K a)
    ((PadicInt.Amice_Transform p K).symm f)
  change (G_action1 p K a) f =
    (PadicInt.Amice_Transform p K)
      ((PadicInt.G_action p a) ((PadicInt.Amice_Transform p K).symm f))
  calc
    (G_action1 p K a) f =
        (G_action1 p K a)
          ((PadicInt.Amice_Transform p K)
            ((PadicInt.Amice_Transform p K).symm f)) :=
      congrArg (G_action1 p K a)
        ((PadicInt.Amice_Transform p K).apply_symm_apply f).symm
    _ = _ := h

lemma Comm_work (a b : ℤ_[p]): G_action1 p K a ∘ G_action1 p K b = G_action1 p K (a * b)
:= by
  calc
    _ = (PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p a) ∘  (PadicInt.Amice_Transform p K).symm) ∘
     (PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p b) ∘  (PadicInt.Amice_Transform p K).symm) := by simp[G1]
    _ = PadicInt.Amice_Transform p K ∘ ((PadicInt.G_action p a) ∘ (PadicInt.G_action p b)) ∘
      (PadicInt.Amice_Transform p K).symm := by ext f; simp
    _ = PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p (a * b)) ∘
      (PadicInt.Amice_Transform p K).symm := by simp ; ext f ;simp
    _ = _ := by rw[← G1]


noncomputable def G_action :
ℤ_[p] →* (𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧) where
  toFun c := G_action1 p K c
  map_one' :=by
    have hbinom : (binomialSeries 𝒪[K] (1 : ℤ_[p]) - 1) =
        PowerSeries.X (R := 𝒪[K]) :=by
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
    apply DFunLike.ext _ _
    intro f
    rw [AlgHom.one_apply]
    change f ∘ᶠ (binomialSeries 𝒪[K] (1 : ℤ_[p]) - 1) = f
    rw [hbinom, comp_X]
  map_mul' a b :=by
    ext f n
    rw[← Comm_work p K a b]; simp

lemma binomialmul (a b : ℤ_[p]) : (binomialSeries 𝒪[K] b - 1) ∘ᶠ
 (binomialSeries 𝒪[K] a - 1) =  (binomialSeries 𝒪[K] (a * b) - 1) := by
  have h := congrFun (Comm_work p K a b) (PowerSeries.X (R := 𝒪[K]))
  change ((PowerSeries.X (R := 𝒪[K]) ∘ᶠ (binomialSeries 𝒪[K] b - 1)) ∘ᶠ
      (binomialSeries 𝒪[K] a - 1)) =
    PowerSeries.X (R := 𝒪[K]) ∘ᶠ (binomialSeries 𝒪[K] (a * b) - 1) at h
  simpa only [X_comp] using h

lemma G_action_equiv (a b : ℤ_[p])  {f : 𝒪[K]⟦X⟧} : (f ∘ᶠ (binomialSeries 𝒪[K] b - 1)) ∘ᶠ
 (binomialSeries 𝒪[K] a - 1) = f ∘ᶠ (binomialSeries 𝒪[K] (a * b) - 1) := by
  rw[PowerSeries.comp_assoc (has_comp p K b), binomialmul]
  simp

noncomputable def Gal_action :
(ℤ_[p])ˣ →* (𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧) where
  toFun c:= G_action p _ c.1
  map_one' :=by simp
  map_mul' _ _ := by simp

noncomputable def varphi : 𝒪[K]⟦X⟧ →ₐ[𝒪[K]] 𝒪[K]⟦X⟧ := (G_action p _ p)

def Frob (f : 𝒪[K]⟦X⟧) : 𝒪[K]⟦X⟧ := f ∘ᶠ ((PowerSeries.X (R := 𝒪[K])) ^ p)

private lemma comp_X_pow_eq_subst (f : 𝒪[K]⟦X⟧) :
    f ∘ᶠ ((PowerSeries.X (R := 𝒪[K])) ^ p) =
      PowerSeries.subst ((PowerSeries.X (R := 𝒪[K])) ^ p) f := by
  have hcomp : f.HasComp ((PowerSeries.X (R := 𝒪[K])) ^ p) :=
    PowerSeries.HasComp_of_constantCoeff_eq_zero (by
      simpa using (NeZero.ne p))
  ext n
  rw [PowerSeries.coeff_comp hcomp,
    PowerSeries.coeff_subst' (.X_pow (NeZero.ne p))]
  exact congrArg (fun z : 𝒪[K] => (z : K))
    (finsum_congr fun d => by simp [smul_eq_mul])

lemma Frob_norm_equiv (f : 𝒪[K]⟦X⟧) : ‖Frob p _ f‖ = ‖f‖ := by
  unfold Frob
  rw [comp_X_pow_eq_subst p K f]
  simp only [PowerSeriesNorm.PowerSeries_norm_eq]
  apply le_antisymm
  · refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
    simp only [PowerSeriesNorm.PowerSeries_norm_mk,
      PowerSeries.coeff_subst_X_pow (NeZero.ne p)]
    split_ifs with h
    · exact BoundedContinuousFunction.norm_coe_le_norm
        (PowerSeriesNorm.norm_mk K f) (n / p)
    · simp
  · refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
    have hcoeff :
        coeff (n * p) (PowerSeries.subst
          ((PowerSeries.X (R := 𝒪[K])) ^ p) f) = coeff n f := by
      rw [PowerSeries.coeff_subst_X_pow (NeZero.ne p)]
      simp only [dvd_mul_left, ite_true]
      rw [Nat.mul_div_left n hp.out.pos]
      simp
    change ‖coeff n f‖ ≤
      ‖PowerSeriesNorm.norm_mk K
        (PowerSeries.subst ((PowerSeries.X (R := 𝒪[K])) ^ p) f)‖
    rw [← hcoeff]
    exact BoundedContinuousFunction.norm_coe_le_norm
      (PowerSeriesNorm.norm_mk K
        (PowerSeries.subst ((PowerSeries.X (R := 𝒪[K])) ^ p) f)) (n * p)

instance : IsUltrametricDist 𝒪[K]⟦X⟧ where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm, PowerSeriesNorm.PowerSeries_norm_eq,
      PowerSeriesNorm.PowerSeries_map_sub]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    change ‖x.coeff n - z.coeff n‖ ≤
      max ‖PowerSeriesNorm.norm_mk K x - PowerSeriesNorm.norm_mk K y‖
        ‖PowerSeriesNorm.norm_mk K y - PowerSeriesNorm.norm_mk K z‖
    rw [show x.coeff n - z.coeff n =
      (x.coeff n - y.coeff n) + (y.coeff n - z.coeff n) by abel]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    exact max_le_max
      (BoundedContinuousFunction.norm_coe_le_norm
        (PowerSeriesNorm.norm_mk K x - PowerSeriesNorm.norm_mk K y) n)
      (BoundedContinuousFunction.norm_coe_le_norm
        (PowerSeriesNorm.norm_mk K y - PowerSeriesNorm.norm_mk K z) n)

theorem norm_eq_of_norm_sub_lt_right {z1 z2 : 𝒪[K]⟦X⟧} (h : ‖z1 - z2‖ < ‖z2‖) : ‖z1‖ = ‖z2‖ := by
  have l1 := by exact IsUltrametricDist.norm_add_le_max (z1 - z2) z2
  simp only[max_eq_right_of_lt h, sub_add_cancel] at l1
  have l2 := IsUltrametricDist.norm_add_le_max z1 (z2 - z1)
  simp only [add_sub_cancel, le_sup_iff] at l2
  rcases l2 with j1|j2
  refine le_antisymm l1 j1
  simp only[← norm_neg (z2 - z1), neg_sub] at j2
  exact False.elim ((iff_false_intro (Std.not_lt.mpr j2)).mp h)


lemma comp_summable {f g : 𝒪[K]⟦X⟧} (fg : f.HasComp g) (d) : Summable fun
 (n : ℕ) => (coeff n f) * coeff d (g ^ n) := by
  obtain ⟨N, hN⟩ := fg d
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset (Set.finite_Iio N) ?_
  intro n hn
  simp only [Function.mem_support] at hn
  by_contra hlt
  exact hn (hN n (Nat.le_of_not_gt hlt))

lemma comp_coeff {f g : 𝒪[K]⟦X⟧} (fg : f.HasComp g) (d) : (f ∘ᶠ g).coeff d =
∑' (n : ℕ) , (coeff n f) * coeff d (g ^ n) := by
  rw [PowerSeries.coeff_comp fg]
  obtain ⟨N, hN⟩ := fg d
  have hfs : Function.HasFiniteSupport
      (fun n : ℕ => (coeff n f) * coeff d (g ^ n)) := by
    refine Set.Finite.subset (Set.finite_Iio N) ?_
    intro n hn
    simp only [Function.mem_support] at hn
    by_contra hlt
    exact hn (hN n (Nat.le_of_not_gt hlt))
  exact (tsum_eq_finsum hfs).symm

set_option maxHeartbeats 0
lemma Frob_varphi_equiv (f : 𝒪[K]⟦X⟧) : ‖varphi p _ f‖ = ‖f‖ := by
  rcases (lt_or_eq_of_le' (norm_nonneg f)) with j1 | j2
  rw[← Frob_norm_equiv p K f]
  refine PowerSeries.norm_eq_of_norm_sub_lt_right K ?_
  rw[Frob_norm_equiv p K f]
  have : (p : ℝ) ^ (- 1 : ℤ) * ‖f‖ < ‖f‖ := by
    nth_rw 2 [← one_mul ‖f‖]
    refine (mul_lt_mul_iff_of_pos_right j1).mpr ?_
    refine (zpow_lt_one_iff_right₀ ?_).mpr neg_one_lt_zero
    simp
    refine Nat.Prime.one_lt hp.1
  refine lt_of_le_of_lt ?_ this
  nth_rw 1 [PowerSeriesNorm.PowerSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [PowerSeriesNorm.PowerSeries_norm_mk]
  simp only[varphi,G_action, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, Frob]
  simp only[comp_coeff , PowerSeries.has_comp, HasComp_of_constantCoeff_eq_zero
  (g := (PowerSeries.X (R := 𝒪[K])) ^ p) (by simpa using NeZero.ne p) ,
  map_sub, ← Summable.tsum_sub (comp_summable K (PowerSeries.has_comp p _ _) x) (comp_summable K (HasComp_of_constantCoeff_eq_zero
  (g := (PowerSeries.X (R := 𝒪[K])) ^ p) (by simpa using NeZero.ne p)) x)]
  /-refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw[← mul_sub_left_distrib, norm_mul, mul_comm, ← map_sub]-/
  sorry
  sorry




set_option backward.isDefEq.respectTransparency false


lemma G_action_commute_with_Amice (a : ℤ_[p]) :   G_action p K a ∘ (PadicInt.Amice_Transform p K) =
 PadicInt.Amice_Transform p K ∘ (PadicInt.G_action p a)  := by
  simpa only [G_action, MonoidHom.coe_mk, OneHom.coe_mk] using
    (G_action1_commute_with_Amice p K a)

lemma psi_exsit (f : 𝒪[K]⟦X⟧): ∃! x: Fin p → 𝒪[K]⟦X⟧ ,
f = ∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p _ (x i) :=by
  have :=PadicInt.Measure_decomposition p ((PadicInt.Amice_Transform p K).symm f)
  have (i :Fin p) : ∃ s : D(ℤ_[p], 𝒪[K]) , (PadicInt.Add_action p i)  ((PadicInt.varphi p (E := 𝒪[K])) s) =
   (PadicInt.Measure_decomposition p (E := 𝒪[K]) ((PadicInt.Amice_Transform p K).symm f)) i :=by
     simpa using ((PadicInt.Measure_decomposition p ((PadicInt.Amice_Transform p K).symm f) i).2)
  simp only [Set.top_eq_univ] at this
  choose s1 s2 using this
  have m1(f : D(ℤ_[p], 𝒪[K])) (i : Fin p): (PadicInt.Amice_Transform p K) ((PadicInt.Add_action p i) f)
   = binomialSeries 𝒪[K] (i.1 : ℤ) • ((PadicInt.Amice_Transform p K) f) := by
    sorry
  refine existsUnique_of_exists_of_unique  ⟨fun i => ((PadicInt.Amice_Transform p K)) (s1 i) , ?_ ⟩ ?_
  simp only [smul_eq_mul]
  have : (PadicInt.Amice_Transform p K) ((PadicInt.Amice_Transform p K).symm f) =f  :=by simp
  rw[← this, PadicInt.Measure_sum p ((PadicInt.Amice_Transform p K).symm f)]
  simp only [Set.top_eq_univ, ← s2, map_sum]
  refine sum_equiv (finCongr rfl) (fun i ↦ ⟨fun j => by simp,fun j => by simp⟩) fun i hi => ?_
  simp only [finCongr_refl, Equiv.refl_apply]
  rw[m1]
  congr 1
  have h := congrFun (G_action1_commute_with_Amice p K (p : ℤ_[p])) (s1 i)
  simpa [PadicInt.varphi, varphi, G_action] using h.symm
  intro y1 y2 sy1 sy2
  have sy1 := congrArg ((PadicInt.Amice_Transform p K).symm) sy1
  have sy2 := congrArg ((PadicInt.Amice_Transform p K).symm) sy2
  simp only [map_sum] at sy1
  have m2 (f : 𝒪[K]⟦X⟧) (i : Fin p): (PadicInt.Add_action p i) ((PadicInt.Amice_Transform p K).symm f)
   = (PadicInt.Amice_Transform p K).symm (binomialSeries 𝒪[K] (i.1 : ℤ) • f) := by
    calc
      _ = (PadicInt.Amice_Transform p K).symm
          ((PadicInt.Amice_Transform p K)
            ((PadicInt.Add_action p i) ((PadicInt.Amice_Transform p K).symm f))) := by simp
      _ = (PadicInt.Amice_Transform p K).symm
          (binomialSeries 𝒪[K] (i.1 : ℤ) •
            (PadicInt.Amice_Transform p K) ((PadicInt.Amice_Transform p K).symm f)) := by
        rw [m1]
      _ = _ := by simp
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
    simp[← (l2 _ this)]


lemma varphi_is_inverse  : (psi p K) ∘ (varphi p K)  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, Function.comp_apply, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p K (varphi p K f))
  have : (varphi p K f) =∑ i :Fin p , binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p K (if i = 0 then f else 0) :=by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp[← (l1 _ this)]

lemma varphi_equiv  :   psi p K ∘ (PadicInt.Amice_Transform p K) =
 (PadicInt.Amice_Transform p K) ∘  (PadicInt.psi p)  :=by
  sorry
