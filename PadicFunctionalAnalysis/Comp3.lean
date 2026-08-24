import PadicFunctionalAnalysis.Comp2
import Mathlib.Data.Nat.Choose.Dvd


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
variable [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open Finset Filter Polynomial ValuativeRel
open scoped PowerSeries LaurentSeries

namespace AdicSeries


variable[NoZeroDivisors (AdicSeries 𝒪[K])][IsDiscreteValuationRing 𝒪[K]]
set_option maxHeartbeats 0

noncomputable def varphi : (AdicSeries 𝒪[K])  →ₐ[𝒪[K]]
 (AdicSeries 𝒪[K]) := (LMap p (r := p) (Ne.symm (NeZero.ne' _)))

#check Commute.mul_geom_sum₂


lemma varphi_X : (((IsUnit_padic p (K := K) (Ne.symm (NeZero.ne' (p : ℤ_[p])))).unit)⁻¹).1 =
((single (-((p : ℤ))) (1 : 𝒪[K])) * (∑' i : ℕ ,  ((-1) * ((PowerSeries.binomialSeries 𝒪[K] (p : ℤ_[p]) - 1  - (PowerSeries.X (R := 𝒪[K])) ^ p : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K])
 * (single (-((p : ℤ) )) (1 : 𝒪[K]))) ^ i)) :=by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  simp only [IsUnit.unit_spec]
  simpa using (AdicSeries.IsUnit_pow_mul p (t := 1) (K := K) (by simp))

lemma varphi_error_norm :
    ‖((PowerSeries.binomialSeries 𝒪[K] (p : ℤ_[p]) - 1 -
      (PowerSeries.X (R := 𝒪[K])) ^ p : 𝒪[K]⟦X⟧) :
      AdicSeries 𝒪[K])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  rw [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk, map_sub, map_one, AdicSeries_map_sub,
    BoundedContinuousFunction.coe_sub, Pi.sub_apply, coeff_one,
    coeff_single,
    PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PowerSeries.binomialSeries_coeff, Ring.choose_natCast,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  rcases Decidable.em (x < 0) with j1 | j2
  · simp only [j1, Int.ne_of_lt j1, ↓reduceIte,
      (show ¬ x = (p : ℤ) by
        intro h
        exact (Int.not_ofNat_neg p) (by simpa [h] using j1)),
      sub_self, norm_zero, Int.reduceNeg, zpow_neg, zpow_one, inv_nonneg,
      Nat.cast_nonneg]
  rcases Decidable.em (x = 0) with j3 | j4
  · simp only [j2, ↓reduceIte]
    have hp0 : (0 : ℕ) ≠ p := (NeZero.ne p).symm
    simp [j3, hp0]
  rcases Decidable.em (x = p) with j5 | j6
  · simp only [j2, j4, ↓reduceIte]
    simp [j5]
  simp only [j2, j4, j6, ↓reduceIte, sub_zero]
  rcases Int.lt_trichotomy x ↑p with j1 | j2 | j3
  · have hdvd : p ∣ p.choose x.natAbs := by
      refine Nat.Prime.dvd_choose_self hp.1 (Int.natAbs_ne_zero.mpr j4)
        (Int.ofNat_lt.mp ?_)
      simp at j2
      rw [← Int.eq_natAbs_of_nonneg j2]
      exact j1
    obtain ⟨j, hj⟩ := hdvd
    have hxnat : x.natAbs ≠ p := by
      intro h
      apply (ne_of_lt j1)
      calc
        x = (x.natAbs : ℤ) := Int.eq_natAbs_of_nonneg (le_of_not_gt j2)
        _ = (p : ℤ) := by exact_mod_cast h
    simp only [hj, Nat.cast_mul, PowerSeries.coeff_X_pow, hxnat, ↓reduceIte,
      sub_zero, norm_mul, ← Nat_equiv ℤ_[p] 𝒪[K] _]
    rw [← mul_one ((p : ℝ) ^ (-1 : ℤ))]
    simp only [PadicInt.norm_p, Int.reduceNeg, zpow_neg, zpow_one, ge_iff_le]
    refine mul_le_mul_of_nonneg le_rfl (PadicInt.norm_le_one (j : ℤ_[p]))
      (inv_nonneg.mpr (Nat.cast_nonneg p))
      (zero_le_one' ℝ)
  · exact Std.le_of_not_ge fun a => j6 j2
  · have hchoose : p.choose x.natAbs = 0 := by
      refine Nat.choose_eq_zero_iff.mpr (Int.ofNat_lt.mp ?_)
      simp at j2
      rw [← Int.eq_natAbs_of_nonneg j2]
      exact j3
    have hxnat : x.natAbs ≠ p := by
      intro h
      apply (ne_of_gt j3)
      calc
        x = (x.natAbs : ℤ) :=
          (Int.eq_natAbs_of_nonneg (le_of_not_gt j2))
        _ = (p : ℤ) := by exact_mod_cast h
    simp [hchoose, hxnat]


lemma varphi_coeff_lemma (i : ℤ) : ‖(((IsUnit_padic p (K := K) (Ne.symm (NeZero.ne' (p : ℤ_[p])))).unit) ^ i).1 - single (p * i) 1‖
≤ (p : ℝ) ^ (- 1 : ℤ) := by
  have l1 : IsUnit (single p (1 : 𝒪[K])) := by
    refine IsUnit.of_mul_eq_one (single (- p) (1 : 𝒪[K])) (by simp)
  have l2 : l1.unit⁻¹.1 = (single (- p) (1 : 𝒪[K])):= by
    refine Units.inv_eq_of_mul_eq_one_left (by simp)
  have l3 :(single (p * i) (1 : 𝒪[K])) = (l1.unit ^ i).1 := by
    rcases (le_or_gt 0 i) with j1 | j2
    rw[Int.eq_natAbs_of_nonneg j1, zpow_natCast]
    simp
    rw[Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt j2), zpow_neg , zpow_natCast, ← inv_pow,
  Units.val_pow_eq_pow_val, l2]
    simp
  rcases (le_or_gt 0 i) with j1 | j2
  rw[l3, Int.eq_natAbs_of_nonneg j1]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw[← geom_sum₂_mul]
  refine le_trans (norm_mul_le _ _ _) ?_
  rw[←(one_mul ((p : ℝ) ^ (- 1 : ℤ)))]
  refine mul_le_mul_of_nonneg (AdicSeries_norm_le_one _ _) ?_ (norm_nonneg _) (by simp)
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [map_sub, map_one, AdicSeries_map_sub,
    BoundedContinuousFunction.coe_sub, Pi.sub_apply, AdicSeries_norm_mk, coeff_one, coeff_single,
    PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PowerSeries.binomialSeries_coeff, Ring.choose_natCast,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul, mul_one]
  rcases (Decidable.em (x < 0)) with j1 | j2
  simp only [j1, Int.ne_of_lt j1, ↓reduceIte,
    (show ¬ x = (p : ℤ) by
      intro h
      exact (Int.not_ofNat_neg p) (by simpa [h] using j1)),
    sub_self, norm_zero, Int.reduceNeg, zpow_neg, zpow_one, inv_nonneg, Nat.cast_nonneg]
  rcases (Decidable.em (x = 0)) with j3 | j4
  simp only [j2, ↓reduceIte]
  simp[j3, show ¬ 0 = (p : ℤ) by exact NeZero.ne' _]
  rcases (Decidable.em (x = p)) with j5 | j6
  simp only [j2, j4 , ↓reduceIte]
  simp[j5]
  simp only [j2, j4 , j6, ↓reduceIte, sub_zero]
  rcases Int.lt_trichotomy x ↑p with j1 | j2 | j3
  have : p ∣ p.choose x.natAbs := by
    refine Nat.Prime.dvd_choose_self hp.1 (Int.natAbs_ne_zero.mpr j4) (Int.ofNat_lt.mp ?_)
    simp at j2
    rw[← Int.eq_natAbs_of_nonneg j2]
    exact j1
  obtain ⟨j , hj⟩ := this
  simp only [hj, Nat.cast_mul, norm_mul, ← Nat_equiv ℤ_[p] 𝒪[K] _]
  rw[← mul_one ((p : ℝ) ^ (- 1 : ℤ))]
  simp only [PadicInt.norm_p, Int.reduceNeg, zpow_neg, zpow_one,  ge_iff_le]
  refine mul_le_mul_of_nonneg le_rfl (PadicInt.norm_le_one (j : ℤ_[p])) ?_ ?_
  simp
  exact zero_le_one' ℝ
  exact Std.le_of_not_ge fun a ↦ j6 j2
  have : p.choose x.natAbs = 0 := by
    refine Nat.choose_eq_zero_iff.mpr (Int.ofNat_lt.mp ?_)
    simp at j2
    rw[← Int.eq_natAbs_of_nonneg j2]
    exact j3
  simp[this]
  rw[l3, Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt j2), zpow_neg , zpow_natCast, ← inv_pow,
  Units.val_pow_eq_pow_val, zpow_neg , zpow_natCast, ← inv_pow,
  Units.val_pow_eq_pow_val]
  rw[← geom_sum₂_mul]
  refine le_trans (norm_mul_le _ _ _) ?_
  rw[←(one_mul ((p : ℝ) ^ (- 1 : ℤ)))]
  refine mul_le_mul_of_nonneg (AdicSeries_norm_le_one _ _) ?_ (norm_nonneg _) (by simp)
  let u :=  ((-1) * ((PowerSeries.binomialSeries 𝒪[K] (p : ℤ_[p]) - 1  - (PowerSeries.X (R := 𝒪[K])) ^ p : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K])
 * (single (-(p : ℤ)) (1 : 𝒪[K])))
  have j1: ‖u‖ ≤  (p : ℝ) ^ (- 1 : ℤ) := by
    dsimp [u]
    refine le_trans (AdicSeries.norm_mul_le _ _ _) ?_
    rw [← mul_one ((p : ℝ) ^ (-1 : ℤ))]
    refine mul_le_mul_of_nonneg ?_ (AdicSeries_norm_le_one _ _)
      (norm_nonneg _) (by simp)
    refine le_trans (AdicSeries.norm_mul_le _ _ _) ?_
    rw [← one_mul ((p : ℝ) ^ (-1 : ℤ))]
    exact mul_le_mul_of_nonneg (AdicSeries_norm_le_one _ _)
      (varphi_error_norm p (K := K)) (norm_nonneg _) (by simp)
  have j2: Summable (u ^ ·) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (G := AdicSeries 𝒪[K]) ?_
    rw [Nat.cofinite_eq_atTop]
    refine NormedAddCommGroup.tendsto_atTop.mpr fun ε hε => ?_
    have hu : ‖u‖ < 1 := lt_of_le_of_lt j1 (by
      simpa using inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by
        exact_mod_cast hp.1.one_lt))
    have hpow (m : ℕ) : ‖u ^ m‖ ≤ ‖u‖ ^ m := by
      induction m with
      | zero =>
          simp only [pow_zero]
          exact AdicSeries_norm_le_one K 1
      | succ m hm =>
          rw [pow_succ, pow_succ]
          exact le_trans (AdicSeries.norm_mul_le _ _ _)
            (mul_le_mul_of_nonneg_right hm (norm_nonneg u))
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hu
    refine ⟨k, fun n hn => ?_⟩
    simp only [sub_zero]
    refine lt_of_le_of_lt (hpow n) ?_
    rw [show n = (n - k) + k by omega, pow_add]
    calc
      ‖u‖ ^ (n - k) * ‖u‖ ^ k ≤ 1 * ‖u‖ ^ k := by
        gcongr
        exact pow_le_one₀ (norm_nonneg u) (le_of_lt hu)
      _ < ε := by simpa using hk
  rw[l2, varphi_X, Summable.tsum_eq_zero_add j2,LeftDistribClass.left_distrib]
  simp only [pow_zero, mul_one, add_sub_cancel_left, ge_iff_le]
  refine le_trans (norm_mul_le _ _ _) ?_
  rw[←(one_mul ((p : ℝ) ^ (- 1 : ℤ)))]
  refine mul_le_mul_of_nonneg (AdicSeries_norm_le_one _ _) ?_ (norm_nonneg _) (by simp)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw[pow_succ']
  refine le_trans (norm_mul_le _ _ _) ?_
  rw[←(mul_one ((p : ℝ) ^ (- 1 : ℤ)))]
  refine mul_le_mul_of_nonneg j1 (AdicSeries_norm_le_one _ _) (norm_nonneg _) (by simp)

noncomputable def Frob (x : AdicSeries 𝒪[K]) : AdicSeries 𝒪[K] where
  coeff n := if (p : ℤ) ∣ n then (x.coeff (n / (p: ℤ))) else 0
  Zero_AtBot' := by
    rw [NormedAddCommGroup.tendsto_atBot]
    intro ε hε
    obtain ⟨N, hN⟩ := NormedAddCommGroup.tendsto_atBot.mp x.2 ε hε
    refine ⟨(p : ℤ) * N, fun n hn => ?_⟩
    simp only [sub_zero]
    by_cases hd : (p : ℤ) ∣ n
    · rcases hd with ⟨k, rfl⟩
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp.1.pos
      have hk : k ≤ N := le_of_mul_le_mul_left hn hpz
      have hpne : (p : ℤ) ≠ 0 := ne_of_gt hpz
      simp only [dvd_mul_right, ↓reduceIte]
      rw [Int.mul_ediv_cancel_left k hpne]
      simpa only [sub_zero] using hN k hk
    · simpa [hd] using hε


lemma Has_comp_Frob {f : AdicSeries 𝒪[K]}: HasComp f  ((PowerSeries.X (R := 𝒪[K])) ^ p) := by
  refine has_comp_nil ?_ ?_
  simpa using NeZero.ne p
  change IsUnit ((PowerSeriesEmbadding K) ((PowerSeries.X (R := 𝒪[K])) ^ p))
  rw [map_pow, PowerSeriesEmbadding_X]
  exact (IsUnit.of_mul_eq_one (single (-1) 1) (by simp)).pow p

lemma Frob_pow (i : ℤ) {f : AdicSeries 𝒪[K]} :
    ((((Has_comp_Frob p (f := f)).1).unit) ^ i).1 = single (p * i) 1 := by
  let u := ((Has_comp_Frob p (f := f)).1).unit
  have hu : u.1 = single (p : ℤ) 1 := by
    rw [show u.1 = (PowerSeriesEmbadding K)
      ((PowerSeries.X (R := 𝒪[K])) ^ p) by
        exact (IsUnit.unit_spec ((Has_comp_Frob p (f := f)).1)).symm]
    rw [map_pow, PowerSeriesEmbadding_X]
    simp
  have hu_inv : u⁻¹.1 = single (-(p : ℤ)) 1 := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    simp [hu]
  rcases le_or_gt 0 i with hi | hi
  · rw [Int.eq_natAbs_of_nonneg hi, zpow_natCast, Units.val_pow_eq_pow_val, hu]
    simp
  · rw [Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt hi), zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, hu_inv]
    simp

lemma Frob_equiv (x : AdicSeries 𝒪[K]) :  Frob p x = x ∘ᵃ ((PowerSeries.X (R := 𝒪[K])) ^ p) := by
  ext n
  rw [coeff_comp (Has_comp_Frob p), Frob]
  simp_rw [Frob_pow p (f := x)]
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  by_cases hd : (p : ℤ) ∣ n
  · rcases hd with ⟨k, rfl⟩
    simp only [dvd_mul_right, ↓reduceIte]
    rw [Int.mul_ediv_cancel_left k hpne, tsum_eq_single k]
    · simp
    · intro b hb
      simp only [coeff_single]
      rw [if_neg (by
        intro h
        exact hb (mul_left_cancel₀ hpne h).symm)]
      simp
  · simp only [hd, ↓reduceIte]
    symm
    have hz : (∑' i : ℤ, x.coeff i * ((single ((p : ℤ) * i)) 1).coeff n) = 0 := by
      refine tsum_fun_zero fun i => ?_
      have hne : (p : ℤ) * i ≠ n := by
        intro h
        exact hd ⟨i, h.symm⟩
      simp only [coeff_single]
      rw [if_neg (by
        intro h
        exact hne h.symm)]
      simp
    rw [hz]

lemma Frob_norm_equiv (x : AdicSeries 𝒪[K]) : ‖Frob p x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
    simp only [AdicSeries_norm_mk, Frob]
    by_cases hd : (p : ℤ) ∣ n
    · simp only [hd, ↓reduceIte]
      exact AdicSeries_norm_le K _ x
    · simp [hd]
  · rw [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => ?_
    simp only [AdicSeries_norm_mk]
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hcoeff : (Frob p x).coeff ((p : ℤ) * n) = x.coeff n := by
      simp only [Frob, dvd_mul_right, ↓reduceIte]
      rw [Int.mul_ediv_cancel_left n hpne]
    rw [← hcoeff]
    exact AdicSeries_norm_le K _ (Frob p x)

lemma varphi_norm_le (f : AdicSeries 𝒪[K]) : ‖varphi p f‖ = ‖f‖  := by
  rcases (lt_or_eq_of_le' (norm_nonneg f)) with j1 | j2
  rw[← Frob_norm_equiv p f]
  refine norm_eq_of_norm_sub_lt_right ?_
  rw[Frob_norm_equiv p f]
  have : (p : ℝ) ^ (- 1 : ℤ) * ‖f‖ < ‖f‖ := by
    nth_rw 2 [← one_mul ‖f‖]
    refine (mul_lt_mul_iff_of_pos_right j1).mpr ?_
    refine (zpow_lt_one_iff_right₀ ?_).mpr neg_one_lt_zero
    simp
    refine Nat.Prime.one_lt hp.1
  refine lt_of_le_of_lt ?_ this
  nth_rw 1 [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk, coeff_sub]
  simp only[varphi, LMap, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, Frob_equiv]
  rw[coeff_comp (IsUnit_HasComp p (by simp ; exact NeZero.ne p)), coeff_comp (Has_comp_Frob _), ← Summable.tsum_sub]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw[← mul_sub_left_distrib, norm_mul, mul_comm, ← coeff_sub]
  refine mul_le_mul_of_nonneg (le_trans ?_ (AdicSeries.varphi_coeff_lemma p (K := K) i)) (AdicSeries_norm_le _ _ _) (norm_nonneg _) (norm_nonneg _)
  rw[Frob_pow p i]
  exact AdicSeries_norm_le _ _ _
  exact Frob p f
  refine AdicSeries.coeff_summable (IsUnit_HasComp p (by simp ; exact NeZero.ne p))
  refine AdicSeries.coeff_summable (Has_comp_Frob p)
  simp[(AdicSeries_norm_eq_zero K).mp j2]




lemma varphi_Injective  :Function.Injective  (varphi p (K := K)) := by
  refine (injective_iff_map_eq_zero' (varphi p)).mpr fun a  =>  ⟨fun ha => (AdicSeries_norm_eq_zero K).mp  ?_,
   fun ha => (AdicSeries_norm_eq_zero K).mp  ?_⟩
  rw[← AdicSeries_norm_eq, ← varphi_norm_le p, ha]
  simp only [norm_zero]
  rw[← AdicSeries_norm_eq, varphi_norm_le p, ha]
  simp only [norm_zero]




def norm_le_Ideal {a : ℝ} (sa : a > 0): Ideal (AdicSeries 𝒪[K]) where
  carrier :={ x | ‖x‖ ≤ a }
  add_mem' {b c} hb hc := by
    simp_all only [Set.mem_setOf_eq]
    refine le_trans' (max_le hb hc) (IsUltrametricDist.norm_add_le_max b c)
  zero_mem' := by simp ; exact Std.le_of_lt sa
  smul_mem' c {x} hx:= by
    simp only [Set.mem_setOf_eq] at hx
    simp only [smul_eq_mul , Set.mem_setOf_eq]
    refine le_trans (norm_mul_le _ _ _) ?_
    rw[← one_mul a]
    refine mul_le_mul_of_nonneg (norm_le_one _ _ ) hx
      (norm_nonneg _) (Std.le_of_lt sa)


lemma smod_equal {x : AdicSeries 𝒪[K]} {a : ℝ} (sa : a > 0) (hxy : ‖x‖ ≤ a)
  :  varphi p x ≡ Frob p x [SMOD (norm_le_Ideal (Left.mul_pos (show 0 < (p : ℝ) ^ (-1 : ℤ) by simpa using Nat.pos_of_neZero p) sa))] := by
  refine SModEq.sub_mem.mpr ?_
  simp only [norm_le_Ideal, AdicSeries_norm_eq, Int.reduceNeg, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun t => ?_
  simp only [AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    AdicSeries_norm_mk, varphi, LMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, coeff_comp (IsUnit_HasComp p (Ne.symm (NeZero.ne' _))), Frob]
  rcases (Decidable.em (↑p ∣ t)) with j1|j2
  simp only [j1, ↓reduceIte]
  obtain ⟨s, hs⟩ := j1
  simp only[hs, Int.mul_ediv_cancel_left s (Ne.symm (NeZero.ne' _))]
  rw[← (tsum_ite_eq s (fun b' ↦ x.coeff s) (SummationFilter.unconditional ℤ)),
    ← Summable.tsum_sub (coeff_summable (IsUnit_HasComp p (Ne.symm (NeZero.ne' _))))]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Left.mul_nonneg (by simp)
    (Std.le_of_lt sa)) fun i => ?_
  rcases (Decidable.em (i = s)) with t1|t2
  simp only [t1, ↓reduceIte]
  nth_rw 2 [← mul_one (x.coeff s)]
  rw[← mul_sub_left_distrib]
  have := le_trans (AdicSeries_norm_le _ (p * s) _) (varphi_coeff_lemma p (K := K) s)
  simp only [map_sub,  map_one, coeff_sub', Pi.sub_apply, coeff_single_same] at this
  rw[mul_comm, norm_mul]
  refine mul_le_mul_of_nonneg (by simpa using this) (le_trans (AdicSeries_norm_le _ _ _) hxy)
    (norm_nonneg _) (le_of_lt sa)
  simp only [t2, ↓reduceIte, sub_zero]
  rw[mul_comm, norm_mul]
  refine mul_le_mul_of_nonneg (?_) (le_trans (AdicSeries_norm_le _ _ _) hxy)
    (norm_nonneg _) (le_of_lt sa)
  have : ¬ p * s =  p * i  := by
    by_contra hs
    simp at hs
    rcases hs with j1| j2
    exact t2 j1.symm
    exact (NeZero.ne p) j2
  simpa only[coeff_sub, Pi.sub_apply, ne_eq, not_false_eq_true, coeff_single_of_ne (this), sub_zero] using (le_trans (AdicSeries_norm_le _ (p * s) _)
    (varphi_coeff_lemma p (K := K) i))
  refine summable_of_finite_support ?_
  refine Set.Subsingleton.finite fun {s} hs {g} hg  => ?_
  simp at hs hg
  rw[hs.1,hg.1]
  simp only [j2, ↓reduceIte, sub_zero]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Left.mul_nonneg (by simp)
    (Std.le_of_lt sa)) fun i => ?_
  rw[mul_comm, norm_mul]
  refine mul_le_mul_of_nonneg (?_) (le_trans (AdicSeries_norm_le _ _ _) hxy)
    (norm_nonneg _) (le_of_lt sa)
  have := (le_trans (AdicSeries_norm_le _ t _) (varphi_coeff_lemma p (K := K) i))
  have s1 : ¬ t = p * i := by
    by_contra ha
    simp[ha] at j2
  simpa[coeff_sub', Pi.sub_apply, coeff_single ,s1] using this

set_option maxHeartbeats 0

lemma varphi_one_add_X :
    (varphi p) (single 1 (1 : 𝒪[K]) + 1) =
      PowerSeries.binomialSeries 𝒪[K] (p : ℤ) := by
  have hX := PowerSeriesEmbadding_X (K := K)
  rw [← hX, ← map_one (PowerSeriesEmbadding K), ← map_add]
  change ((PowerSeriesEmbadding K) (PowerSeries.X + 1)) ∘ᵃ
      (PowerSeries.binomialSeries 𝒪[K] (p : ℤ_[p]) - 1) =
    (PowerSeriesEmbadding K) (PowerSeries.binomialSeries 𝒪[K] (p : ℤ))
  rw [PowerSeries_Comp (IsUnit_HasComp p
    (Ne.symm (NeZero.ne' (p : ℤ_[p]))))]
  rw [PowerSeries.add_comp PowerSeries.X_HasComp PowerSeries.one_HasComp,
    PowerSeries.X_comp, PowerSeries.one_comp, sub_add_cancel]
  apply congrArg (PowerSeriesEmbadding K)
  ext n
  simp [PowerSeries.binomialSeries_coeff, Ring.choose_natCast]

lemma psi_only {x : Fin p → AdicSeries 𝒪[K]} (hp1 : ∑  i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i : ℤ) •
 varphi p (x i) = 0) :
  ∀ i , x i = 0 := by
  by_contra sl
  obtain ⟨l , sl⟩ := by simpa using sl
  obtain ⟨t , st⟩ := Finite.exists_max fun x_1 ↦ ‖x x_1‖
  have :∃ y : Fin p → AdicSeries 𝒪[K] ,  PowerSeries.binomialSeries 𝒪[K] ((p - 1 - t : ℕ) : ℤ) • (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
   varphi p (x i)) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i) ∧  y ⟨p - 1,  Nat.sub_one_lt_of_lt t.2⟩ = x t  ∧
   ∀ (x_1 : Fin p), ‖y x_1‖ ≤ ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt t.2⟩‖:= by
    refine ⟨fun i => if i.1 ≥ (p - 1 - t : ℕ) then x ⟨i - (p - 1 - t : ℕ), by refine Nat.sub_lt_of_lt i.2⟩ else (single 1 1 + 1) * x (i + t + 1) ,
      ⟨?_ , ⟨?_ , fun l => ?_ ⟩⟩⟩
    rw[smul_sum]
    refine Eq.symm (Finset.sum_bijective (fun i => if i.1 ≥ (p - 1 - t : ℕ) then
    ⟨i - (p - 1 - t : ℕ), by refine Nat.sub_lt_of_lt i.2⟩ else (i + t + 1)) ⟨fun a1 {a2} ha12 => ?_ ,fun m => ?_⟩ ?_ ?_)
    rcases (Decidable.em (a1.1 ≥ (p - 1 - t : ℕ))) with j1 | j2
    rcases (Decidable.em (a2.1 ≥ (p - 1 - t : ℕ))) with j3 | j4
    simp [j1,j3] at ha12
    refine Fin.eq_of_val_eq ?_
    rw[← Nat.sub_add_cancel j1, ha12, Nat.sub_add_cancel j3]
    simp [j1,j4] at ha12
    have ha12 := Fin.val_eq_of_eq ha12
    rw[ge_iff_le, tsub_le_iff_right, not_le] at j4
    rw[Fin.val_add_eq_of_add_lt , Fin.val_add_eq_of_add_lt] at ha12
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] at ha12
    refine False.elim ?_
    have l1 : a1.1 - (p - 1 - t : ℕ) ≤ t := by
      simp[Nat.add_sub_of_le (((Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr t.2))]
      refine (Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr a1.2
    rw[ha12] at l1
    simp at l1
    exact Nat.lt_of_lt_pred j4
    simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), Fin.val_add_eq_of_add_lt (Nat.lt_of_lt_pred j4)]
    exact Nat.add_lt_of_lt_sub j4
    rcases (Decidable.em (a2.1 ≥ (p - 1 - t : ℕ))) with j3 | j4
    simp [j2,j3] at ha12
    have ha12 := Fin.val_eq_of_eq ha12
    rw[ge_iff_le, tsub_le_iff_right, not_le] at j2
    rw[Fin.val_add_eq_of_add_lt , Fin.val_add_eq_of_add_lt] at ha12
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] at ha12
    refine False.elim ?_
    have l1 : a2.1 - (p - 1 - t : ℕ) ≤ t := by
      simp[Nat.add_sub_of_le (((Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr t.2))]
      refine (Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr a2.2
    rw[← ha12] at l1
    simp at l1
    exact Nat.lt_of_lt_pred j2
    simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), Fin.val_add_eq_of_add_lt (Nat.lt_of_lt_pred j2)]
    exact Nat.add_lt_of_lt_sub j2
    simpa [j2,j4] using ha12
    rcases (Decidable.em (m  ≤  t)) with j1 | j2
    refine ⟨⟨m + (p - 1 - t : ℕ), ?_ ⟩ ,?_ ⟩
    refine Nat.add_lt_of_lt_sub ?_
    have : p - (p - 1 - t : ℕ) = t + 1 := by
      have : p = (p - 1 : ℕ) + 1 := by refine (Nat.sub_eq_iff_eq_add (NeZero.one_le)).mp rfl
      nth_rw 1 [this, Nat.sub_add_comm (Nat.sub_le (p - 1) ↑t)]
      refine Nat.add_left_inj.mpr (Nat.sub_sub_self (Nat.le_sub_one_of_lt t.2))
    rw[this]
    exact Order.lt_add_one_iff.mpr j1
    simp[Nat.le_add_left (p - 1 - t : ℕ) m.1]
    refine ⟨⟨m - (t + 1), (Nat.sub_lt_of_lt m.2)⟩,?_ ⟩
    simp at j2
    have : ¬ m - (t + 1) ≥ (p - 1 - t : ℕ) := by
      simpa only [ge_iff_le, tsub_le_iff_right, not_le, add_assoc,
      Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)] using m.2
    simp[this]
    refine Eq.symm (Fin.eq_of_val_eq ?_)
    rw[Fin.val_add_eq_of_add_lt, Fin.val_add_eq_of_add_lt]
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), add_assoc,
      Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
    refine Nat.succ_lt_succ_iff.mp ?_
    simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
    exact Nat.lt_add_right 1 m.2
    simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)]
    rw[Fin.val_add_eq_of_add_lt]
    refine Nat.succ_lt_succ_iff.mp ?_
    simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
    exact Nat.add_lt_add_right m.2 1
    refine Nat.succ_lt_succ_iff.mp ?_
    simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
    exact Nat.lt_add_right 1 m.2
    refine fun i => ⟨fun ih => by simp ,fun ih => by simp⟩
    refine fun i ih => ?_
    rcases (Decidable.em (i.1 ≥ (p - 1 - t : ℕ))) with j1 | j2
    simp only[j1, smul_smul, ↓reduceIte, ← PowerSeries.binomialSeries_add, Int.ofNat_add_ofNat,
     Nat.add_sub_of_le j1]
    simp only[j2, smul_smul, ↓reduceIte, ← PowerSeries.binomialSeries_add]
    simp at j2
    have : ((p - 1 - t : ℕ) : ℤ) + ((i + t + 1  : Fin p): ℕ) = i.1 + p := by
      rw[Fin.val_add_eq_of_add_lt, Fin.val_add_eq_of_add_lt]
      simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)]
      calc
       _ =  ((p - 1 - t : ℕ) : ℤ) + t + 1 + i := by ring
       _ = (((p - 1 - t : ℕ) + t : ℕ): ℤ) + 1 + i := by rw[Int.ofNat_add_ofNat]
       _ = ((p - 1 : ℕ) : ℤ) + 1 + i := by simp[(Nat.sub_add_cancel (Nat.le_sub_one_of_lt t.2))]
       _ =  _ :=by
        rw[add_comm _ (p : ℤ), Int.natCast_pred_of_pos (Nat.pos_of_neZero p), sub_add_cancel]
      exact Nat.lt_of_succ_lt j2
      rw[Fin.val_add_eq_of_add_lt]
      simpa [Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] using j2
      exact Nat.lt_of_succ_lt j2
    rw[this, PowerSeries.binomialSeries_add, ← smul_smul, map_mul]
    rw[varphi_one_add_X p, ← PowerSeries_Smul]
    simp [Nat.sub_le (p - 1) ↑t, Nat.sub_sub_self (Nat.le_sub_one_of_lt t.2)]
    rcases (Decidable.em (l.1 ≥ (p - 1 - t : ℕ))) with j1 | j2
    simpa [j1, Nat.sub_le (p - 1) ↑t, Nat.sub_sub_self (Nat.le_sub_one_of_lt t.2)] using (st _)
    simp only [j2, ge_iff_le, Nat.sub_le (p - 1) ↑t, ↓reduceIte, Nat.sub_sub_self (Nat.le_sub_one_of_lt t.2), Fin.eta]
    refine le_trans (AdicSeries.norm_mul_le _ _ _) ?_
    rw[← one_mul ‖x t‖]
    refine mul_le_mul_of_nonneg (AdicSeries_norm_le_one _ _) (st _) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨y, ⟨hy1, hy2, hy3⟩⟩:=this
  have l0 : ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt t.2⟩‖ > 0 := by
    simpa [hy2] using Std.lt_of_lt_of_le (norm_pos_iff.mpr sl) (st l)
  have hf : ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i) ≡ ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • Frob p (y i)
    [SMOD (norm_le_Ideal (Left.mul_pos (show 0 < (p : ℝ) ^ (-1 : ℤ) by simpa using Nat.pos_of_neZero p) l0))]
  := by
    refine (SModEq.sum fun i si => SModEq.smul (smod_equal p l0 (hy3 i)) _ )
  rw[← hy1, hp1, smul_zero] at hf
  have := SModEq.sub_mem.mp hf
  simp only [Int.reduceNeg, zero_sub, neg_mem_iff, norm_le_Ideal,
  Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at this
  nth_rw 1 [AdicSeries_norm_eq] at this
  have := BoundedContinuousFunction.norm_le_of_nonempty.mp this
  simp only [AdicSeries_norm_mk] at this
  have :  ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ ≤  (p : ℝ) ^ (-1 : ℤ) * ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ := by
    nth_rw 1 [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun s => ?_
    simp only [AdicSeries_norm_mk]
    have m1 : (∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • Frob p (y i)).coeff (p * s + (p - 1)) =
      (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩).coeff s  := by
        simp only [coeff_sum]
        rw[Fintype.sum_eq_single (⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩ : Fin p)]
        simp only[PowerSeries_Smul, coeff_mul]
        rw[tsum_eq_single ⟨⟨(p - 1), p * s⟩, by simp ; ring⟩]
        have : ¬ (p : ℤ) - 1 < 0 := by
          refine Std.not_lt.mpr ?_
          refine Int.sub_nonneg_of_le ?_
          simp
          exact NeZero.one_le
        simp only[PowerSeriesEmbadding, this, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, PowerSeries.binomialSeries_coeff, ↓reduceIte]
        simp[Eq.symm (Nat.cast_pred (Nat.pos_of_neZero p)), Ring.choose_natCast, Frob, Int.mul_ediv_cancel_left s (Ne.symm (NeZero.ne' (p : ℤ)))]
        refine fun ⟨⟨s1,s2⟩, s3⟩  hs => ?_
        simp at s3 hs
        rw [PowerSeriesEmbadding]
        simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk]
        by_cases hneg : s1 < 0
        · simp [hneg]
        simp only [hneg, ↓reduceIte, Frob]
        by_cases hdvd : (p : ℤ) ∣ s2
        · simp only [hdvd, ↓reduceIte]
          obtain ⟨k, hk⟩ := hdvd
          by_cases hle : s1 ≤ (p : ℤ) - 1
          · have hs1 : s1 = (p : ℤ) - 1 := by
              have hp_pos : (0 : ℤ) < p := by exact_mod_cast Nat.Prime.pos hp.1
              have hm_nonneg : 0 ≤ (p : ℤ) - 1 - s1 := by omega
              have hm_lt : (p : ℤ) - 1 - s1 < p := by omega
              have hm_dvd : (p : ℤ) ∣ (p : ℤ) - 1 - s1 := by
                refine ⟨k - s, ?_⟩
                calc
                  (p : ℤ) - 1 - s1 = s2 - p * s := by omega
                  _ = p * k - p * s := by rw [hk]
                  _ = p * (k - s) := by ring
              have hm_zero := Int.eq_zero_of_dvd_of_nonneg_of_lt hm_nonneg hm_lt hm_dvd
              omega
            have hs2 : s2 = (p : ℤ) * s := by omega
            exact False.elim (hs hs1 hs2)
          · have hs1gt : (p : ℤ) - 1 < s1 := by omega
            have hnat : p - 1 < s1.natAbs := by
              have habs : (s1.natAbs : ℤ) = s1 :=
                Int.natAbs_of_nonneg (by omega)
              exact_mod_cast (show ((p - 1 : ℕ) : ℤ) < (s1.natAbs : ℤ) by
                rw [Int.natCast_pred_of_pos (Nat.pos_of_neZero p), habs]
                exact hs1gt)
            rw [PowerSeries.binomialSeries_coeff]
            simp [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hnat]
        · simp [hdvd]
        refine fun ⟨s1,s2⟩ hs => ?_
        simp at hs
        have fb: s1 ≤ p - 2 :=by omega
        simp only[PowerSeries_Smul, coeff_mul]
        refine tsum_fun_zero fun x => ?_
        obtain ⟨⟨x1, x2⟩, x3⟩ := x
        simp at x3
        simp only
        rcases (Int.lt_or_le x1 0) with j1 | j2
        rw[PowerSeriesEmbadding]
        simp[j1]
        rcases (Int.lt_or_le x1 (s1 + 1)) with j1 | j3
        rw[PowerSeriesEmbadding]
        simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, ite_mul, zero_mul, ite_eq_left_iff, not_lt, j2, forall_const]
        have : x2 = p * s + (p - 1) - x1 := by
          exact Eq.symm ((fun {b a c} ↦ Int.sub_eq_iff_eq_add'.mpr) (id (Eq.symm x3)))
        simp only [PowerSeries.binomialSeries_nat, Frob, this, mul_ite, mul_zero, ite_eq_right_iff]
        intro hx
        choose l sl using hx
        have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 :=
          Int.natCast_pred_of_pos (Nat.pos_of_neZero p)
        have w :  p - 1 - x1 = p * (l - s) := by
          have hx2 : x2 = p * l := this.trans sl
          calc
            (p : ℤ) - 1 - x1 = x2 - p * s := by omega
            _ = p * l - p * s := by rw [hx2]
            _ = p * (l - s) := by ring
        have :  p - 1 - x1 > 0 :=by omega
        have w : p - 1 - x1 ≥ p :=by
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast Nat.Prime.pos hp.1
          have hprod : 0 < (p : ℤ) * (l - s) := by simpa [w] using this
          have hls_pos : 0 < l - s := by
            rcases mul_pos_iff.mp hprod with h | h
            · exact h.2
            · omega
          have hls : (1 : ℤ) ≤ l - s := by omega
          calc
            (p : ℤ) ≤ p * (l - s) := by
              simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left hls (le_of_lt hp_pos))
            _ = p - 1 - x1 := w.symm
        have : ¬ p - 1 - x1 ≥ p :=by
          omega
        exact False.elim (this w)
        rw[PowerSeriesEmbadding]
        simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, ite_mul, zero_mul, ite_eq_left_iff, not_lt, j2, forall_const
          , PowerSeries.binomialSeries_coeff]
        have : Ring.choose (s1 : ℤ) x1.natAbs = 0 := by
          simpa[Ring.choose_natCast s1 x1.natAbs] using Nat.choose_eq_zero_iff.mpr (Int.ofNat_lt.mp (by simpa[Int.natAbs_of_nonneg j2]))
        simp[this]
    have := this (p * s + (p - 1))
    simpa only[m1] using this
  apply (not_lt.mpr this)
  nth_rw 2 [← one_mul ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖]
  refine MulPosStrictMono.mul_lt_mul_of_pos_right l0 ?_
  simp
  refine inv_lt_one_of_one_lt₀ ?_
  simp
  refine Nat.Prime.one_lt hp.1




lemma psi_equiv  {x y : Fin p → AdicSeries 𝒪[K]} {f : AdicSeries 𝒪[K]} (hx : f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) ) (hy :  f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (y i) ) :  x  = y  := by
  have : ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i - y i) = 0 := by
    simp only [map_sub, smul_sub,sum_sub_distrib , hx.symm , hy.symm , sub_self]
  refine _root_.funext fun i => ?_
  calc
  _ = (x i - y i) + y i := by simp
  _ = 0 + y i := by simp[psi_only p this i]
  _ = _ := by simp



lemma varphi_equiv : varphi p (single (-1) 1) = ((single (-((p : ℤ))) (1 : 𝒪[K])) *
 (∑' i : ℕ ,  ((-1) * ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p])) - 1  - (PowerSeries.X (R := 𝒪[K])) ^ p : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) * (single (-((p : ℤ))) (1 : 𝒪[K]))) ^ i)) := by
  simp only [varphi, LMap,  Int.reduceNeg, AlgHom.coe_mk,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
     comp, IsUnit_HasComp p (Ne.symm (NeZero.ne' _)),↓reduceDIte,
    ToPS_single,Int.reduceNeg, Int.neg_nonneg, Int.reduceLE, ↓reduceIte, PowerSeries.zero_comp, map_zero, Int.reduceNeg,
     zero_add]
  rw[tsum_eq_single 0]
  simp only [Int.reduceNeg, CharP.cast_eq_zero, neg_zero, zero_sub, coeff_single_same,
   zpow_neg, zpow_one, one_smul]
  have := IsUnit_pow_mul p (K := K) (t := 1) (by simp)
  simp only[pow_one] at this
  refine Units.inv_eq_of_mul_eq_one_right ?_
  simp only [IsUnit.unit_spec, this]
  intro b hb
  rw[coeff_single_of_ne]
  simp_all
  simpa using hb



lemma psi_exist1 : single (-1) (1 : 𝒪[K]) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
varphi p (single (-1) (1 : 𝒪[K])) := by
  simp only[← sum_smul, Int.reduceNeg, PowerSeries.binomialSeries_nat]
  have M (a : 𝒪[K]⟦X⟧) (b c : AdicSeries 𝒪[K]) (ha : a ≠ 0) (habc  : a • b  =  a • c) :  b = c := by
     have : a • (b - c) = 0 := by simp[smul_sub, habc]
     simp[PowerSeries_Smul] at this
     rcases this with j1 | j2
     rw[← map_zero (PowerSeriesEmbadding K)] at j1
     have := AdicSeries.Injective_Embadding K j1
     exact (ha this).elim
     rw[← add_zero c, ← j2]
     ring
  have : (PowerSeries.X) * (∑ i :Fin p , ((1 : 𝒪[K]⟦X⟧) + PowerSeries.X ) ^ i.1) = ((1 : 𝒪[K]⟦X⟧) + PowerSeries.X ) ^ p - 1
    := by
    rw[Fin.sum_univ_eq_sum_range]
    nth_rw 1 [← add_sub_cancel_left 1 PowerSeries.X, mul_geom_sum]
  refine M (PowerSeries.X (R := 𝒪[K])) _ _ PowerSeries.X_ne_zero ?_
  simp[smul_smul, this]
  nth_rw 1 [PowerSeries_Smul]
  have f := PowerSeriesEmbadding_X (K := K)
  simp[f , varphi_equiv]
  have := IsUnit_pow_mul p (K := K) (t := 1) (by simp)
  simp[pow_one, f] at this
  simp[PowerSeries_Smul, f, this]

lemma psi_mul0  {x: Fin p → AdicSeries 𝒪[K]} (y : AdicSeries 𝒪[K]) {g: AdicSeries 𝒪[K]} (hx : g = ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i)) (i : Fin p) : ∃ z : Fin p → AdicSeries 𝒪[K] ,  (PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p y) * g = ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := by
  have : ∃ t : Fin p , i = (p - 1 - t : ℕ) := ⟨⟨(p - 1 - i : ℕ) ,Nat.sub_one_sub_lt_of_lt i.2⟩, by simpa using Eq.symm (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.2))⟩
  obtain ⟨t, ht⟩ := this
  rw[ht, hx]
  refine ⟨fun i => if i.1 ≥ (p - 1 - t : ℕ) then y * x ⟨i - (p - 1 - t : ℕ), by refine Nat.sub_lt_of_lt i.2⟩ else (single 1 1 + 1) * (y * x (i + t + 1)) ,
      ?_⟩
  rw[mul_sum]
  refine Eq.symm (Finset.sum_bijective (fun i => if i.1 ≥ (p - 1 - t : ℕ) then
  ⟨i - (p - 1 - t : ℕ), by refine Nat.sub_lt_of_lt i.2⟩ else (i + t + 1)) ⟨fun a1 {a2} ha12 => ?_ ,fun m => ?_⟩ ?_ ?_)
  rcases (Decidable.em (a1.1 ≥ (p - 1 - t : ℕ))) with j1 | j2
  rcases (Decidable.em (a2.1 ≥ (p - 1 - t : ℕ))) with j3 | j4
  simp [j1,j3] at ha12
  refine Fin.eq_of_val_eq ?_
  rw[← Nat.sub_add_cancel j1, ha12, Nat.sub_add_cancel j3]
  simp [j1,j4] at ha12
  have ha12 := Fin.val_eq_of_eq ha12
  rw[ge_iff_le, tsub_le_iff_right, not_le] at j4
  rw[Fin.val_add_eq_of_add_lt , Fin.val_add_eq_of_add_lt] at ha12
  simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] at ha12
  refine False.elim ?_
  have l1 : a1.1 - (p - 1 - t : ℕ) ≤ t := by
    simp[Nat.add_sub_of_le (((Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr t.2))]
    refine (Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr a1.2
  rw[ha12] at l1
  simp at l1
  exact Nat.lt_of_lt_pred j4
  simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), Fin.val_add_eq_of_add_lt (Nat.lt_of_lt_pred j4)]
  exact Nat.add_lt_of_lt_sub j4
  rcases (Decidable.em (a2.1 ≥ (p - 1 - t : ℕ))) with j3 | j4
  simp [j2,j3] at ha12
  have ha12 := Fin.val_eq_of_eq ha12
  rw[ge_iff_le, tsub_le_iff_right, not_le] at j2
  rw[Fin.val_add_eq_of_add_lt , Fin.val_add_eq_of_add_lt] at ha12
  simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] at ha12
  refine False.elim ?_
  have l1 : a2.1 - (p - 1 - t : ℕ) ≤ t := by
    simp[Nat.add_sub_of_le (((Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr t.2))]
    refine (Nat.le_sub_one_iff_lt (Nat.pos_of_neZero p)).mpr a2.2
  rw[← ha12] at l1
  simp at l1
  exact Nat.lt_of_lt_pred j2
  simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), Fin.val_add_eq_of_add_lt (Nat.lt_of_lt_pred j2)]
  exact Nat.add_lt_of_lt_sub j2
  simpa [j2,j4] using ha12
  rcases (Decidable.em (m  ≤  t)) with j1 | j2
  refine ⟨⟨m + (p - 1 - t : ℕ), ?_ ⟩ ,?_ ⟩
  refine Nat.add_lt_of_lt_sub ?_
  have : p - (p - 1 - t : ℕ) = t + 1 := by
    have : p = (p - 1 : ℕ) + 1 := by refine (Nat.sub_eq_iff_eq_add (NeZero.one_le)).mp rfl
    nth_rw 1 [this, Nat.sub_add_comm (Nat.sub_le (p - 1) ↑t)]
    refine Nat.add_left_inj.mpr (Nat.sub_sub_self (Nat.le_sub_one_of_lt t.2))
  rw[this]
  exact Order.lt_add_one_iff.mpr j1
  simp[Nat.le_add_left (p - 1 - t : ℕ) m.1]
  refine ⟨⟨m - (t + 1), (Nat.sub_lt_of_lt m.2)⟩,?_ ⟩
  simp at j2
  have : ¬ m - (t + 1) ≥ (p - 1 - t : ℕ) := by
    simpa only [ge_iff_le, tsub_le_iff_right, not_le, add_assoc,
    Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)] using m.2
  simp[this]
  refine Eq.symm (Fin.eq_of_val_eq ?_)
  rw[Fin.val_add_eq_of_add_lt, Fin.val_add_eq_of_add_lt]
  simp only [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1), add_assoc,
    Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
  refine Nat.succ_lt_succ_iff.mp ?_
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
  exact Nat.lt_add_right 1 m.2
  simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)]
  rw[Fin.val_add_eq_of_add_lt]
  refine Nat.succ_lt_succ_iff.mp ?_
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
  exact Nat.add_lt_add_right m.2 1
  refine Nat.succ_lt_succ_iff.mp ?_
  simp only [Nat.succ_eq_add_one, add_assoc, Nat.sub_add_cancel (Fin.val_add_one_le_of_gt j2)]
  exact Nat.lt_add_right 1 m.2
  refine fun i => ⟨fun ih => by simp ,fun ih => by simp⟩
  refine fun i ih => ?_
  rcases (Decidable.em (i.1 ≥ (p - 1 - t : ℕ))) with j1 | j2
  simp only[j1, smul_mul_smul, ↓reduceIte, ← PowerSeries.binomialSeries_add, Int.ofNat_add_ofNat,
     Nat.add_sub_of_le j1, map_mul]
  simp only[j2, smul_mul_smul, ↓reduceIte, ← PowerSeries.binomialSeries_add]
  simp at j2
  have : ((p - 1 - t : ℕ) : ℤ) + ((i + t + 1  : Fin p): ℕ) = i.1 + p := by
    rw[Fin.val_add_eq_of_add_lt, Fin.val_add_eq_of_add_lt]
    simp[Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)]
    calc
      _ =  ((p - 1 - t : ℕ) : ℤ) + t + 1 + i := by ring
      _ = (((p - 1 - t : ℕ) + t : ℕ): ℤ) + 1 + i := by rw[Int.ofNat_add_ofNat]
      _ = ((p - 1 : ℕ) : ℤ) + 1 + i := by simp[(Nat.sub_add_cancel (Nat.le_sub_one_of_lt t.2))]
      _ =  _ :=by
        rw[add_comm _ (p : ℤ), Int.natCast_pred_of_pos (Nat.pos_of_neZero p), sub_add_cancel]
    exact Nat.lt_of_succ_lt j2
    rw[Fin.val_add_eq_of_add_lt]
    simpa [Nat.mod_eq_of_lt (Nat.Prime.one_lt hp.1)] using j2
    exact Nat.lt_of_succ_lt j2
  rw[this, PowerSeries.binomialSeries_add, ← smul_smul, map_mul, map_mul]
  rw[varphi_one_add_X p, ← PowerSeries_Smul]



lemma psi_mul  {x y : Fin p → AdicSeries 𝒪[K]} {f g: AdicSeries 𝒪[K]} (hx : f = ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) ) (hy :  g = ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (y i) ): ∃ z : Fin p → AdicSeries 𝒪[K] , f * g  = ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := by
  have (i : Fin p) := psi_mul0 p (x i) hy i
  choose f1 f1t using this
  refine ⟨fun j  => ∑ i : Fin p , f1 i j  ,?_ ⟩
  simpa only[hx, sum_mul, f1t, map_sum, smul_sum] using sum_comm

lemma single_psi_mul (n : ℕ)  :∃ z : Fin p → AdicSeries 𝒪[K] , single (- n - 1 : ℤ) (1 : 𝒪[K]) =  ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := by
  induction' n with d hd
  refine ⟨fun i => single (- 1) (1 : 𝒪[K]) , by simpa [CharP.cast_eq_zero, neg_zero, zero_sub, Int.reduceNeg] using psi_exist1 p⟩
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev]
  rw[show single (-1 + -↑d - 1) (1 : 𝒪[K]) = single (-1) (1 : 𝒪[K]) * single (- d - 1: ℤ) (1 : 𝒪[K])  by
    simp[single_mul]; ring_nf]
  obtain ⟨m , hm⟩ := hd
  refine psi_mul p (psi_exist1 p) hm
variable [CharZero K]

lemma Act_Change {a : ℤ_[p]}(ha : a ≠ 0)(f : 𝒪[K]⟦X⟧) : LMap p ha ((PowerSeriesEmbadding K) f) =
   (PowerSeries.G_action p K a f) := by
  simp [LMap, AdicSeries.PowerSeries_Comp (AdicSeries.IsUnit_HasComp p ha),
    PowerSeries.G_action, PowerSeries.G_action1]
  rfl



lemma varphi_Change (f : 𝒪[K]⟦X⟧) : varphi p ((PowerSeriesEmbadding K) f) =
   (PowerSeries.varphi p K f) := by
  simp[PowerSeries.varphi, varphi]
  refine Act_Change p (K := K) _ _
lemma psi_exsit_0 (f : AdicSeries 𝒪[K]): ∃ x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  obtain ⟨u , ⟨su1, su2⟩⟩ := PowerSeries.psi_exsit p K (ToPS f)
  have l (n : ℕ) := single_psi_mul p (K := K) n
  choose l1 hl1 using l
  have hl2 {a : 𝒪[K]} (n : ℕ) : single (- n - 1 : ℤ) a =  ∑ i  : Fin p , PowerSeries.binomialSeries ↥𝒪[K] (i.1 : ℤ) •
    (varphi p) (a • l1 n i) := by
    simp only[map_smul, smul_comm _ a _, ← smul_sum,← hl1]
    ext m
    refine Subtype.ext_iff.mp ?_
    simp
  refine ⟨fun i => u i + ∑' (j : ℕ) , f.coeff (- j - 1 : ℤ) • l1 j i , ?_⟩
  have s1 (i : Fin p): Summable (fun j : ℕ => f.coeff (- j - 1 : ℤ) • l1 j i) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (G := AdicSeries 𝒪[K]) ?_
    rw [Nat.cofinite_eq_atTop]
    refine NormedAddCommGroup.tendsto_atTop.mpr ?_
    intro ε hε
    have hidx : Tendsto (fun j : ℕ => (- (j : ℤ) - 1)) atTop atBot := by
      refine Filter.tendsto_atTop_atBot.mpr fun b => ?_
      by_cases hb : 0 ≤ b
      · refine ⟨b.toNat + 1, fun j hj => ?_⟩
        have hj' : ((b.toNat + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hj
        have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
        omega
      · refine ⟨(-b).toNat + 1, fun j hj => ?_⟩
        have hj' : (((-b).toNat + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hj
        have hb' : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
        omega
    have hc : Tendsto (fun j : ℕ => f.coeff (- j - 1 : ℤ)) atTop (nhds 0) :=
      f.2.comp hidx
    rw [NormedAddCommGroup.tendsto_atTop] at hc
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj => ?_⟩
    simp only [sub_zero]
    rw [AdicSeries_smul]
    calc
      ‖f.coeff (-j - 1 : ℤ)‖ * ‖l1 j i‖ ≤ ‖f.coeff (-j - 1 : ℤ)‖ := by
        change ‖f.coeff (-j - 1 : ℤ)‖ * ‖l1 j i‖ ≤
          ‖f.coeff (-j - 1 : ℤ)‖
        exact mul_le_of_le_one_right (norm_nonneg _)
          (AdicSeries_norm_le_one _ _)
      _ = ‖f.coeff (-j - 1 : ℤ) - 0‖ := by simp
      _ < ε := hN j hj
  have s2 (i : Fin p): Summable (fun j : ℕ => (varphi p) (f.coeff (- j - 1 : ℤ) • l1 j i)) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (G := AdicSeries 𝒪[K]) ?_
    rw [Nat.cofinite_eq_atTop]
    refine NormedAddCommGroup.tendsto_atTop.mpr ?_
    intro ε hε
    have hidx : Tendsto (fun j : ℕ => (- (j : ℤ) - 1)) atTop atBot := by
      refine Filter.tendsto_atTop_atBot.mpr fun b => ?_
      by_cases hb : 0 ≤ b
      · refine ⟨b.toNat + 1, fun j hj => ?_⟩
        have hj' : ((b.toNat + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hj
        have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
        omega
      · refine ⟨(-b).toNat + 1, fun j hj => ?_⟩
        have hj' : (((-b).toNat + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hj
        have hb' : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
        omega
    have hc : Tendsto (fun j : ℕ => f.coeff (- j - 1 : ℤ)) atTop (nhds 0) :=
      f.2.comp hidx
    rw [NormedAddCommGroup.tendsto_atTop] at hc
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj => ?_⟩
    simp only [sub_zero]
    rw [varphi_norm_le]
    rw [AdicSeries_smul]
    calc
      ‖f.coeff (-j - 1 : ℤ)‖ * ‖l1 j i‖ ≤ ‖f.coeff (-j - 1 : ℤ)‖ := by
        change ‖f.coeff (-j - 1 : ℤ)‖ * ‖l1 j i‖ ≤
          ‖f.coeff (-j - 1 : ℤ)‖
        exact mul_le_of_le_one_right (norm_nonneg _)
          (AdicSeries_norm_le_one _ _)
      _ = ‖f.coeff (-j - 1 : ℤ) - 0‖ := by simp
      _ < ε := hN j hj
  have hcont : Continuous (varphi p : AdicSeries 𝒪[K] → AdicSeries 𝒪[K]) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_eq_norm, ← map_sub, varphi_norm_le]
    simpa only [dist_eq_norm] using hy
  change f = ∑ i : Fin p, PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
    varphi p ((PowerSeriesEmbadding K) (u i) +
      ∑' j : ℕ, f.coeff (-j - 1 : ℤ) • l1 j i)
  simp only [map_add, smul_add, sum_add_distrib, Summable.map_tsum (s1 _) (varphi p) hcont,
   PowerSeries_Smul, ← Summable.tsum_mul_left ((PowerSeriesEmbadding K) (PowerSeries.binomialSeries ↥𝒪[K] _))
    (s2 _), ← (Summable.tsum_finsetSum fun i hi => (Summable.mul_left _ (s2 _)))]
  simp only[← PowerSeries_Smul]
  have :  ∑ x : Fin p , PowerSeries.binomialSeries ↥𝒪[K] (x.1 : ℤ) •
    (varphi p) ((PowerSeriesEmbadding K) (u x)) =   ToPS f  := by
    simp only [varphi_Change, su1, smul_eq_mul, map_sum,
      PowerSeriesEmbadding_mul, PowerSeries_Smul]
  nth_rw 1[Has_Sum_2 f, this]
  simp only [hl2]



lemma psi_exsit (f : AdicSeries 𝒪[K]): ∃! x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  obtain ⟨j , hj⟩ := psi_exsit_0 p f
  refine ⟨j , ⟨hj , fun y hy => (psi_equiv p hy hj)⟩⟩




noncomputable def psi: (AdicSeries 𝒪[K])  →ₗ[𝒪[K]] (AdicSeries 𝒪[K])  where
   toFun x := (psi_exsit p x).choose 0
   map_add' x y:=by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p y)
    obtain ⟨h3,l3⟩ :=Exists.choose_spec (psi_exsit p (x+y))
    have : x + y = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (((psi_exsit p x).choose i) +
     ((psi_exsit p y).choose i)) :=by simpa[h1, h2, map_add, LeftDistribClass.left_distrib] using Eq.symm sum_add_distrib
    rw[← (l3 _ this) ]
   map_smul' a x:= by
    obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p x)
    obtain ⟨h2,l2⟩ :=Exists.choose_spec (psi_exsit p (a•x))
    have : a • x = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
     varphi p (a • (psi_exsit p x).choose i)  :=by
      simp[map_smul,  h1, smul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw[smul_comm]
    simp[← (l2 _ this)]

lemma varphi_is_inverse  : (psi p (K:=K)) ∘ (varphi p (K:=K))  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (varphi p f))
  have : (varphi p f) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
   varphi p (if i = 0 then f else 0) :=by
    have : (varphi p f) = ∑ i :Fin p , if i = 0 then (varphi p f) else 0 := by
      exact Eq.symm (Fintype.sum_ite_eq' 0 fun j ↦ (varphi p) f)
    rw[this]
    refine Fintype.sum_congr _ _ fun i => ?_
    rcases eq_or_ne i 0 with j1| j2
    simp[j1]
    simp[j2]
  simp[← (l1 _ this)]
