import PadicFunctionalAnalysis.TopologicalSpace


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
variable [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open Finset Filter Polynomial ValuativeRel
open scoped PowerSeries LaurentSeries

namespace AdicSeries

def ToPS : AdicSeries 𝒪[K] →+ 𝒪[K]⟦X⟧ where
  toFun f := PowerSeries.mk (fun n => f.coeff n)
  map_zero' := by ext n ; simp
  map_add' _ _:= by ext n ; simp


lemma ToPS_single {a : 𝒪[K]} (n):  ToPS (single n a) = if n ≥ 0 then a • (PowerSeries.X ^ n.natAbs) else 0
  := by
  rcases Decidable.em (n ≥ 0) with j1|j2
  simp[ToPS, coeff_single, j1]
  ext s
  refine Subtype.ext_iff.mp ?_
  simp only[map_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
  PowerSeries.coeff_mk, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Eq.symm (ite_cond_congr (Nat.ToInt.eq_eq rfl (Int.natAbs_of_nonneg j1)))
  simp[j2]
  simp at j2
  ext s
  refine Subtype.ext_iff.mp ?_
  simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_single, PowerSeries.coeff_mk,
    map_zero]
  have : ¬ s = n := by
    by_contra ja
    rw[← ja] at j2
    have : ¬  (s : ℤ) < 0 := by exact Int.not_ofNat_neg s
    exact False.elim (this j2)
  simp[this]

lemma ToPS_equal  (f : 𝒪[K]⟦X⟧):  ToPS f = f := by
  ext n
  simp[ToPS]
  exact SetLike.coe_eq_coe.mp rfl




lemma ToPS_single_le_zero {a : 𝒪[K]} {n} (hn : n ≥ 0) (f : 𝒪[K]⟦X⟧):  ToPS (single n a * (f : AdicSeries _)) =
  a • PowerSeries.X ^ n.natAbs * f
  := by
  ext m
  refine Subtype.ext_iff.mp ?_
  have l1 := coeff_mul_single_add K (r := a) (a := m - n) (b := n) (x := (f : AdicSeries _))
  simp only [sub_add_cancel] at l1
  rcases le_or_gt n ↑m with j1 |j2
-- coeff_X_pow_mul
  have l2 := PowerSeries.coeff_X_pow_mul f n.natAbs (m - n).natAbs
  have : (m - n).natAbs + n.natAbs = m := by
    refine Int.ofNat_inj.mp ?_
    simp[Int.natAbs_of_nonneg (Int.sub_nonneg_of_le j1), Int.natAbs_of_nonneg hn]
  simp[this] at l2
  simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PowerSeries.coeff_mk, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (single n a) _,
    l1 , l2]
  rw[mul_comm a _]
  simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    sub_neg, show ¬ m < n by simp[j1], ↓reduceIte]
  simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
  Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (single n a) _ , l1]
  rw[mul_comm a _]
  have : ¬ n.natAbs ≤ m := by
    simp
    refine Int.ofNat_lt.mp ?_
    simp[Int.natAbs_of_nonneg hn, j2]
  simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    sub_neg, j2, ↓reduceIte, zero_mul,PowerSeries.coeff_X_pow_mul', this]

lemma ToPS_single_nle_zero {n} (hn : n < 0) (f : 𝒪[K]⟦X⟧):  ToPS (single n 1 * (f : AdicSeries _)) =
 PowerSeries.mk (fun m => f.coeff (m + n.natAbs))
  := by
  ext m
  refine Subtype.ext_iff.mp ?_
  have l1 := coeff_mul_single_add K (r := 1) (a := m - n) (b := n) (x := (f : AdicSeries _))
  simp only [sub_add_cancel, mul_one] at l1
  simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk,  PowerSeries.coeff_mk, mul_comm (single n _) _,
  l1]
  have : m - n = (m + n.natAbs : ℕ) := by
    simp only [Nat.cast_add]
    refine Int.sub_eq_iff_eq_add.mpr ?_
    simp [add_assoc, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn)]
  rw[this]
  exact SetLike.coe_eq_coe.mp rfl

lemma ToPS_nle_zero_equal {n} (hn : n < 0) (f : 𝒪[K]⟦X⟧):  ToPS (f : AdicSeries 𝒪[K]) =
ToPS (single n 1 * (f : AdicSeries 𝒪[K])) * PowerSeries.X ^ n.natAbs +
 ∑ i ∈ range n.natAbs , PowerSeries.coeff i f • (PowerSeries.X)^ i   := by
  ext m
  refine Subtype.ext_iff.mp ?_
  simp only [ToPS_equal, ToPS_single_nle_zero hn, map_add, map_sum, map_smul, smul_eq_mul,
  PowerSeries.coeff_mul_X_pow']
  rcases  Decidable.em (n.natAbs ≤ m) with j1 | j2
  · rw [if_pos j1, PowerSeries.coeff_mk, Nat.sub_add_cancel j1]
    simp only [left_eq_add]
    refine Finset.sum_eq_zero fun j sj => ?_
    rw [PowerSeries.coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    intro hjm
    exact False.elim (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp sj) j1) hjm.symm)
  · simp [j2, PowerSeries.coeff_X_pow]

lemma F_Pow_comp_equal {a : 𝒪[K]} {f g : 𝒪[K]⟦X⟧} {h : f.HasComp g}:  (a • f) ∘ᶠ g = a • (f ∘ᶠ g) := by
  rw[PowerSeries.smul_eq_C_mul f a, PowerSeries.mul_comp PowerSeries.C_HasComp h, PowerSeries.C_comp, ← PowerSeries.smul_eq_C_mul _ a]


lemma X_Pow_comp_equal {i} {a : 𝒪[K]} {g : 𝒪[K]⟦X⟧}:  (a • (PowerSeries.X) ^ i) ∘ᶠ g = a • g ^ i := by
  rw[F_Pow_comp_equal, PowerSeries.pow_comp PowerSeries.X_HasComp , PowerSeries.X_comp]
  refine PowerSeries.pow_HasComp (PowerSeries.X_HasComp)

lemma one_X_Pow_comp {i}  {g : 𝒪[K]⟦X⟧}:  ((PowerSeries.X) ^ i) ∘ᶠ g =  g ^ i := by
  rw[PowerSeries.pow_comp PowerSeries.X_HasComp , PowerSeries.X_comp]


lemma Has_Sum (f : AdicSeries 𝒪[K]): Summable (fun n : ℕ => single (- n - 1) (f.coeff (- n - 1)))
 := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (G := AdicSeries 𝒪[K]) ?_)
  simp only [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
  intro s hs
  obtain ⟨N, HN⟩ := NormedAddCommGroup.tendsto_atBot.mp f.2 s hs
  refine ⟨N.natAbs, fun h sh => ?_⟩
  simp only[sub_zero, AdicSeries_norm_eq_single]
  simp only [ge_iff_le, sub_zero] at HN
  refine HN _ ?_
  have sh' : (N.natAbs : ℤ) ≤ (h : ℤ) := by
    exact_mod_cast sh
  have hneg : -(h : ℤ) ≤ -(N.natAbs : ℤ) := by
    exact neg_le_neg sh'
  have hneg' : (-(h : ℤ) - 1) ≤ (-(N.natAbs : ℤ) - 1) := by
    exact sub_le_sub_right hneg 1
  have hneg'' : (-(N.natAbs : ℤ) - 1) ≤ (-(N.natAbs : ℤ)) := by
    exact sub_le_self _ (by decide : (0 : ℤ) ≤ 1)
  have hN' : (-(N.natAbs : ℤ)) ≤ N := by
    cases N  with
    | ofNat n =>
        simp
    | negSucc n =>
        simp
        have :Int.negSucc n + 1 = - (n : ℤ):= by simp only [Int.negSucc_add_one_eq_neg_ofNat_iff]
        rw[← (Int.add_sub_cancel (Int.negSucc n) 1), this]
        ring_nf
        exact Int.le_refl (-1)
  exact le_trans (le_trans hneg' hneg'') hN'

lemma Has_Sum' (f : AdicSeries 𝒪[K]): ∑' n : ℕ , single (- n - 1) (f.coeff (- n - 1)) = f - ToPS f
 := by
  ext m
  refine Subtype.ext_iff.mp ?_
  simp only [coeff_Summable_tsum (Has_Sum f), PowerSeriesEmbadding, ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AlgHom.coe_mk,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk
    , coeff_sub', Pi.sub_apply]
  rcases Decidable.em (m < 0) with j1 | j2
  have : ∑' n : ℕ , (single (- n - 1) (f.coeff (- n - 1))).coeff m =  ∑ n ∈ {(m + 1).natAbs} , (single (- n - 1) (f.coeff (- n - 1))).coeff m
   := by
    refine tsum_eq_sum' fun j hj => ?_
    simp[coeff_single] at hj
    simp[hj.1]
  simp only [j1, ↓reduceIte, sub_zero, this , sum_singleton]
  simp [Int.ofNat_natAbs_of_nonpos j1]
  simp[j2, ↓reduceIte, Int.ofNat_natAbs_of_nonneg (by simpa using j2)]
  rw[← tsum_zero (β := ℕ) (L := SummationFilter.unconditional ℕ)]
  refine tsum_congr fun b => ?_
  have : ¬ m = - b - 1 := by
    by_contra ga
    have : ¬ - (b : ℤ) ≥ 1 := by
      simp only [ge_iff_le, not_le]
      refine Int.neg_lt_of_neg_lt (Int.compare_eq_lt.mp rfl)
    simp[ga, this] at j2
  simp[this]

lemma Has_Sum_2 (f : AdicSeries 𝒪[K]): f = ToPS f + ∑' n : ℕ , single (- n - 1) (f.coeff (- n - 1))
 :=by
  simp[Has_Sum']

def HasComp  (f : AdicSeries 𝒪[K]) (g : 𝒪[K]⟦X⟧): Prop :=
(IsUnit (g : AdicSeries 𝒪[K])) ∧ (PowerSeries.HasComp (ToPS f) g)


noncomputable def comp (f : AdicSeries 𝒪[K]) (g : 𝒪[K]⟦X⟧)
: AdicSeries 𝒪[K]  :=
  letI: Decidable (f.HasComp g) :=Classical.propDecidable (f.HasComp g)
  if h: (f.HasComp g) then (((ToPS f) ∘ᶠ g : AdicSeries 𝒪[K]) + ∑' i : ℕ , (f.coeff (- i - 1)) •
   ((IsUnit.unit h.1)^ (- (i : ℤ) - 1)).1) else 0

scoped infixr:90 " ∘ᵃ " => AdicSeries.comp

lemma Has_Sum_Comp {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h : f.HasComp g) :
    Summable (fun i : ℕ =>
      (f.coeff (- i - 1)) • ((IsUnit.unit h.1)^ (- (i : ℤ) - 1)).1) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (G := AdicSeries 𝒪[K]) ?_)
  simp only [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
  intro s hs
  obtain ⟨N, HN⟩ := NormedAddCommGroup.tendsto_atBot.mp f.2 s hs
  refine ⟨N.natAbs, fun h sh => ?_⟩
  simp only[sub_zero, AdicSeries_smul]
  rw[← mul_one s]
  refine mul_lt_mul_of_nonneg_of_pos ?_ (norm_le_one K _) (norm_nonneg _) (by simp)
  simp only [ge_iff_le, sub_zero] at HN
  refine HN _ ?_
  have sh' : (N.natAbs : ℤ) ≤ (h : ℤ) := by
    exact_mod_cast sh
  have hneg : -(h : ℤ) ≤ -(N.natAbs : ℤ) := by
    exact neg_le_neg sh'
  have hneg' : (-(h : ℤ) - 1) ≤ (-(N.natAbs : ℤ) - 1) := by
    exact sub_le_sub_right hneg 1
  have hneg'' : (-(N.natAbs : ℤ) - 1) ≤ (-(N.natAbs : ℤ)) := by
    exact sub_le_self _ (by decide : (0 : ℤ) ≤ 1)
  have hN' : (-(N.natAbs : ℤ)) ≤ N := by
    cases N  with
    | ofNat n =>
        simp
    | negSucc n =>
        simp
        have :Int.negSucc n + 1 = - (n : ℤ):= by simp only [Int.negSucc_add_one_eq_neg_ofNat_iff]
        rw[← (Int.add_sub_cancel (Int.negSucc n) 1), this]
        ring_nf
        exact Int.le_refl (-1)
  exact le_trans (le_trans hneg' hneg'') hN'


theorem coeff_summable1 {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n} (h : f.HasComp g) :
  Summable fun (i : ℕ) => (f.coeff (- i - 1)) * (((IsUnit.unit h.1)
  ^ (- (i : ℤ) - 1)).1).coeff n :=by
  have hs := (Has_Sum_Comp h).map
    (coeff.addMonoidHom (K := 𝒪[K]) n) (continuous_coeff (K := K) n)
  refine hs.congr fun i => ?_
  change (f.coeff (-i - 1) •
      ((IsUnit.unit h.1) ^ (- (i : ℤ) - 1)).1).coeff n = _
  rw [AdicSeries.coeff_smul]
  rw [smul_eq_mul]

theorem coeff_summable2 {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n} (h : f.HasComp g) :
  Summable fun (i : ℕ) =>  (f.coeff i) * (((IsUnit.unit h.1) ^ i).1).coeff n :=by
  have hpow (i : ℕ) :
      (PowerSeriesEmbadding K) (g ^ i) = ((IsUnit.unit h.1) ^ i).1 := by
    simp only [map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  by_cases hn : n < 0
  · have hzero :
        (fun i : ℕ => f.coeff i * (((IsUnit.unit h.1) ^ i).1).coeff n) =
          fun _ : ℕ => 0 := by
      funext i
      rw [← hpow i]
      simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, hn, ↓reduceIte, mul_zero]
    rw [hzero]
    exact summable_zero
  · obtain ⟨N, hN⟩ := h.2 n.natAbs
    have hterm (i : ℕ) :
        f.coeff i * (((IsUnit.unit h.1) ^ i).1).coeff n =
          PowerSeries.coeff i (ToPS f) * PowerSeries.coeff n.natAbs (g ^ i) := by
      rw [← hpow i]
      simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        PowerSeries.coeff_mk, PowerSeriesEmbadding, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hn, ↓reduceIte]
    apply summable_of_hasFiniteSupport
    refine Set.Finite.subset (Set.finite_Iio N) ?_
    intro i hi
    simp only [Function.mem_support, Set.mem_Iio] at hi ⊢
    by_contra hlt
    apply hi
    rw [hterm]
    exact hN i (Nat.le_of_not_gt hlt)


theorem coeff_summable {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n} (h : f.HasComp g) :
  Summable fun (i : ℤ) =>  (f.coeff i) * (((IsUnit.unit h.1) ^ i).1).coeff n :=by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using coeff_summable2 h
  · simpa only [neg_add_rev, Int.reduceNeg, add_comm, Int.add_neg_one] using
      coeff_summable1 h


theorem coeff_comp_N {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n : ℕ} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff n = (ToPS f ∘ᶠ g).coeff n +  ∑' (i : ℕ) , (f.coeff (- i - 1)) * (((IsUnit.unit h.1) ^ (- (i : ℤ) - 1)).1).coeff n :=by
  simp[AdicSeries.comp,h, ↓reduceDIte, AdicSeries.coeff_Summable_tsum (Has_Sum_Comp h)]
  exact SetLike.coe_eq_coe.mp rfl

theorem coeff_comp_toPS {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n : ℕ} (h : f.HasComp g) :
  (ToPS f ∘ᶠ g).coeff n =  ∑' (i : ℕ) , (f.coeff i) * (((IsUnit.unit h.1) ^ i).1).coeff n :=by
  rw [PowerSeries.coeff_comp h.2]
  have hpow (i : ℕ) :
      (PowerSeriesEmbadding K) (g ^ i) = ((IsUnit.unit h.1) ^ i).1 := by
    simp only [map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hsupport : Function.HasFiniteSupport
      (fun i : ℕ => PowerSeries.coeff i (ToPS f) *
        PowerSeries.coeff n (g ^ i)) := by
    obtain ⟨N, hN⟩ := h.2 n
    refine Set.Finite.subset (Set.finite_Iio N) ?_
    intro i hi
    simp only [Function.mem_support, Set.mem_Iio] at hi ⊢
    by_contra hlt
    exact hi (hN i (Nat.le_of_not_gt hlt))
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional ℕ) hsupport]
  apply tsum_congr
  intro i
  rw [← hpow i]
  simp only [ToPS, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, Int.not_ofNat_neg, ↓reduceIte,
    Int.natAbs_natCast]

--(ToPS f ∘ᶠ g).coeff n
theorem coeff_comp_invN {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n : ℕ} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff (- n - 1) = ∑' (i : ℕ) , (f.coeff (- i - 1)) * (((IsUnit.unit h.1) ^ (- (i : ℤ) - 1)).1).coeff (- n - 1) :=by
  simp[AdicSeries.comp,h, ↓reduceDIte, AdicSeries.coeff_Summable_tsum (Has_Sum_Comp h)]
  simp only[PowerSeriesEmbadding]
  have : - ( n : ℤ) - 1 < 0 := by
    simp
    refine Int.neg_lt_of_neg_lt ?_
    exact Int.compare_eq_lt.mp rfl
  simp[this]


theorem coeff_comp {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff n =  ∑' (i : ℤ) , (f.coeff i) * (((IsUnit.unit h.1) ^ i).1).coeff n := by
    cases n  with
    | ofNat N =>
        rw[tsum_of_nat_of_neg_add_one (M := 𝒪[K])]
        simp only [Int.ofNat_eq_natCast, coeff_comp_N h, coeff_comp_toPS h]
        simp
        simp only [Int.reduceNeg, add_comm, Int.add_neg_one]
        simp only [Int.ofNat_eq_natCast]
        refine coeff_summable2 h
        simp only [Int.ofNat_eq_natCast]
        simp only [neg_add_rev, Int.reduceNeg, add_comm, Int.add_neg_one]
        refine coeff_summable1 h
    | negSucc N =>
        rw[tsum_of_nat_of_neg_add_one (M := 𝒪[K])]
        have : Int.negSucc N = IntCast.intCast (Int.negSucc N) := by exact Int.neg_inj.mp rfl
        rw[this,Ring.intCast_negSucc]
        have : -( (N + 1 : ℕ) : ℤ) = - (N + 1) := by exact Int.neg_inj.mpr rfl
        simp only [this, zpow_natCast, neg_add_rev,
          Int.reduceNeg, add_comm (- 1) _ ,Int.add_neg_one]
        rw[coeff_comp_invN h, right_eq_add]
        simp
        simp only[← map_pow, PowerSeriesEmbadding]
        have (n : ℕ): - ( n : ℤ) - 1 < 0 := by
          simp
          refine Int.neg_lt_of_neg_lt ?_
          exact Int.compare_eq_lt.mp rfl
        simp[this]
        refine coeff_summable2 h
        simp only [neg_add_rev, Int.reduceNeg, add_comm (- 1) _ ,Int.add_neg_one]
        refine coeff_summable1 h


lemma Summable_of_Z {f g : ℤ → 𝒪[K]} (hf : Tendsto f atBot (nhds 0))
    (hg : Tendsto g atTop (nhds 0)) : Summable (fun a : ℤ ↦ f a * g a) := by
  rw[summable_iff_vanishing_norm]
  intro ε hs
  rw[NormedAddCommGroup.tendsto_atBot] at hf
  rw[NormedAddCommGroup.tendsto_atTop] at hg
  choose  N1 hN1 using (hf ε hs)
  choose  N2 hN2 using (hg ε hs)
  simp at hN1 hN2
  refine ⟨(Ioo N1 N2) , fun t ht => ?_ ⟩
  rcases (Finset.eq_empty_or_nonempty t) with j1|j2
  · rw[j1]
    simp only [Finset.sum_empty, norm_zero]
    exact hs
  refine IsUltrametricDist.Nonarchimedean j2 fun k jk => ?_
  have : ¬ k ∈ (Ioo N1 N2) :=by exact Disjoint.notMem_of_mem_left_finset ht jk
  simp only [mem_Ioo, not_and, not_lt] at this
  rcases (Decidable.em (N1 < k)) with j1|j2
  have s1: N2 ≤ k := (this j1)
  rw[norm_mul,← one_mul ε]
  refine mul_lt_mul' (PadicField.val_int_le_one K (f k)) (hN2 _ s1)
   (norm_nonneg _) Real.zero_lt_one
  simp only [not_lt] at j2
  rw[norm_mul,← mul_one ε]
  refine mul_lt_mul_of_nonneg_of_pos (hN1 k j2) (PadicField.val_int_le_one K _)
    (norm_nonneg _) Real.zero_lt_one


theorem add_HasComp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂).HasComp g := by
  refine ⟨h₁.1 , ?_⟩
  simp
  refine PowerSeries.add_HasComp h₁.2 h₂.2


theorem sub_HasComp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ - f₂).HasComp g := by
  refine ⟨h₁.1 , ?_⟩
  simp
  refine PowerSeries.sub_HasComp h₁.2 h₂.2

lemma PowerSeriesEmbadding_X :
    (PowerSeriesEmbadding K) PowerSeries.X = single 1 1 := by
  ext n
  refine Subtype.ext_iff.mp ?_
  have {n} := PowerSeries.coeff_X_pow (R := 𝒪[K]) n 1
  simp at this
  simp [coeff_single, PowerSeriesEmbadding, this]
  rcases Decidable.em (n < 0) with j1 | j2
  simp [j1]
  by_contra hs
  simp [hs] at j1
  simp [j2]
  have hn : n = n.natAbs := (Int.natAbs_of_nonneg (by simpa using j2)).symm
  refine ite_cond_congr ?_
  nth_rw 2 [hn]
  exact Nat.ToInt.eq_eq rfl rfl

lemma Comp_X {f : AdicSeries 𝒪[K]}  : f ∘ᵃ PowerSeries.X  = f := by
  have l := PowerSeriesEmbadding_X (K := K)
  have : f.HasComp PowerSeries.X := by
    refine ⟨?_, ?_ ⟩
    refine IsUnit.of_mul_eq_one (single (-1) 1) ?_
    simp[l]
    refine PowerSeries.HasComp_of_constantCoeff_eq_zero (PowerSeries.constantCoeff_X)
  simp[comp, this]
  have (a : 𝒪[K])(i : ℕ): a • ((IsUnit.unit this.1)^ (- (i : ℤ) - 1)).1 = single (- (i : ℤ) - 1) a := by
    have t: ((IsUnit.unit this.1)^ (- (i : ℤ) - 1)).1 = ((IsUnit.unit this.1)⁻¹).1 ^ (i + 1) := by
      rw[← (Units.val_pow_eq_pow_val this.left.unit⁻¹ (i + 1))]
      refine Units.val_inj.mpr ?_
      simp
      refine eq_inv_of_mul_eq_one_left ?_
      simp[← (zpow_natCast this.left.unit _),← zpow_add]

    have : (IsUnit.unit this.1)⁻¹.1 = single (-1) 1 := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      simp[l]
    simp[t, this]
    ring_nf
  simp[this]
  exact Eq.symm (Has_Sum_2 f)

lemma PowerSeries_Comp {f g : 𝒪[K]⟦X⟧} (h : (f : AdicSeries 𝒪[K]).HasComp g) : f ∘ᵃ g = f ∘ᶠ g := by
  simp[comp, h , ToPS_equal]
  ext m
  refine Subtype.ext_iff.mp ?_
  simp[PowerSeriesEmbadding]
  have (i : ℕ) : - (i : ℤ) <  1 := Int.neg_lt_of_neg_lt (Int.compare_eq_lt.mp rfl)
  simp[this]


theorem add_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂) ∘ᵃ g =f₁ ∘ᵃ g + f₂ ∘ᵃ g  :=by
  simp[comp, h₁ , h₂ , add_HasComp, PowerSeries.add_comp h₁.2 h₂.2]
  ring_nf
  simp[add_assoc ((PowerSeriesEmbadding K) (ToPS f₁ ∘ᶠ g)
   + (PowerSeriesEmbadding K) (ToPS f₂ ∘ᶠ g)) _ _]
  rw[← Summable.tsum_add]
  refine tsum_congr fun j => (Module.add_smul _ _ _)
  simpa[neg_sub_comm] using Has_Sum_Comp h₁
  simpa[neg_sub_comm] using Has_Sum_Comp h₂


set_option backward.isDefEq.respectTransparency false
theorem sub_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ - f₂) ∘ᵃ g =f₁ ∘ᵃ g - f₂ ∘ᵃ g  :=by
  simp[comp, h₁ , h₂ , sub_HasComp, PowerSeries.sub_comp h₁.2 h₂.2]
  ring_nf
  sorry
/- simp
  rw[← Summable.tsum_sub]
  refine tsum_congr fun j => (sub_smul _ _ _)
  simpa[neg_sub_comm] using Has_Sum_Comp h₁
  simpa[neg_sub_comm] using Has_Sum_Comp h₂
-/


theorem one_hascomp {g : 𝒪[K]⟦X⟧} (sh : IsUnit (g : AdicSeries 𝒪[K]))  :
  (1 : AdicSeries 𝒪[K]).HasComp g  :=by
   refine ⟨sh ,?_ ⟩
   have : ToPS 1 = (1 : 𝒪[K]⟦X⟧):= by
    ext n
    simp[ToPS]
   rw[this]
   exact PowerSeries.one_HasComp

theorem one_comp {g : 𝒪[K]⟦X⟧} (sh : IsUnit (g : AdicSeries 𝒪[K])) :
    1 ∘ᵃ g = 1  :=by
    ext n
    refine Subtype.ext_iff.mp ?_
    simp [coeff_comp ,one_hascomp sh, coeff_one]


theorem zero_comp {g : 𝒪[K]⟦X⟧} : 0 ∘ᵃ g = 0 :=by
  simp[comp]

def L0 : 𝒪[K]⸨X⸩ →+* AdicSeries 𝒪[K] where
  toFun := fun
    | x => {
      coeff := x.coeff
      Zero_AtBot' := isPWO_to_ZeroAtBot _ x.isPWO_support'
    }
  map_one' := by
    ext n
    simp [coeff_one]
  map_mul' x y := by
    sorry
  map_zero' := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp

lemma L0_image {y} {a : 𝒪[K]}: L0 ((HahnSeries.single y) a) = (single y) a := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp only [L0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,coeff_single, HahnSeries.coeff_single]
  exact ite_cond_congr rfl

theorem denseRange_L0 : DenseRange (L0 : 𝒪[K]⸨X⸩ →+* AdicSeries 𝒪[K]) := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨j , hj⟩ := NormedAddCommGroup.tendsto_atBot.mp x.2 (ε/2) (half_pos hε)
  refine ⟨⟨fun n => if n > j then x.coeff n else 0, ?_⟩, ?_⟩
  refine Set.IsWF.isPWO (BddBelow.isWF ?_)
  refine bddBelow_def.mpr ⟨j, fun t ht => ?_⟩
  simp at ht
  exact Int.le_of_lt ht.1
  refine  Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hε)
  simp only [dist, gt_iff_lt, AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun l => ?_
  simp only [AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    AdicSeries_norm_mk, L0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases (Decidable.em (l > j)) with t1|t2
  simp[t1]
  exact Std.le_of_lt (half_pos hε)
  simp only [t2, ↓reduceIte]
  simp at t2
  exact Std.le_of_lt (hj l t2)

omit [CompleteSpace K]
theorem norm_eq_of_norm_sub_lt_right {z1 z2 : AdicSeries 𝒪[K]} (h : ‖z1 - z2‖ < ‖z2‖) : ‖z1‖ = ‖z2‖ := by
  have l1 := by exact IsUltrametricDist.norm_add_le_max (z1 - z2) z2
  simp only[max_eq_right_of_lt h, sub_add_cancel] at l1
  have l2 := IsUltrametricDist.norm_add_le_max z1 (z2 - z1)
  simp only [add_sub_cancel, le_sup_iff] at l2
  rcases l2 with j1|j2
  refine le_antisymm l1 j1
  simp only[← norm_neg (z2 - z1), neg_sub] at j2
  exact False.elim ((iff_false_intro (Std.not_lt.mpr j2)).mp h)


theorem norm_eq_of_norm_sub_lt_left {z1 z2 : AdicSeries 𝒪[K]} (h : ‖z1 - z2‖ < ‖z1‖) : ‖z1‖ = ‖z2‖ := by
  rw[dist_neg (z1 - z2), neg_sub] at h
  exact Eq.symm (norm_eq_of_norm_sub_lt_right h)

variable[CompleteSpace K]


theorem has_comp_nil {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) :
    f.HasComp g  := ⟨hg2 , PowerSeries.HasComp_of_constantCoeff_eq_zero hg1⟩



lemma single_comp_norm {g : 𝒪[K]⟦X⟧} (hg : (IsUnit (g : AdicSeries 𝒪[K]))) (n : ℤ) {a}
: single n a ∘ᵃ g = a • ((IsUnit.unit hg) ^ n).1 := by
  have :Decidable (a = 0) := by exact Classical.propDecidable (a = 0)
  rcases (Decidable.em (a = 0)) with j1 | j2
  simp[j1]
  exact zero_comp
  have l1 : a • (PowerSeries.X (R := 𝒪[K])) ^ n.natAbs = (a • (Polynomial.X (R := 𝒪[K]))
  ^ n.natAbs : 𝒪[K][X]):= by
    simp[Polynomial.coe_pow, coe_X]
  have l2: HasComp (single n a) g := by
    refine ⟨hg ,?_ ⟩
    simp only[ToPS_single]
    rcases Decidable.em (n ≥ 0) with j1|j2
    simp[j1]
    rw[l1]
    exact PowerSeries.coe_HasComp (a • X ^ n.natAbs)
    simp[j2]
    exact PowerSeries.zero_HasComp
  simp[comp]
  rcases Decidable.em (n ≥ 0) with j1|j2
  simp only [l2, ↓reduceDIte, ToPS_single, ge_iff_le, j1, ↓reduceIte, l1, PowerSeries.coe_comp_eq_sum_range]
  have : ∑ i ∈ range ((a • (Polynomial.X (R := 𝒪[K])) ^ n.natAbs).natDegree + 1),
    PowerSeries.C ((a • X ^ n.natAbs).coeff i) * g ^ i =  a • g ^ n.natAbs := by
    simp[smul_eq_C_mul a, natDegree_C_mul_X_pow _ _ j2]
    refine PowerSeries.ext fun t => ?_
    simp
  simp only[this]
  have (i : ℕ) : (single n a).coeff (- i - 1) = 0 := by
    simp[coeff_single]
    intro ha
    simp[← ha] at j1
    have : ¬ 1 ≤ - (i : ℤ) := by
      refine Int.not_le.mpr ?_
      refine Int.neg_lt_of_neg_lt ?_
      exact Int.compare_eq_lt.mp rfl
    exact not_neZero.mp fun a ↦ this j1
  simp only[this,zero_smul,tsum_zero, add_zero, map_smul, map_pow ]
  have : ((IsUnit.unit hg) ^ n).1 = g ^ n.natAbs := by
    rw[Int.eq_natAbs_of_nonneg j1]
    exact coeff_inj.mp rfl
  simp[this]
  simp only [l2, ↓reduceDIte, ToPS_single, ge_iff_le, j2, ↓reduceIte, PowerSeries.zero_comp,
   map_zero, zero_add]
  simp at j2
  have :   ∑' (i : ℕ), ((single n) a).coeff (-(i : ℤ)- 1) • ((IsUnit.unit hg) ^ (-(i : ℤ)- 1)).1 =
   ∑ i ∈ {(n + 1).natAbs}, ((single n) a).coeff (-(i : ℤ)- 1) • ((IsUnit.unit hg) ^ (-(i : ℤ)- 1)).1 := by
    refine tsum_eq_sum fun j sh => ?_
    simp at sh
    have : ¬ - (j : ℤ) - 1 = n := by
      by_contra ha
      simp[← ha] at sh
    simp only[coeff_single, this, ↓reduceIte, zero_smul]
  simp only[this, sum_singleton, Int.sub_eq_iff_eq_add.mpr (Eq.symm (Int.eq_neg_natAbs_of_nonpos j2)),
  coeff_single_same]



lemma comp_norm {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧}
: ‖f ∘ᵃ g‖ ≤ ‖f‖ := by
  nth_rw 1 [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun s => ?_
  simp only [AdicSeries_norm_mk]
  rcases Classical.em (f.HasComp g) with j1|j2
  rw[coeff_comp j1]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw[norm_mul, ← mul_one ‖f‖]
  refine mul_le_mul_of_nonneg (AdicSeries_norm_le _ _ _) (PadicField.val_int_le_one _ _)
    (norm_nonneg _) (zero_le_one' ℝ)
  simp[comp, j2]


variable [IsDiscreteValuationRing 𝒪[K]]

noncomputable def Lfun : AdicSeries 𝒪[K] →+*  𝓀[K]⸨X⸩ where
  toFun f := {
    coeff n := Ideal.Quotient.mk _ (f.coeff n)
    isPWO_support' := sorry
  }
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry


lemma Ker_lemma1 (f : AdicSeries 𝒪[K]) : f ∈ RingHom.ker (Lfun (K := K)) ↔ ∀ n : ℤ ,
 f.coeff n ∈ 𝓂[K] := by
  refine ⟨fun h1 => fun n => ?_, fun h2 => ?_⟩
  simp at h1
  have : (Lfun f).coeff n = 0 := by simp[h1]
  exact (IsLocalRing.residue_eq_zero_iff (f.coeff n)).mp this
  simp
  ext n
  simp[Lfun]
  refine (IsLocalRing.residue_eq_zero_iff (f.coeff n)).mpr (h2 n)

lemma Ker_lemma2 (f : AdicSeries 𝒪[K]) : Lfun f ≠ 0 ↔ ‖f‖ = 1 := by
  refine ⟨fun h1 => le_antisymm_iff.mpr ⟨AdicSeries_norm_le_one _ _ ,?_ ⟩, fun h2 => ?_⟩
  have : ∃ n , (Lfun f).coeff n ≠ 0 := by
    refine forall_imp_iff_exists_imp.mp fun t => ?_
    have : Lfun f = 0 := by ext n ; simp[t]
    exact False.elim (h1 this)
  choose n hn using this
  simp[Lfun] at hn
  rw[← ((PadicField.isUnit_iff K).mp ((IsLocalRing.residue_ne_zero_iff_isUnit (f.coeff n)).mp
   hn))]
  exact AdicSeries_norm_le _ _ _
  have : ∃ n , (Lfun f).coeff n ≠ 0 := by
    refine forall_imp_iff_exists_imp.mp fun t => ?_
    simp[Lfun] at t
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have : ‖f‖ ≤ ‖ϖ‖ := by
      simp only [AdicSeries_norm_eq]
      refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
      simp only [AdicSeries_norm_mk]
      rcases Classical.em (x ∈ Function.support f.coeff) with j1 | j2
      have := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible j1 hϖ
      choose u t1 n1 using this
      rw[n1]
      have := (IsLocalRing.residue_eq_zero_iff (f.coeff x)).mp (t x)
      simp at this
      have : u ≥ 1 := by
        by_contra ha
        simp at ha
        simp[ha] at n1
        rw[n1] at this
        exact False.elim (this (Units.isUnit t1))
      have : t1 * ϖ ^ u = (t1 * ϖ ^ (u - 1)) * ϖ := by
        have : u = (u - 1) + 1 := by exact (Nat.sub_eq_iff_eq_add this).mp rfl
        nth_rw 1 [this]
        rw[pow_add]
        simp[mul_assoc]
      rw[this, norm_mul]
      nth_rw 2 [← one_mul ‖ϖ‖]
      refine mul_le_mul (PadicField.val_int_le_one _ _) (Std.IsPreorder.le_refl ‖ϖ‖)
        (norm_nonneg _) (by simp)
      simp at j2
      simp[j2]
    rw[h2] at this
    exact False.elim (hϖ.not_isUnit ((PadicField.isUnit_iff K).mpr
      (le_antisymm_iff.mpr ⟨PadicField.val_int_le_one _ _, this⟩)))
  exact HahnSeries.support_nonempty_iff.mp this

lemma AdicSerieslift (f : AdicSeries 𝒪[K]) (hf : f ≠ 0) :
 ∃ (m : 𝒪[K]) (f' : AdicSeries 𝒪[K]) , f = m • f' ∧ ‖f'‖ = 1 := by
  have (n : f.1.support) : f.coeff n ≠ 0 := by exact n.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have (n : f.1.support):= IsDiscreteValuationRing.eq_unit_mul_pow_irreducible n.2 hϖ
  choose l1 l2 l3 using this
  have (n : ℤ): Decidable (n ∈ Function.support f.coeff) := by
    exact Classical.propDecidable (n ∈ Function.support f.coeff)
  refine ⟨ϖ ^ iInf l1, ⟨⟨fun n => if i : n ∈ f.1.support then ϖ ^ (l1 ⟨n , i⟩ - iInf l1) * l2 ⟨n , i⟩ else 0 , ?_⟩, ⟨?_, ?_⟩⟩⟩
  sorry
  ext n
  refine Subtype.ext_iff.mp ?_
  simp
  rcases Decidable.em (n ∈ Function.support f.coeff) with j1 | j2
  simp[j1, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (ciInf_le' l1 _)]
  rw[mul_comm, l3 ⟨n ,j1⟩]
  simp[j2]
  simp at j2
  exact j2
  apply le_antisymm
  exact AdicSeries_norm_le_one K _
  have : Nonempty f.1.support := by
    by_contra h
    simp at h
    have : f = 0 := by ext n ; simp[h]
    exact False.elim (hf this)
  have : ∃ n : f.1.support , l1 n = iInf l1  :=  by
    refine csInf_mem (Set.range_nonempty fun i ↦ l1 i)
  obtain ⟨k, hk⟩ := this
  refine le_trans ?_ (AdicSeries_norm_le _ k _)
  simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, hk, tsub_self, pow_zero, one_mul]
  simp[(PadicField.isUnit_iff K).mp (Units.isUnit (l2 k))]

instance : NoZeroDivisors (AdicSeries 𝒪[K]) where
  eq_zero_or_eq_zero_of_mul_eq_zero {g1 g2} h12 := by
    by_contra ha
    simp at ha
    obtain ⟨a ,f1, hf1, ht1⟩ :=AdicSeries.AdicSerieslift g1 ha.1
    obtain ⟨b ,f2, hf2, ht2⟩ :=AdicSeries.AdicSerieslift g2 ha.2
    rw[hf1, hf2, smul_mul_smul] at h12
    have : ‖(a * b) • (f1 * f2)‖  = 0 :=  inseparable_zero_iff_norm.mp (congrArg nhds h12)
    rw[AdicSeries_smul] at this
    simp at this
    rcases this with j1 | j2
    rcases j1 with j3 | j4
    simp[j3] at hf1
    exact False.elim (ha.1 hf1)
    simp[j4] at hf2
    exact False.elim (ha.2 hf2)
    have : Lfun (f1 * f2) = 0 := by exact (TwoSidedIdeal.mem_ker Lfun).mp (congrArg (⇑Lfun) j2)
    simp at this
    rcases this with j1 | j2
    exact False.elim (((Ker_lemma2 f1).mpr ht1) j1)
    exact False.elim (((Ker_lemma2 f2).mpr ht2) j2)



lemma single_mul_comp  {x g : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) (y : ℤ) :  L0 ((HahnSeries.single y (1 : 𝒪[K])) * (x : 𝒪[K]⸨X⸩)) ∘ᵃ g
  - ((IsUnit.unit hg2) ^ y).1 * (x ∘ᶠ g : AdicSeries 𝒪[K]) = 0
  := by
  have (x : 𝒪[K]⟦X⟧)(y : ℤ) : L0 ((HahnSeries.single y (1 : 𝒪[K])) * (x : 𝒪[K]⸨X⸩)) = single y 1 *
     (x : AdicSeries 𝒪[K]) := by
    simp[L0_image]
    simp[L0, PowerSeriesEmbadding]
    ext n
    simp only [SetLike.coe_eq_coe]
    rcases Decidable.em (n < 0) with j1|j2
    simp[j1, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain]
    intro x1 hx1 sx
    have : ¬ (x1 : ℤ) < 0 := by exact Int.not_ofNat_neg x1
    rw[sx] at this
    exact Function.notMem_support.mp fun a ↦ this j1
    simp[j2]
    simp at j2
    nth_rw 1 [Int.eq_natAbs_of_nonneg j2, HahnSeries.ofPowerSeries_apply_coeff]
  simp[this]
  rcases Classical.em (y ≥ 0) with j1|j2
  simp only [comp, has_comp_nil hg1 hg2, ↓reduceDIte, ToPS_single_le_zero j1,
    PowerSeries.mul_comp (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1)
        (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1),
    PowerSeriesEmbadding_mul]
  have : (PowerSeriesEmbadding K) (((1 : 𝒪[K]) • PowerSeries.X ^ y.natAbs) ∘ᶠ g) = ((IsUnit.unit hg2) ^ y).1 := by
    have l1 : (1 : 𝒪[K])  • (PowerSeries.X (R := 𝒪[K])) ^ y.natAbs =  (C (1 : 𝒪[K]) * (Polynomial.X (R := 𝒪[K]))
        ^ y.natAbs : 𝒪[K][X]) := by
      simp[Polynomial.coe_pow, coe_X]
    simp only[l1, PowerSeries.coe_comp_eq_sum_range, natDegree_C_mul_X_pow _ (1 : 𝒪[K]) (by simp)]
    simp
    rw[Int.eq_natAbs_of_nonneg j1]
    exact coeff_inj.mp rfl
  rw[this, add_sub_cancel_left]
  have v (i : ℕ) : ((single y) 1 * (PowerSeriesEmbadding K) x).coeff (-i - 1) = 0 := by
    have := coeff_single_mul_add K (r := 1) (a := - i - 1 - y) (b := y) (x := (PowerSeriesEmbadding K) x)
    simp only [sub_add_cancel] at this
    rw[this]
    simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      sub_neg, Order.sub_one_lt_iff, mul_ite, mul_zero, one_mul, ite_eq_left_iff, not_le]
    intro j
    have : ¬ y < - (i : ℤ ) := by
      simp
      refine Int.add_nonneg_iff_neg_le'.mp ?_
      refine Int.add_nonneg ?_ j1
      exact Int.natCast_nonneg i
    omega
  simp[v]
  simp at j2
  have := ToPS_nle_zero_equal j2 x
  simp only [comp, has_comp_nil hg1 hg2, ↓reduceDIte]
  simp[ToPS_equal] at this
  have : x ∘ᶠ g =  (ToPS ((single y) 1 * (PowerSeriesEmbadding K) x) * PowerSeries.X ^ y.natAbs +
    ∑ i ∈ range y.natAbs, (PowerSeries.coeff i) x • PowerSeries.X ^ i) ∘ᶠ g := by
      nth_rw 1 [this]
  simp only[this, PowerSeries.add_comp (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1)
    (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1), map_add, left_distrib, PowerSeries.mul_comp
     (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1) (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1),
     one_X_Pow_comp, map_mul]
  have : (g ^ y.natAbs : 𝒪[K]⟦X⟧) = ((IsUnit.unit hg2) ^ (-y)).1 := by
    simp only [map_pow, ← (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt j2))]
    exact coeff_inj.mp rfl
  rw[this, mul_comm _ ((IsUnit.unit hg2) ^ (-y)).1, ← mul_assoc _ ((IsUnit.unit hg2) ^ (-y)).1 _]
  simp only [ zpow_neg, Units.mul_inv, one_mul, add_sub_add_left_eq_sub]
  rw[PowerSeries.sum_comp, map_sum]
  simp only[X_Pow_comp_equal, PowerSeriesEmbadding_smul K, Finset.mul_sum]
  refine sub_eq_zero_of_eq ?_
  have :  ∑' (i : ℕ), ((single y) 1 * (PowerSeriesEmbadding K) x).coeff (-i - 1) •
  ((IsUnit.unit hg2) ^ (-(i : ℤ) - 1)).1 = ∑ i ∈ range y.natAbs , ((single y) 1 * (PowerSeriesEmbadding K) x).coeff (-i - 1) •
  ((IsUnit.unit hg2) ^ (-(i : ℤ) - 1)).1 := by
    refine tsum_eq_sum fun b hb => ?_
    simp at hb
    have := coeff_single_mul_add K (r := 1) (a := - b - 1 - y) (b := y) (x := (PowerSeriesEmbadding K) x)
    simp only [sub_add_cancel, one_mul] at this
    simp only[this]
    simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      sub_neg, Order.sub_one_lt_iff]
    have : - (b : ℤ) ≤ y := by
      rw[Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt j2)]
      refine Int.neg_le_neg (Int.ofNat_le.mpr hb)
    simp [this]
    intro h
    omega
  nth_rw 1 [this, ← Finset.sum_range_reflect _ y.natAbs]
  refine Finset.sum_congr rfl fun t lt => ?_
  simp only [Algebra.mul_smul_comm]
  have : ((single y) 1 * (PowerSeriesEmbadding K) x).coeff (-((y.natAbs - 1 - t) : ℕ ) - 1) = (PowerSeries.coeff t) x
    := by
    have := coeff_single_mul_add K (r := 1) (a := - ((y.natAbs - 1 - t) : ℕ ) - 1 - y) (b := y) (x := (PowerSeriesEmbadding K) x)
    simp only [sub_add_cancel, one_mul] at this
    rw[this]
    simp at lt
    simp only[Nat.sub_sub]
    have := Int.ofNat_sub (show y.natAbs ≥ (t + 1) by exact Order.add_one_le_iff.mpr lt)
    rw[add_comm 1 t, this, (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt j2))]
    simp only [Nat.cast_add, Nat.cast_one, neg_sub]
    ring_nf
    exact SetLike.coe_eq_coe.mp rfl
  rw[this]
  have : (PowerSeriesEmbadding K) (g ^ t) = ((IsUnit.unit hg2) ^ (t : ℤ)).1 := by
    simp only [map_pow, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw[this, ← Units.val_mul, ← zpow_add]
  have : y + t = (-((y.natAbs - 1 - t) : ℕ ) - 1) :=by
    simp only[Nat.sub_sub]
    have := Int.ofNat_sub (show y.natAbs ≥ (t + 1) by exact Order.add_one_le_iff.mpr (by simpa using lt))
    rw[add_comm 1 t, this, (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt j2))]
    simp
    ring
  rw[this]
  refine fun j a ↦ PowerSeries.HasComp_of_constantCoeff_eq_zero hg1





lemma L0_mul_comp {n1 n2 : 𝒪[K]⸨X⸩} {g : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) :  (L0 n1 * L0 n2) ∘ᵃ g - L0 n1 ∘ᵃ g * L0 n2 ∘ᵃ g = 0
  := by
  rw[← LaurentSeries.single_order_mul_powerSeriesPart n1, ← LaurentSeries.single_order_mul_powerSeriesPart n2,
  ← map_mul]
  have (a b c d : 𝒪[K]⸨X⸩) : a * b * (c * d) = (a * c) * (b * d) := by ring
  simp only[this]
  rw[← map_mul]
  simp only [HahnSeries.single_mul_single, mul_one]
  simp only[sub_eq_zero.mp (single_mul_comp hg1 hg2 _)]
  have (a b c d : AdicSeries 𝒪[K]) : a * b * (c * d) = (a * c) * (b * d) := by ring
  rw[this, zpow_add, Units.val_mul,PowerSeries.mul_comp (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1)
  (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1), PowerSeriesEmbadding_mul, sub_self]


lemma lm {x y x' y': AdicSeries 𝒪[K]}{g : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))){s : ℝ}(hs : s > 0)(hx : ‖x - x'‖ < s)(hy : ‖y - y'‖ < s ) :
  ‖((x * y) ∘ᵃ g - (x' * y') ∘ᵃ g) -(x ∘ᵃ g * y ∘ᵃ g - x' ∘ᵃ g * y' ∘ᵃ g)‖ < s  := by
    rw[sub_eq_add_neg]
    refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw[← dist_neg, ← sub_comp (has_comp_nil hg1 hg2) (has_comp_nil hg1 hg2)]
    simp only [sup_lt_iff]
    have {a b c d :  AdicSeries 𝒪[K]}: a * b - c * d = (a - c) * b  + c * (b - d) := by ring
    refine ⟨Std.lt_of_le_of_lt comp_norm ?_ , ?_⟩
    rw[this]
    refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    simp only [sup_lt_iff]
    refine ⟨Std.lt_of_le_of_lt (norm_mul_le _ _ _) ?_ , Std.lt_of_le_of_lt (norm_mul_le _ _ _) ?_⟩
    rw[← mul_one s]
    refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx (norm_le_one _ _) (norm_nonneg _) (Real.zero_lt_one)
    rw[← one_mul s]
    refine mul_lt_mul_of_nonneg_of_pos' (norm_le_one _ _) hy (norm_nonneg _) (Real.zero_lt_one)
    rw[this]
    refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    simp only [sup_lt_iff]
    refine ⟨Std.lt_of_le_of_lt (norm_mul_le _ _ _) ?_ , Std.lt_of_le_of_lt (norm_mul_le _ _ _) ?_⟩
    rw[← sub_comp (has_comp_nil hg1 hg2) (has_comp_nil hg1 hg2), ← mul_one s]
    refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (Std.lt_of_le_of_lt comp_norm hx)
      (norm_le_one _ _) (norm_nonneg _) (Real.zero_lt_one)
    rw[← sub_comp (has_comp_nil hg1 hg2) (has_comp_nil hg1 hg2), ← one_mul s]
    refine mul_lt_mul_of_nonneg_of_pos' (norm_le_one _ _) (Std.lt_of_le_of_lt comp_norm hy) (norm_nonneg _) (Real.zero_lt_one)

theorem mul_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) :
    (f₁ * f₂) ∘ᵃ g = f₁ ∘ᵃ g * f₂ ∘ᵃ g  :=by
  by_contra ha
  obtain ⟨n1 , hn1⟩ := (denseRange_L0 (K := K)).exists_dist_lt f₁ (norm_sub_pos_iff.mpr ha)
  obtain ⟨n2 , hn2⟩ := (denseRange_L0 (K := K)).exists_dist_lt f₂ (norm_sub_pos_iff.mpr ha)
  simp only[dist_eq_norm] at hn1 hn2
  have f1:= lm hg1 hg2 (norm_sub_pos_iff.mpr ha) hn1 hn2
  rw[sub_sub_sub_comm, L0_mul_comp hg1 hg2] at f1
  simp at f1


lemma CompUnit {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (hf : IsUnit f) (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) : IsUnit (f ∘ᵃ g) := by
  refine IsUnit.of_mul_eq_one (((IsUnit.unit hf)⁻¹.1 ∘ᵃ g)) ?_
  rw[← mul_comp ,IsUnit.mul_val_inv, one_comp]
  exact hg2
  exact hg1
  exact hg2

lemma smul_comp {a : 𝒪[K]} {g : 𝒪[K]⟦X⟧}{f : AdicSeries 𝒪[K]}  (hg1 : PowerSeries.constantCoeff g = 0)
(hg2 : (IsUnit (g : AdicSeries 𝒪[K]))) :
(a • f) ∘ᵃ g = a • (f ∘ᵃ g) := by
  simp only[← single_zero_mul_eq_smul, mul_comp hg1 hg2, single_comp_norm hg2]
  simp only [Algebra_map_equiv, zpow_zero, Units.val_one, mul_one]

lemma single_doublecomp_norm {g1 g2 : 𝒪[K]⟦X⟧} (hg2 : PowerSeries.constantCoeff g2 = 0)
(kg1 : (IsUnit (g1 : AdicSeries 𝒪[K]))) (kg2 : (IsUnit (g2 : AdicSeries 𝒪[K])))
(n : ℤ) {a}:(single n a ∘ᵃ g1) ∘ᵃ g2 = a • ((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ n).1 := by
  rcases le_or_gt 0 n with j1 | j2
  simp[single_comp_norm kg1]
  have l :  ((kg1.unit ^ n).1) =  (g1 ^ n.natAbs : 𝒪[K]⟦X⟧)  := by
    rw[Int.eq_natAbs_of_nonneg j1, map_pow]
    exact coeff_inj.mp rfl
  have :  (((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ n).1) = (g1 ∘ᵃ g2 )^ n.natAbs  := by
    rw[Int.eq_natAbs_of_nonneg j1]
    exact coeff_inj.mp rfl
  rw[l, this,← map_smul, PowerSeries_Comp (has_comp_nil hg2 kg2), PowerSeries_Comp (has_comp_nil hg2 kg2),
  ← map_pow, ← map_smul]
  refine AlgHom.congr_arg (PowerSeriesEmbadding K) ?_
  have (f : 𝒪[K]⟦X⟧): a • f = C a * f := by
    ext n
    simp
  simp[this]
  rw[PowerSeries.mul_comp (PowerSeries.HasComp_of_constantCoeff_eq_zero hg2)
  (PowerSeries.HasComp_of_constantCoeff_eq_zero hg2), PowerSeries.C_comp, PowerSeries.pow_comp
  (PowerSeries.HasComp_of_constantCoeff_eq_zero hg2)]
  simp only[single_comp_norm kg1, smul_comp hg2 kg2]
  have q1 : ((kg1.unit ^ n.natAbs).1) ∘ᵃ g2 =  ((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ n.natAbs).1
   := by
    simp only[Units.val_pow_eq_pow_val, IsUnit.unit_spec, PowerSeries_Comp (has_comp_nil hg2 kg2), ← map_pow]
    refine AlgHom.congr_arg (PowerSeriesEmbadding K) (PowerSeries.pow_comp (PowerSeries.HasComp_of_constantCoeff_eq_zero hg2))
  have q2 :  ((kg1.unit ^ n.natAbs).1) ∘ᵃ g2 * ((kg1.unit ^ n).1) ∘ᵃ g2 = 1 := by
    have : ((kg1.unit ^ n.natAbs).1)= (kg1.unit ^ (n.natAbs : ℤ)).1 := by
      exact Units.val_inj.mpr rfl
    rw[← mul_comp, this, ← Units.val_mul, ← zpow_add, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt j2)]
    simp only [neg_add_cancel, zpow_zero, Units.val_one]
    exact one_comp kg2
    exact hg2
    exact kg2
  have q3 : ((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ n.natAbs).1 * ((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ n).1 = 1 := by
    simp[← Units.val_mul,← zpow_natCast , Int.ofNat_natAbs_of_nonpos (Int.le_of_lt j2)]
  rw[← q1] at q3
  have {a b c : AdicSeries 𝒪[K]} (ha : a * b = 1) (hb : a * c = 1) : b = c := by
    have ja : IsUnit a :=by exact IsUnit.of_mul_eq_one b ha
    have q1 :  b = ja.unit⁻¹.1 :=by
      exact Eq.symm (Units.inv_eq_of_mul_eq_one_right ha)
    have q2 :  c = ja.unit⁻¹.1 :=by
      exact Eq.symm (Units.inv_eq_of_mul_eq_one_right hb)
    simp[q1, q2]
  rw[this q2 q3]


lemma single_mul_doublecomp {x g1 g2 : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g1 = 0)
(hg2 : PowerSeries.constantCoeff g2 = 0) (kg1 : (IsUnit (g1 : AdicSeries 𝒪[K]))) (kg2 : (IsUnit (g2 : AdicSeries 𝒪[K]))) (y : ℤ) :
  (L0 ((HahnSeries.single y (1 : 𝒪[K])) * (x : 𝒪[K]⸨X⸩)) ∘ᵃ g1) ∘ᵃ g2
  - ((IsUnit.unit (CompUnit kg1 hg2 kg2)) ^ y).1 * ((x ∘ᶠ g1) ∘ᶠ g2: AdicSeries 𝒪[K]) = 0
  := by
  have := single_doublecomp_norm hg2 kg1 kg2 (a := 1)
  simp[single_comp_norm kg1] at this
  rw[sub_eq_zero.mp (single_mul_comp hg1 kg1 _), mul_comp hg2 kg2, PowerSeries_Comp (has_comp_nil hg2 kg2),
  this, sub_self]


lemma L0_doublecomp {x : 𝒪[K]⸨X⸩} {g1 g2 : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g1 = 0)
(hg2 : PowerSeries.constantCoeff g2 = 0) (kg1 : (IsUnit (g1 : AdicSeries 𝒪[K])))
(kg2 : (IsUnit (g2 : AdicSeries 𝒪[K]))) :  ((L0 x) ∘ᵃ g1) ∘ᵃ g2 - ((L0 x) ∘ᵃ (g1 ∘ᶠ g2)) = 0
  := by
  have h12 : IsUnit ((PowerSeriesEmbadding K) (g1 ∘ᶠ g2)) := by
    rw[←  PowerSeries_Comp (has_comp_nil hg2 kg2)]
    exact CompUnit kg1 hg2 kg2
  rw[← LaurentSeries.single_order_mul_powerSeriesPart x, sub_eq_zero.mp (single_mul_doublecomp
   hg1 hg2 kg1 kg2 (HahnSeries.order x)), map_mul, mul_comp , L0_image, single_comp_norm h12,
   one_smul]
  have : L0 ((HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) x.powerSeriesPart) = PowerSeriesEmbadding _ x.powerSeriesPart :=by
    ext n
    refine Subtype.ext_iff.mp ?_
    simp only [L0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeriesEmbadding,
      AlgHom.coe_mk]
    exact PowerSeries.coeff_coe x.powerSeriesPart n
  have s {f}: ((PowerSeriesEmbadding K) f).HasComp (g1 ∘ᶠ g2) := by
    refine ⟨?_, ?_⟩
    rw[← PowerSeries_Comp (has_comp_nil hg2 kg2)]
    exact CompUnit kg1 hg2 kg2
    refine PowerSeries.HasComp_of_isNilpotent_constantCoeff ?_
    rw[PowerSeries.constantCoeff_comp hg2, hg1, isNilpotent_iff_eq_zero]
  rw[this,PowerSeries_Comp s, (PowerSeries.comp_assoc (PowerSeries.HasComp_of_constantCoeff_eq_zero hg1)
     (isNilpotent_iff_eq_zero.mpr hg2))]
  have {a b c : AdicSeries 𝒪[K]} (hb : a = b) : a * c - b * c = 0 := by
    simp[hb]
  refine this (Units.val_inj.mpr ?_)
  have {a b : (AdicSeries 𝒪[K])ˣ} (hb : a = b) {n : ℤ} : a ^ n = b ^ n := by
    rw[hb]
  refine this (Eq.symm (IsUnit.unit.congr_simp (Eq.symm (PowerSeries_Comp (has_comp_nil hg2 kg2))) h12))
  rw[PowerSeries.constantCoeff_comp hg2, hg1]
  rw[← PowerSeries_Comp (has_comp_nil hg2 kg2)]
  exact CompUnit kg1 hg2 kg2

lemma doublecomp {x : AdicSeries 𝒪[K]} {g1 g2 : 𝒪[K]⟦X⟧} (hg1 : PowerSeries.constantCoeff g1 = 0)
(hg2 : PowerSeries.constantCoeff g2 = 0) (kg1 : (IsUnit (g1 : AdicSeries 𝒪[K])))
(kg2 : (IsUnit (g2 : AdicSeries 𝒪[K]))) :  (x ∘ᵃ g1) ∘ᵃ g2 = (x ∘ᵃ (g1 ∘ᶠ g2))
  := by
  have lm {x y: AdicSeries 𝒪[K]}{s : ℝ}(hs : s > 0)(hxy : ‖x - y‖ < s) :
  ‖((x ∘ᵃ g1) ∘ᵃ g2 - (x ∘ᵃ (g1 ∘ᶠ g2))) - ((y ∘ᵃ g1) ∘ᵃ g2 - (y ∘ᵃ (g1 ∘ᶠ g2)))‖ < s  := by
    rw[sub_sub_sub_comm, sub_eq_add_neg]
    refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    simp only [neg_sub, sup_lt_iff]
    refine ⟨?_ ,?_ ⟩
    rw[← sub_comp , ← sub_comp]
    refine Std.lt_of_le_of_lt (le_trans comp_norm (le_trans comp_norm (le_refl _))) hxy
    exact has_comp_nil hg1 kg1
    exact has_comp_nil hg1 kg1
    exact has_comp_nil hg2 kg2
    exact has_comp_nil hg2 kg2
    rw[← sub_comp]
    refine Std.lt_of_le_of_lt (le_trans comp_norm (le_refl _)) (mem_ball_iff_norm'.mp hxy)
    refine has_comp_nil ?_ ?_
    rw[PowerSeries.constantCoeff_comp hg2, hg1]
    rw[←  PowerSeries_Comp (has_comp_nil hg2 kg2)]
    exact CompUnit kg1 hg2 kg2
    refine has_comp_nil ?_ ?_
    rw[PowerSeries.constantCoeff_comp hg2, hg1]
    rw[←  PowerSeries_Comp (has_comp_nil hg2 kg2)]
    exact CompUnit kg1 hg2 kg2
  by_contra hs
  obtain ⟨n1 , hn1⟩ := (denseRange_L0 (K := K)).exists_dist_lt x (norm_sub_pos_iff.mpr hs)
  simp only[dist_eq_norm] at hn1
  have f1:= lm (norm_sub_pos_iff.mpr hs) hn1
  rw[L0_doublecomp hg1 hg2 kg1 kg2] at f1
  simp at f1

lemma IsUnit_padic0 {r : ℤ_[p]} (hs : IsUnit r): IsUnit (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) :=by
  have sp : (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩).order = 1 := by
    rw[HahnSeries.order_of_ne]
    refine Set.IsWF.min_eq_of_lt ?_ ?_ (fun t ht sj => ?_)
    simp only[show  (1 : ℤ) = (1 : ℕ)  by exact Int.mem_toNat?.mp rfl]
    simp only [HahnSeries.mem_support, HahnSeries.coeff_sub', Pi.sub_apply,
      HahnSeries.coeff_one,ne_eq , HahnSeries.ofPowerSeries_apply_coeff]
    simp
    exact IsUnit.ne_zero hs
    simp[PowerSeries.coeff_coe] at ht
    by_contra hg
    simp at hg
    rcases (Decidable.em (t < 0)) with k1| k2
    simp[k1] at ht
    simp[ht] at k1
    simp[k2] at ht
    simp at k2
    have : t = 0 := by
      refine Eq.symm ((fun {x y} ↦ Int.eq_iff_le_and_ge.mpr) ⟨(Int.le_of_sub_one_lt k2) ,
      (Int.le_iff_lt_add_one.mpr (Std.lt_of_le_of_ne hg sj))⟩)
    simp[this] at ht
    refine HahnSeries.support_nonempty_iff.mp (Set.nonempty_def.mpr ⟨(1 : ℕ), ?_⟩)
    simp only [HahnSeries.mem_support, HahnSeries.coeff_sub', Pi.sub_apply,
      HahnSeries.coeff_one,HahnSeries.ofPowerSeries_apply_coeff, ne_eq]
    simp
    exact IsUnit.ne_zero hs
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ ?_
  have : (HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r) - 1 ≠ 0 := by
    by_contra s1
    have : (HahnSeries.ofPowerSeries ℤ ↥𝒪[K])  (PowerSeries.binomialSeries (↥𝒪[K]) r) = 1 := by
      calc
      _ = ((HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r) - 1) + 1 := by ring
      _ = 0 + 1 := by rw[s1]
      _ = _  := by simp
    have l : ((HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r)).coeff 1 = 0 := by
      simp[this]
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) ((PowerSeries.binomialSeries (𝒪[K]) r)) 1
    simp at this
    simp[this] at l
    simp[l] at hs
  rw[HahnSeries.leadingCoeff_eq]
  rw[sp]
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.binomialSeries 𝒪[K] r - 1 :𝒪[K]⟦X⟧) 1
  simp_all
  refine (PadicField.isUnit_iff K).mpr ?_
  simp only[PadicField.norm_eq_int, norm_one, mul_one]
  exact PadicInt.isUnit_iff.mp hs
  simp[sp]
  exact AddGroup.isAddUnit 1

lemma IsUnit_padic1 {r : ℤ_[p]} (hs : IsUnit r): IsUnit ((PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) :=by
  have : ((PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) = L0 (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) := by
    ext n
    refine Subtype.ext_iff.mp ?_
    simp[PowerSeriesEmbadding, L0, PowerSeries.coeff_coe]
    rcases (Decidable.em (n < 0)) with k1| k2
    simp[k1]
    by_contra ga
    simp[ga] at k1
    simp[k2]
  rw[this]
  refine IsUnit.map L0 (IsUnit_padic0 p hs)


lemma IsUnit_Hascomp1 {f : AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: f.HasComp (PowerSeries.binomialSeries 𝒪[K] a - 1) := by
  refine ⟨IsUnit_padic1 _ ha ,PowerSeries.has_comp p K a⟩





lemma binomialmul {a b : ℤ_[p]}: (PowerSeries.binomialSeries 𝒪[K] b - 1) ∘ᶠ
 (PowerSeries.binomialSeries 𝒪[K] a - 1) =  (PowerSeries.binomialSeries 𝒪[K] (a * b) - 1) := by
  sorry


lemma IsUnit_padic2 {r : ℤ_[p]} (hr : IsUnit r) {s : ℤ_[p]} (hs : IsUnit ((PowerSeries.binomialSeries 𝒪[K] s - 1 :  𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]))
: IsUnit ((PowerSeries.binomialSeries 𝒪[K] (s * r) - 1 :  𝒪[K]⟦X⟧): AdicSeries 𝒪[K]) :=by
  have : ((PowerSeries.binomialSeries 𝒪[K] (s * r) - 1  :  𝒪[K]⟦X⟧): AdicSeries 𝒪[K]) = ((PowerSeries.binomialSeries
   𝒪[K] s - 1 :  𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] r - 1) := by
    simp only[ PowerSeries_Comp (f := (PowerSeries.binomialSeries 𝒪[K] s - 1)) (IsUnit_Hascomp1 p (K :=  K) hr)]
    rw[binomialmul _ , mul_comm r s]
  rw[this]
  refine CompUnit hs (by simp) (IsUnit_padic1 p hr)


theorem Summable.tsum_pow_mul_one_sub {x : AdicSeries 𝒪[K]} (h : Summable (x ^ ·)) :
   (1 - x) * (∑' (i : ℕ), x ^ i)   = 1 := by
  refine tendsto_nhds_unique (h.hasSum.mul_left (1 - x)).tendsto_sum_nat ?_
  simp [← Finset.mul_sum]
  simp[mul_comm (1 - x) _, geom_sum_mul_neg]
  simpa using (tendsto_const_nhds.sub h.tendsto_atTop_zero)

set_option maxHeartbeats  0
lemma IsUnit_pow_mul {t : ℕ} (ht : t ≥ 1): ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1  : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) *
((single (-((p : ℤ) ^ t)) (1 : 𝒪[K])) * (∑' i : ℕ ,  ((-1) * ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1  - (PowerSeries.X (R := 𝒪[K])) ^ (p ^ t) : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K])
 * (single (-((p : ℤ) ^ t)) (1 : 𝒪[K]))) ^ i)) = 1 := by
  let u :=  ((-1) * ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1  - (PowerSeries.X (R := 𝒪[K])) ^ (p ^ t) : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K])
 * (single (-((p : ℤ) ^ t)) (1 : 𝒪[K])))
  show ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1  : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) *
((single (-((p : ℤ) ^ t)) (1 : 𝒪[K])) * (∑' i : ℕ ,  u ^ i)) = 1
  have : Summable (u ^ ·) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (G := AdicSeries 𝒪[K]) ?_
    rw[Nat.cofinite_eq_atTop]
    refine NormedAddCommGroup.tendsto_atTop.mpr fun s hs => ?_
    have d (m : ℕ): ‖u ^ m‖ ≤ ‖u‖ ^ m := by
      induction' m with j ij
      simp only [pow_zero]
      exact AdicSeries_norm_le_one K 1
      rw[pow_succ, pow_succ]
      refine le_trans (norm_mul_le K (u ^ j) u) (mul_le_mul_of_nonneg_right ij (norm_nonneg u))
    have :‖u‖ < 1 := by
      refine Std.lt_of_le_of_lt (AdicSeries.norm_mul_le _ _ _) ?_
      nth_rw 4 [← mul_one 1]
      refine mul_lt_mul_of_nonneg_of_pos ?_ (AdicSeries_norm_le_one _ _) (norm_nonneg _) (by simp)
      refine Std.lt_of_le_of_lt (AdicSeries.norm_mul_le _ _ _) ?_
      nth_rw 3 [← mul_one 1]
      refine mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (AdicSeries_norm_le_one _ _) ?_ ?_ ?_
      sorry
      sorry
      simp
    obtain ⟨k,hk⟩ :=  exists_pow_lt_of_lt_one hs this
    refine ⟨k , fun n hn => ?_⟩
    simp only [sub_zero]
    refine lt_of_le_of_lt (d _) (lt_of_le_of_lt ?_ hk)
    rw[(Nat.sub_eq_iff_eq_add hn).mp rfl, pow_add]
    nth_rw 2 [← one_mul (‖u‖ ^ k)]
    refine mul_le_mul_of_nonneg ?_ ?_ ?_ ?_
    sorry
    simp
    simp
    simp
  rw[← Summable.tsum_pow_mul_one_sub this, ← mul_assoc]
  have {a b c : AdicSeries 𝒪[K]} (ha : a = b) : a * c = b * c := by rw[ha]
  refine this ?_
  simp[u]
  rw[sub_mul ((PowerSeriesEmbadding K) PowerSeries.X ^ p ^ t) _ _ ,← sub_add 1 _ _]
  simp only [right_eq_add]
  have : (PowerSeriesEmbadding K) PowerSeries.X ^ p ^ t = single (p ^ t) 1 := by
    ext n
    refine Subtype.ext_iff.mp ?_
    simp only [← map_pow]
    simp [PowerSeriesEmbadding, PowerSeries.coeff_X_pow, coeff_single]
    sorry
  simp[this]

lemma IsUnit_pow_t {t : ℕ} (ht : t ≥ 1)  : IsUnit ((PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1
 : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) := by
  refine IsUnit.of_mul_eq_one _ (IsUnit_pow_mul p ht)


lemma IsUnit_padic {r : ℤ_[p]} (hr : r ≠ 0) : IsUnit ((PowerSeries.binomialSeries 𝒪[K] r - 1  : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) := by
  rcases (Or.symm (Decidable.lt_or_eq_of_le (PadicInt.norm_le_one r))) with j1|j2
  have : IsUnit r := by exact PadicInt.isUnit_iff.mpr j1
  exact IsUnit_padic1 p this
  rw[PadicInt.unitCoeff_spec hr, mul_comm]
  have :=  (PadicInt.norm_le_pow_iff_le_valuation r hr 1).mp
    ((PadicInt.norm_le_pow_iff_norm_lt_pow_add_one r (-↑1)).mpr j2)
  refine IsUnit_padic2  _ (Units.isUnit (PadicInt.unitCoeff hr)) (IsUnit_pow_t p (K := K) this)


lemma IsUnit_HasComp {f : (AdicSeries 𝒪[K])} {r : ℤ_[p]} (hr : r ≠ 0) : f.HasComp (PowerSeries.binomialSeries 𝒪[K] r - 1)  := by
  refine ⟨IsUnit_padic p hr ,PowerSeries.has_comp p K r⟩



noncomputable def LMap {r : ℤ_[p]} (hr : r ≠ 0): (AdicSeries 𝒪[K]) →ₐ[𝒪[K]] (AdicSeries 𝒪[K]) where
  toFun f:= f ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] r - 1)
  map_one' := one_comp (IsUnit_padic _ hr)
  map_mul' x y := mul_comp (by simp) (IsUnit_padic p hr)
  map_zero' :=  zero_comp
  map_add' x y := add_comp (IsUnit_HasComp p hr) (IsUnit_HasComp p hr)
  commutes' t := by
    have : (algebraMap (𝒪[K]) (AdicSeries 𝒪[K])) t  =  PowerSeriesEmbadding _ (PowerSeries.C t) := by
      rw[←  (Algebra_map_equiv K)]
      ext n
      refine Subtype.ext_iff.mp ?_
      simp only [AdicSeries.coeff_single, PowerSeriesEmbadding]
      have : n < 0 ∨ ¬ n < 0 := by exact Decidable.em (n < 0)
      rcases this with j1|j2
      simp[j1]
      intro ha
      simp[ha] at j1
      simp[j2, PowerSeries.coeff_C]
    rw[this, AdicSeries.PowerSeries_Comp]
    simp
    exact IsUnit_HasComp p hr

#check AdicSeries.doublecomp

noncomputable def G_action : (ℤ_[p])ˣ  →* ((AdicSeries 𝒪[K]) →ₐ[𝒪[K]] (AdicSeries 𝒪[K])) where
  toFun r := LMap _ (IsUnit.ne_zero (Units.isUnit r))
  map_one' :=by
    simp[LMap]
    have : PowerSeries.binomialSeries (𝒪[K]) (1 : ℤ_[p]) - 1 = PowerSeries.X := by
      simpa using congrArg (fun f : 𝒪[K]⟦X⟧ => f - 1)
        (PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := 𝒪[K]) 1)
    simp[this, Comp_X]
    rfl
  map_mul' x y  := by
    simp [LMap]
    refine AlgHom.ext fun z => ?_
    simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.mul_apply]
    rw[doublecomp, binomialmul]
    simp
    simp
    refine IsUnit_padic p (Ne.symm (NeZero.ne' y.1))
    refine IsUnit_padic p (Ne.symm (NeZero.ne' x.1))
