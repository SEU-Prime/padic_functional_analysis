import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans
import PadicFunctionalAnalysis.AdicSummable

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
[Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries

namespace AdicSeries
-- ∀ d, ∃ N, ∀ n, N ≤ n → (coeff n f) * coeff d (g^n) = 0


def HasComp  (f : AdicSeries 𝒪[K]) (g : (AdicSeries 𝒪[K])ˣ): Prop :=
(∀ n : ℤ , Summable (fun a => f.coeff a * ((g ^ a).1).coeff n) ) ∧
(Tendsto (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n) atBot (nhds 0))


noncomputable def comp (f : AdicSeries 𝒪[K]) (g : (AdicSeries 𝒪[K])ˣ)
: AdicSeries 𝒪[K]  :=
  letI:Decidable (f.HasComp g) :=Classical.propDecidable (f.HasComp g)
  if h:(f.HasComp g) then (mk (fun n ↦ ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n) h.2) else 0

scoped infixr:90 " ∘ᵃ  " => AdicSeries.comp

@[simp]
theorem coeff_comp {f : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ} {n} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff n = ∑' (a : ℤ), f.coeff a * ((g ^ a).1).coeff n :=by
  simp only [AdicSeries.comp,h, ↓reduceDIte]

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


theorem add_HasComp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ}
(h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂).HasComp g := by
  obtain ⟨N1, L1⟩ := h₁
  obtain ⟨N2, L2⟩ := h₂
  refine ⟨fun n => ?_ , ?_⟩
  · simpa [add_mul] using (N1 n).add (N2 n)
  · simpa only[← coeff_add , ← add_mul, ← Summable.tsum_add (N1 _) (N2 _), add_zero] using L1.add L2

theorem add_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : (AdicSeries 𝒪[K])ˣ} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂) ∘ᵃ g =f₁ ∘ᵃ g + f₂ ∘ᵃ g  :=by
    ext n
    simp[comp,h₁,h₂,add_HasComp h₁ h₂,add_mul, (Summable.tsum_add (h₁.1 _) (h₂.1 _))]

theorem one_hascomp {g : (AdicSeries 𝒪[K])ˣ}  :
  (1 : AdicSeries 𝒪[K]).HasComp g  :=by
   refine ⟨fun n => ?_ ,?_ ⟩
   simp[coeff_one]
   sorry
   simp
   sorry

theorem one_comp {g : (AdicSeries 𝒪[K])ˣ}   :
    1 ∘ᵃ g = 1  :=by
    ext n
    simp [coeff_comp one_hascomp, coeff_one]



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


lemma is_Unit_ppow {t : ℕ} (ht : t ≥ 1):  IsUnit  (PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1 : AdicSeries 𝒪[K]) :=
  sorry


lemma IsUnit_padic0 {r : ℤ_[p]} (hs : IsUnit r): IsUnit (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) :=by
  have p : (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩).order = 1 := by
    sorry
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ ?_
  have : (HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r) - 1 ≠ 0 := by sorry
  rw[HahnSeries.leadingCoeff_eq]
  rw[p]
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.binomialSeries 𝒪[K] r - 1 :𝒪[K]⟦X⟧) 1
  simp_all
  refine (PadicField.isUnit_iff K).mpr ?_
  simp only[PadicField.norm_eq_int, norm_one, mul_one]
  exact PadicInt.isUnit_iff.mp hs
  simp[p]
  exact AddGroup.isAddUnit 1

lemma IsUnit_padic1 {r : ℤ_[p]} (hs : IsUnit r): IsUnit (PowerSeries.binomialSeries 𝒪[K] r - 1 : AdicSeries 𝒪[K]) :=by
  have : (PowerSeries.binomialSeries 𝒪[K] r - 1 : AdicSeries 𝒪[K]) = L0 (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) := by
    sorry
  rw[this]
  refine IsUnit.map L0 (IsUnit_padic0 p hs)


lemma IsUnit_Hascomp1 {f : AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: f.HasComp (IsUnit.unit (IsUnit_padic1 p ha)) := by
  refine ⟨fun n => AdicSeries.Summable_of_Z (f.2) ((NormedAddCommGroup.tendsto_atTop.mpr fun s hs => ⟨max 1 (n + 1), fun t ht => ?_⟩)) ,
  ((NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ?_))⟩
  have {n1 : ℤ}(HN1 : n1 ≥ 0): ((IsUnit.unit (IsUnit_padic1 p ha)) ^ n1).1 = (((PowerSeries.binomialSeries 𝒪[K] a - 1 ) ^ n1.natAbs : 𝒪[K]⟦X⟧): AdicSeries 𝒪[K])
   := by
    have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ n1) = (IsUnit.unit ((IsUnit_padic1 p ha).pow n1.natAbs)) := by
      rw[IsUnit.unit_pow (IsUnit_padic1 p (K := K) ha)]
      nth_rw 1 [Int.eq_natAbs_of_nonneg HN1]
      exact rfl
    rw[this]
    simp
  simp at ht
  simp only [this (Int.le_of_lt ht.1), sub_zero, gt_iff_lt]
  simp only[PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
   MonoidHom.coe_mk, OneHom.coe_mk]
  rcases Decidable.em (n < 0) with j1|j2
  simpa[j1] using hs
  simp only [j2, ↓reduceIte]
  have : (PowerSeries.coeff n.natAbs) ((PowerSeries.binomialSeries (𝒪[K]) a - 1) ^ t.natAbs) = 0 := by
    refine PowerSeries.coeff_of_lt_order n.natAbs ?_
    rw[PowerSeries.order_pow]
    have : (PowerSeries.binomialSeries (𝒪[K]) a - 1).order = 1 := by
      refine PowerSeries.order_eq.mpr ⟨fun i hi => ?_ ,fun i hi => ?_⟩
      simp[show i = 1 by simpa using hi]
      refine IsUnit.ne_zero ((IsUnit.mem_submonoid_iff a).mp ha)
      simp[Nat.eq_zero_of_le_zero (by simpa using hi)]
    simp[this]
    refine Int.natAbs_lt_natAbs_of_nonneg_of_lt (by simpa using j2) ht.2
  simpa[this]
  obtain ⟨Q, hq⟩ := NormedAddCommGroup.tendsto_atBot.mp f.2 (s/2) (half_pos hs)
  refine ⟨Q - 1 , fun x hx => ?_⟩
  simp only [sub_zero]
  refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_) (div_two_lt_of_pos hs)
  rcases le_or_gt i Q with j1|j2
  rw[← mul_one (s/2), norm_mul]
  refine mul_le_mul_of_nonneg (Std.le_of_lt (by simpa using (hq i j1))) (PadicField.val_int_le_one K _)
    (norm_nonneg _) (zero_le_one' ℝ)
  have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ i).1.coeff x  = 0 := by
    have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ i).1 =  L0 ((IsUnit.unit ((IsUnit_padic0 p ha))) ^ i).1 := by
      sorry
    rw[this]
    simp[L0]
    sorry
  simp[this]
  exact Std.le_of_lt (half_pos hs)





 /- have {n1 : ℤ}(HN1 : n1 ≥ 0): ((IsUnit.unit (IsUnit_padic1 p ha)) ^ n1).1 = (((PowerSeries.binomialSeries 𝒪[K] a - 1 ) ^ n1.natAbs : 𝒪[K]⟦X⟧): AdicSeries 𝒪[K])
   := by
    have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ n1) = (IsUnit.unit ((IsUnit_padic1 p ha).pow n1.natAbs)) := by
      rw[IsUnit.unit_pow (IsUnit_padic1 p (K := K) ha)]
      nth_rw 1 [Int.eq_natAbs_of_nonneg HN1]
      exact rfl
    rw[this]
    simp
  refine ⟨⟨fun n hn => ⟨n + 1 , fun n1 n2 => ?_⟩,fun s hs h kh => ?_⟩, NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ?_⟩
  simp only [mul_eq_zero]
  refine Or.inr ?_
  rw[this]
  simp only[PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
   MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_left_iff, not_lt, hn, forall_const]
  refine PowerSeries.coeff_of_lt_order n.natAbs ?_
  rw[PowerSeries.order_pow]
  have : (PowerSeries.binomialSeries (𝒪[K]) a - 1).order = 1 := by
    refine PowerSeries.order_eq.mpr ⟨fun i hi => ?_ ,fun i hi => ?_⟩
    simp[show i = 1 by simpa using hi]
    refine IsUnit.ne_zero ((IsUnit.mem_submonoid_iff a).mp ha)
    simp[Nat.eq_zero_of_le_zero (by simpa using hi)]
  simp[this]
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hn n2
  exact Int.le_trans (Int.le_add_one hn) n2
  rw[this]
  simp [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
   MonoidHom.coe_mk, OneHom.coe_mk, hs]
  exact Int.le_of_lt kh
  obtain ⟨Q, hq⟩ := NormedAddCommGroup.tendsto_atBot.mp f.2 (s/2) (half_pos hs)
  refine ⟨Q - 1 , fun x hx => ?_⟩
  simp only [sub_zero]
  refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_) (div_two_lt_of_pos hs)
  rcases le_or_gt i Q with j1|j2
  rw[← mul_one (s/2), norm_mul]
  refine mul_le_mul_of_nonneg (Std.le_of_lt (by simpa using (hq i j1))) (PadicField.val_int_le_one K _)
    (norm_nonneg _) (zero_le_one' ℝ)
  have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ i).1.coeff x  = 0 := by
    have : ((IsUnit.unit (IsUnit_padic1 p (K := K) ha)) ^ i).1 =  L0 ((IsUnit.unit ((IsUnit_padic0 p ha))) ^ i).1 := by
      sorry
    rw[this]
    simp[L0]
    sorry
  simp[this]
  exact Std.le_of_lt (half_pos hs)-/
instance : NonarchimedeanRing 𝒪[K] where
  continuous_add := by
    simpa using (continuous_add : Continuous fun p : 𝒪[K] × 𝒪[K] => p.1 + p.2)
  continuous_mul := by
    simpa using (continuous_mul : Continuous fun p : 𝒪[K] × 𝒪[K] => p.1 * p.2)
  continuous_neg := by
    simpa using (continuous_neg : Continuous fun x : 𝒪[K] => -x)
  is_nonarchimedean := by
    simpa using (NonarchimedeanAddGroup.is_nonarchimedean (G := 𝒪[K]))

#check Summable.tsum_sigma

def AdicSeries_to_PS (f :  AdicSeries 𝒪[K]) : 𝒪[K]⟦X⟧ :=  PowerSeries.mk (fun n => f.coeff n)


noncomputable def Nat_Composition (f :  AdicSeries 𝒪[K]) : SummableFamily 𝒪[K] ℕ where
  toFun
    |  0 => AdicSeries_to_PS f
    |  n + 1 => single (- n) (f.coeff (- n))
  Summable := sorry
  Zero_AtBot' := sorry



lemma IsUnit_mul1 {f g : AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: (f * g) ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha)) = f ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha)) * g ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha))  := by
  ext n
  simp only [comp, IsUnit_Hascomp1 _ ha, ↓reduceDIte, coeff_mul, SetLike.coe_eq_coe]
  have {x y} := tsum_mul_tsum_of_nonarchimedean ((IsUnit_Hascomp1 p (f := f) ha).1 x)
    ((IsUnit_Hascomp1 p (f := g) ha).1 y)
  simp only[tsum_mul_tsum_of_nonarchimedean ((IsUnit_Hascomp1 p (f := f) ha).1 _)
    ((IsUnit_Hascomp1 p (f := g) ha).1 _)]
  rw[Summable.tsum_comm]
  simp only [Set.top_eq_univ, ← Summable.tsum_mul_right _ (Summable_of_addAntidiagonal K _ f.2 g.2)]
  have {b : ℤ × ℤ}: ∑' c : (Set.univ.addAntidiagonal Set.univ n) , f.coeff b.1 *
   (((IsUnit.unit (IsUnit_padic1 p ha))^ b.1).1.coeff c.1.1) *  (g.coeff b.2 *
    (((IsUnit.unit (IsUnit_padic1 p ha))^ b.2).1.coeff c.1.2)) = f.coeff b.1 *  g.coeff b.2
    *  (((IsUnit.unit (IsUnit_padic1 p ha))^ (b.1 + b.2) ).1.coeff n) := by
    let u := IsUnit.unit (IsUnit_padic1 p (K := K) ha)
    have hsum :
        ∑' c : (Set.univ.addAntidiagonal Set.univ n),
            f.coeff b.1 * ((u ^ b.1).1.coeff c.1.1) * (g.coeff b.2 * (u ^ b.2).1.coeff c.1.2)
          = f.coeff b.1 * g.coeff b.2 *
              ∑' c : (Set.univ.addAntidiagonal Set.univ n),
                ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2) := by
      classical
      have hsumm :
          Summable (fun c : (Set.univ.addAntidiagonal Set.univ n) =>
            ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2)) :=
        Summable_of_addAntidiagonal K _ ((u ^ b.1).1).2 ((u ^ b.2).1).2
      calc
        ∑' c : (Set.univ.addAntidiagonal Set.univ n),
            f.coeff b.1 * ((u ^ b.1).1.coeff c.1.1) * (g.coeff b.2 * (u ^ b.2).1.coeff c.1.2)
            =
            ∑' c : (Set.univ.addAntidiagonal Set.univ n),
              (f.coeff b.1 * g.coeff b.2) *
                (((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2)) := by
              refine tsum_congr ?_
              intro c
              simp [mul_assoc, mul_left_comm]
        _ = (f.coeff b.1 * g.coeff b.2) *
              ∑' c : (Set.univ.addAntidiagonal Set.univ n),
                ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2) := by
              simpa using
                (Summable.tsum_mul_left (a := f.coeff b.1 * g.coeff b.2) hsumm)
        _ = f.coeff b.1 * g.coeff b.2 *
              ∑' c : (Set.univ.addAntidiagonal Set.univ n),
                ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2) := by
              simp [mul_assoc]
    have hcoeff :
        ∑' c : (Set.univ.addAntidiagonal Set.univ n),
            ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2)
          = ((u ^ b.1).1 * (u ^ b.2).1).coeff n := by
      simp [coeff_mul]
    have hz :
        (u ^ b.1).1 * (u ^ b.2).1 = (u ^ (b.1 + b.2)).1 := by
      have hz' : (u ^ b.1 * u ^ b.2 : (AdicSeries 𝒪[K])ˣ) = u ^ (b.1 + b.2) := by
        simpa using (zpow_add u b.1 b.2).symm
      simpa using congrArg Units.val hz'
    calc
      ∑' c : (Set.univ.addAntidiagonal Set.univ n),
          f.coeff b.1 * ((u ^ b.1).1.coeff c.1.1) * (g.coeff b.2 * (u ^ b.2).1.coeff c.1.2)
          = f.coeff b.1 * g.coeff b.2 *
              ∑' c : (Set.univ.addAntidiagonal Set.univ n),
                ((u ^ b.1).1.coeff c.1.1) * ((u ^ b.2).1.coeff c.1.2) := hsum
      _ = f.coeff b.1 * g.coeff b.2 * ((u ^ b.1).1 * (u ^ b.2).1).coeff n := by
        sorry
      _ = f.coeff b.1 * g.coeff b.2 * ((u ^ (b.1 + b.2)).1.coeff n) := by
        simp
        sorry
  simp only [this]
  let u := IsUnit.unit (IsUnit_padic1 p (K := K) ha)
  let e : (Σ a : ℤ, Set.univ.addAntidiagonal Set.univ a) ≃ ℤ × ℤ :=
    { toFun := fun s => s.2.1
      invFun := fun b => ⟨b.1 + b.2, ⟨b, by simp⟩⟩
      left_inv := by
        rintro ⟨a, ⟨b, hb⟩⟩
        simp
        simp at hb
        refine ⟨hb,?_ ⟩
        refine (Subtype.heq_iff_coe_eq fun x => ?_).mpr rfl
        simp[hb]
      right_inv := by
        intro b
        rfl }
  have hsum :
      ∑' b : ℤ × ℤ, f.coeff b.1 * g.coeff b.2 * ((u ^ (b.1 + b.2)).1.coeff n)
        = ∑' s : Σ a : ℤ, Set.univ.addAntidiagonal Set.univ a,
            f.coeff s.2.1.1 * g.coeff s.2.1.2 * ((u ^ s.1).1.coeff n) := by
      sorry
      /-classical
      simpa [e] using
        (e.tsum_eq (fun b : ℤ × ℤ =>
          f.coeff b.1 * g.coeff b.2 * ((u ^ (b.1 + b.2)).1.coeff n))).symm-/
  have hsum' :
      ∑' s : Σ a : ℤ, Set.univ.addAntidiagonal Set.univ a,
          f.coeff s.2.1.1 * g.coeff s.2.1.2 * ((u ^ s.1).1.coeff n)
        = ∑' a : ℤ, ∑' c : (Set.univ.addAntidiagonal Set.univ a),
            f.coeff c.1.1 * g.coeff c.1.2 * ((u ^ a).1.coeff n) := by
        sorry
      /-
      simpa using (Summable.tsum_sigma (fun a =>
        Summable.mul_right ((u ^ a).1.coeff n)
          (Summable_of_addAntidiagonal K _ f.2 g.2)))-/
  have hsum'' :
      ∑' a : ℤ, ∑' c : (Set.univ.addAntidiagonal Set.univ a),
          f.coeff c.1.1 * g.coeff c.1.2 * ((u ^ a).1.coeff n)
        = ∑' a : ℤ, (∑' c : (Set.univ.addAntidiagonal Set.univ a),
            f.coeff c.1.1 * g.coeff c.1.2) * ((u ^ a).1.coeff n) := by
      refine tsum_congr ?_
      intro a
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Summable.tsum_mul_right ((u ^ a).1.coeff n)
          (Summable_of_addAntidiagonal K _ f.2 g.2))
  rw[hsum, hsum', hsum'']
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]

  sorry



lemma IsUnit_toUnit1 {f : AdicSeries 𝒪[K]} (hf : IsUnit f) {a : ℤ_[p]} (ha : IsUnit a)
: IsUnit (f ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha))) := by
  refine IsUnit.of_mul_eq_one (((IsUnit.unit hf)⁻¹.1 ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha)))) ?_
  simp[← IsUnit_mul1 p ha, one_comp]

/-lemma L2 {a : ℤ_[p]} (ha : IsUnit a) (f : AdicSeries 𝒪[K]) :
‖f ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha))‖ ≤ ‖f‖ :=
  sorry


noncomputable def SummableFamily.comp1 {a : ℤ_[p]} (ha : IsUnit a) (f : SummableFamily 𝒪[K] ℤ)
: SummableFamily 𝒪[K] ℤ  where
  toFun n := (f n) ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha))
  Summable := sorry
  Zero_AtBot' := by
    sorry



def SummableFamily.self (f : AdicSeries 𝒪[K]) : SummableFamily 𝒪[K] ℤ where
  toFun n := single n (f.coeff n)
  Summable z := by

    sorry
  Zero_AtBot' := sorry

lemma Self.equiv (f : AdicSeries 𝒪[K]) : (SummableFamily.self f).hsum = f :=by
  simp[SummableFamily.self, AdicSeries.SummableFamily.hsum]
  ext g
  simp
  rw[← coeff_single_same g (f.coeff g)]
  refine tsum_eq_single g fun j hj => ?_
  exact coeff_single_of_ne (id (Ne.symm hj))

lemma Comp.equiv1 {a : ℤ_[p]} (ha : IsUnit a) (f : AdicSeries 𝒪[K])
: (SummableFamily.comp1 _ ha (SummableFamily.self f)).hsum
 =  f ∘ᵃ (IsUnit.unit (IsUnit_padic1 p ha)) := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp [comp, SummableFamily.hsum]
  unfold SummableFamily.self SummableFamily.comp1
  simp[SummableFamily.coe_mk,single, comp,IsUnit_Hascomp1 p ha]
  sorry
-/




lemma binomialmul {a : ℤ_[p]} (ha : IsUnit a) (b : ℤ_[p]): (PowerSeries.binomialSeries 𝒪[K] b - 1) ∘ᶠ
 (PowerSeries.binomialSeries 𝒪[K] a - 1) =  (PowerSeries.binomialSeries 𝒪[K] (a * b) - 1) := by sorry
  /-rw [← Compplus.equiv , ← Comp.equiv _ (a * b) _]
  refine AdicSeries.SummableFamily.hsum_equiv _  (SummableFamily.ext fun a1 => ?_)
 simp [SummableFamily.self, SummableFamily.comp, SummableFamily.PS_Smul, mul_comp (has_comp p K _) (has_comp p K _),
  pow_comp (has_comp p K _)]
  refine Or.symm (Or.inr ?_)
  rw[binomialmul]-/

lemma IsUnit_padic2 {r : ℤ_[p]} (hr : IsUnit r) {s : ℤ_[p]} (hs : IsUnit (PowerSeries.binomialSeries 𝒪[K] s - 1 : AdicSeries 𝒪[K]))
: IsUnit (PowerSeries.binomialSeries 𝒪[K] (s * r) - 1 : AdicSeries 𝒪[K]) :=by
  have : (PowerSeries.binomialSeries 𝒪[K] (s * r) - 1 : AdicSeries 𝒪[K]) = (PowerSeries.binomialSeries
   𝒪[K] s - 1 : AdicSeries 𝒪[K]) ∘ᵃ (IsUnit.unit (IsUnit_padic1 p hr)) := by sorry
  rw[this]
  refine IsUnit_toUnit1 p hs hr

lemma IsUnit_padic {r : ℤ_[p]} (hr : r ≠ 0) : IsUnit (PowerSeries.binomialSeries 𝒪[K] r - 1 : AdicSeries 𝒪[K]) := by
  rcases (Or.symm (Decidable.lt_or_eq_of_le (PadicInt.norm_le_one r))) with j1|j2
  have : IsUnit r := by exact PadicInt.isUnit_iff.mpr j1
  have : (PowerSeries.binomialSeries 𝒪[K] r - 1 : AdicSeries 𝒪[K]) = L0 (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) := by
    sorry
  rw[this]
  refine IsUnit.map L0 ?_
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ ?_
  have : (HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r) - 1 ≠ 0 := by sorry
  rw[HahnSeries.leadingCoeff_eq]
  have : (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩).order = 1 := by
    sorry
  rw[this]
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.binomialSeries 𝒪[K] r - 1 :𝒪[K]⟦X⟧) 1
  simp_all
  refine (PadicField.isUnit_iff K).mpr ?_
  simp only[PadicField.norm_eq_int, j1, norm_one, mul_one]
  exact AddGroup.isAddUnit ((HahnSeries.ofPowerSeries ℤ ↥𝒪[K]) (PowerSeries.binomialSeries (↥𝒪[K]) r) - 1).order
  rw[PadicInt.unitCoeff_spec hr, mul_comm]
  have : r.valuation ≥ 1 := by sorry
  refine IsUnit_padic2  _ (Units.isUnit (PadicInt.unitCoeff hr)) (is_Unit_ppow p this)

lemma IsUnit_Hascomp {f : AdicSeries 𝒪[K]} {r : ℤ_[p]} (hr : r ≠ 0) :
  f.HasComp (IsUnit.unit (IsUnit_padic p hr)) := by
  have {n1 : ℤ}(HN1 : n1 ≥ 0): ((IsUnit.unit (IsUnit_padic p hr)) ^ n1).1 = (((PowerSeries.binomialSeries 𝒪[K] r - 1 ) ^ n1.natAbs : 𝒪[K]⟦X⟧): AdicSeries 𝒪[K])
   := by
    have : ((IsUnit.unit (IsUnit_padic p (K := K) hr)) ^ n1) = (IsUnit.unit ((IsUnit_padic p hr).pow n1.natAbs)) := by
      rw[IsUnit.unit_pow (IsUnit_padic p (K := K) hr)]
      nth_rw 1 [Int.eq_natAbs_of_nonneg HN1]
      exact rfl
    rw[this]
    simp
  refine ⟨⟨fun n hn => ⟨ n + 1 , fun n1 n2 => ?_⟩,fun s hs h kh => ?_⟩, ?_⟩
  simp only [mul_eq_zero]
  refine Or.inr ?_
  rw[this]
  simp only[PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
   MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_left_iff, not_lt, hn, forall_const]
  refine PowerSeries.coeff_of_lt_order n.natAbs ?_
  rw[PowerSeries.order_pow]
  have : (PowerSeries.binomialSeries (𝒪[K]) r - 1).order = 1 := by
    refine PowerSeries.order_eq.mpr ⟨fun i hi => ?_ ,fun i hi => ?_⟩
    simp[show i = 1 by simpa using hi, hr]
    simp[Nat.eq_zero_of_le_zero (by simpa using hi)]
  simp[this]
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hn n2
  exact Int.le_trans (Int.le_add_one hn) n2
  rw[this]
  simp [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk,
   MonoidHom.coe_mk, OneHom.coe_mk, hs]
  exact Int.le_of_lt kh
  rcases (Or.symm (Decidable.lt_or_eq_of_le (PadicInt.norm_le_one r))) with j1|j2
  have : IsUnit r := by exact PadicInt.isUnit_iff.mpr j1
  exact (AdicSeries.IsUnit_Hascomp1 p this).2
  refine NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hs
  sorry

/-noncomputable def SummableFamily.comp (a : ℤ_[p]) (f : SummableFamily 𝒪[K] ℤ) :
SummableFamily 𝒪[K] ℤ  where
  toFun n := (f n) ∘ᵃ (IsUnit.unit (IsUnit_padic p a))
  Summable t := sorry
  Zero_AtBot' := sorry


lemma Comp.equiv (a : ℤ_[p])(f : AdicSeries 𝒪[K])
: (SummableFamily.comp p a (SummableFamily.self f)).hsum
 =  f ∘ᵃ (IsUnit.unit (IsUnit_padic p a)) := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp [comp, IsUnit_Hascomp,  SummableFamily.hsum]
  unfold SummableFamily.self SummableFamily.comp
  simp[SummableFamily.coe_mk,single, comp, IsUnit_Hascomp p a]
  sorry

lemma comp_equiv_if_equiv (a : ℤ_[p]) (l k: SummableFamily 𝒪[K] ℤ) (sl : l.hsum = k.hsum) :
(SummableFamily.comp  _ a l).hsum =  (SummableFamily.comp _  a k).hsum :=by
  sorry

lemma Compplus.equiv (a b: ℤ_[p]) (f : AdicSeries 𝒪[K]) : (SummableFamily.comp _ a (SummableFamily.comp _ b (SummableFamily.self f))).hsum
 =  (f ∘ᵃ (IsUnit.unit (IsUnit_padic p b))) ∘ᵃ (IsUnit.unit (IsUnit_padic p a)):= by
  rw[← Comp.equiv  _ a]
  refine comp_equiv_if_equiv p a  _ _ ?_
  simp[Comp.equiv, Self.equiv]


lemma G_action_equiv (a b :ℤ_[p])  {f : AdicSeries 𝒪[K]} :
(f ∘ᵃ (IsUnit.unit (IsUnit_padic p b))) ∘ᵃ (IsUnit.unit (IsUnit_padic p a)) =
  f ∘ᵃ (IsUnit.unit (IsUnit_padic p (a * b))) := by
  rw [← Compplus.equiv , ← Comp.equiv]
  refine AdicSeries.SummableFamily.hsum_equiv 𝒪[K] ℤ (SummableFamily.ext _ _ fun a1 => ?_)
  simp [SummableFamily.self, SummableFamily.comp]

  sorry
-/
lemma G_action_equiv {a b :ℤ_[p]} {f : AdicSeries 𝒪[K]}(ha : a ≠ 0) (hb : b ≠ 0) :
(f ∘ᵃ (IsUnit.unit (IsUnit_padic p hb))) ∘ᵃ (IsUnit.unit (IsUnit_padic p ha)) =
  f ∘ᵃ (IsUnit.unit (IsUnit_padic p ((mul_ne_zero_iff_right hb).mpr ha))) := by
  ext n
  simp[comp , IsUnit_Hascomp p (K := K) ha , IsUnit_Hascomp p (K := K) hb , IsUnit_Hascomp
    p (K := K) ((mul_ne_zero_iff_right hb).mpr ha) ]
  have (m : ℤ): ((IsUnit.unit (IsUnit_padic p (K := K) ((mul_ne_zero_iff_right hb).mpr ha))) ^ m).1.coeff n = ∑' (k : ℤ) ,
   (((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ m).1.coeff k) *
    (((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ k).1.coeff n):= by sorry
  simp[this]
  have (a_1 : ℤ):
     (∑' (k : ℤ), f.coeff k * ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1) *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n =  ∑' (k : ℤ) ,
    f.coeff k * ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1 *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n
     := by
      rw[Summable.tsum_mul_right]
      sorry
  simp only[this]
  have :
  ∑' (a_1 : ℤ) ,∑' (k : ℤ) ,
    f.coeff k * ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1 *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n =
  ∑' (k : ℤ) , ∑' (a_1 : ℤ) ,
    f.coeff k * ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1 *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n
  := by
    refine Summable.tsum_comm ?_
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    sorry
  simp[this]
  have (k : ℤ) :
    ∑' (a_1 : ℤ) ,
    f.coeff k * ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1 *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n =
    f.coeff k * ∑' (a_1 : ℤ) , ((IsUnit.unit (IsUnit_padic p (K := K) hb)) ^ k).1.coeff a_1 *
    ((IsUnit.unit (IsUnit_padic p (K := K) ha)) ^ a_1).1.coeff n := by
      rw[← Summable.tsum_mul_left]
      refine tsum_congr (fun p => by ring_nf)
      sorry
  simp only[this]

noncomputable def LMap {r : ℤ_[p]} (hr : r ≠ 0): (AdicSeries 𝒪[K]) →ₐ[𝒪[K]] (AdicSeries 𝒪[K]) where
  toFun f:= f ∘ᵃ (IsUnit.unit (IsUnit_padic p hr))
  map_one' := one_comp
  map_mul' x y := mul_comp (IsUnit_Hascomp p hr) (IsUnit_Hascomp p hr)
  map_zero' :=  zero_comp
  map_add' x y := add_comp (IsUnit_Hascomp p hr) (IsUnit_Hascomp p hr)
  commutes' := sorry


example {r : (ℤ_[p])ˣ} : IsUnit r.1 := by exact Units.isUnit r

noncomputable def G_action : (ℤ_[p])ˣ  →* ((AdicSeries 𝒪[K]) →ₐ[𝒪[K]] (AdicSeries 𝒪[K])) where
  toFun r := LMap _ (IsUnit.ne_zero (Units.isUnit r))
  map_one' :=by sorry
    /-ext f n
    simp[coeff_comp (IsUnit_Hascomp p _ (IsUnit_padic p _))]
    have {a:ℤ}: ((IsUnit.unit (IsUnit_padic p (1 : ℤ_[p]))) ^ a).1  =(single a (1 : 𝒪[K])) :=by sorry
    simp only [this, coeff_single, mul_ite, mul_one, mul_zero]
    calc
    _= ∑ a ∈ { n } , if n = a then f.coeff a else 0 :=by
      refine tsum_eq_sum (fun a ha => ?_)
      simp at ha
      simp[show  ¬  n= a by exact fun a_1 ↦ ha (id (Eq.symm a_1))]
    _= _ :=sum_ite_eq_of_mem {n} n f.coeff (mem_singleton.mpr rfl)-/
  map_mul' := sorry



noncomputable def varphi :(AdicSeries 𝒪[K])  →ₐ[𝒪[K]]
 (AdicSeries 𝒪[K]) := (LMap p (r := p) (Ne.symm (NeZero.ne' _)))


lemma varphi_norm_le (f : AdicSeries 𝒪[K]) : ‖f‖ = ‖varphi p f‖   := by sorry

lemma varphi_Injective  :Function.Injective  (varphi p  (K := K)) := by
  refine (injective_iff_map_eq_zero' (varphi p)).mpr fun a  =>  ⟨fun ha => (AdicSeries_norm_eq_zero K).mp  ?_,
   fun ha => (AdicSeries_norm_eq_zero K).mp  ?_⟩
  rw[← AdicSeries_norm_eq,varphi_norm_le p, ha]
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]
  rw[← AdicSeries_norm_eq, ←varphi_norm_le p, ha]
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]

#check Subalgebra.map (varphi p (K := K)) ⊤

noncomputable instance : Algebra (Subalgebra.map (varphi p (K := K)) ⊤) (AdicSeries 𝒪[K]) :=by
  exact (Subalgebra.map (varphi p (K := K)) ⊤).toAlgebra

noncomputable instance : Algebra 𝒪[K] (Subalgebra.map (varphi p (K := K)) ⊤)  :=by
  exact (Subalgebra.map (varphi p) ⊤).algebra'



def psi_set : Set (AdicSeries 𝒪[K]) := {i | ∃ x : Fin p ,
  i = PowerSeries.binomialSeries 𝒪[K] (x.1 : ℤ) • (1 : (AdicSeries 𝒪[K]))}

def norm_le_Ideal {a : ℝ} (sa : a > 0): Ideal 𝒪[K] where
  carrier :={ x | ‖x‖ ≤ a }
  add_mem' {b c} hb hc := by
    simp_all only [Set.mem_setOf_eq]
    refine le_trans' (max_le hb hc) (IsUltrametricDist.norm_add_le_max b c)
  zero_mem' := by simp ; exact Std.le_of_lt sa
  smul_mem' c {x} hx:= by
    simp_all only [Set.mem_setOf_eq, smul_eq_mul, norm_mul]
    sorry

def Ideal_quot_map {a : ℝ} (sa : a > 0) : (AdicSeries 𝒪[K]) →+* (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩ where
  toFun  x:= {
    coeff n:= x.coeff n
    isPWO_support' := by
      sorry
  }
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry


noncomputable def ker_equiv {a : ℝ} (sa : a > 0): RingHom.ker (Ideal_quot_map (K := K) sa) =
((norm_le_Ideal (K := K) sa).map (algebraMap _ (AdicSeries 𝒪[K]))) := sorry

def p_pow {a : ℝ} (sa : a > 0): (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩
→ (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩ := fun
  | .mk coeff isPWO_support' => {
    coeff n := if (p: ℤ) ∣ n then (coeff (n/(p: ℤ))) else 0
    isPWO_support' := sorry
  }

noncomputable def p_pow_series {a : ℝ} (sa : a > 0)(x : (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩) :
 HahnSeries.SummableFamily ℤ (𝒪[K] ⧸ (norm_le_Ideal sa))
 ℤ where
  toFun n := HahnSeries.single (p*n) (x.coeff (p * n))
  isPWO_iUnion_support' := sorry
  finite_co_support' g := sorry

lemma p_pow_equiv {a : ℝ} (sa : a > 0)(x : (𝒪[K] ⧸ (norm_le_Ideal sa)) ⸨X⸩) : (p_pow_series p sa x).hsum =
  p_pow (K := K) p sa x :=by sorry

noncomputable def Ideal_quot_map_lift {a : ℝ} (sa : a > 0) : SummableFamily 𝒪[K] ℤ →
 HahnSeries.SummableFamily ℤ (𝒪[K] ⧸ (norm_le_Ideal sa))  ℤ := fun
   | .mk toFun Summable Zero_AtBot' => {
     toFun n := Ideal_quot_map (K := K) sa (toFun n)
     isPWO_iUnion_support' := sorry
     finite_co_support' := sorry
   }
lemma lift_comp {a : ℝ} (sa : a > 0) (x : SummableFamily 𝒪[K] ℤ) :  Ideal_quot_map (K := K) sa (x.hsum) =
  (Ideal_quot_map_lift (K := K) sa x).hsum := by sorry

lemma p_pow_surj {a : ℝ} (sa : a > 0) : Function.Injective  (p_pow (K:=K) p sa) := sorry
lemma p_pow_zero {a : ℝ} (sa : a > 0) : p_pow (K := K) p sa 0 =0 :=by sorry
lemma p_pow_trans{f : AdicSeries 𝒪[K]}(sa : (p : ℝ)^(-1 : ℤ) *‖f‖ > 0): Ideal_quot_map (K := K) sa (varphi p f) = (p_pow (K := K) p sa
  (Ideal_quot_map (K := K) sa f)) := by
  sorry

lemma psi_only {x : Fin p → AdicSeries 𝒪[K]} (hp : ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) = 0) :
  ∀ i , x i = 0 := by
  by_contra sa
  simp at sa
  choose l sl  using sa
  have :=l.2
  have :∃ y : Fin p → AdicSeries 𝒪[K] ,  PowerSeries.binomialSeries 𝒪[K] (p - 1 - l : ℤ) • (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i)) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i) ∧  y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩ = x l :=by
    -- a difficulit step
    sorry
  obtain ⟨y, ⟨hy1, hy2⟩⟩:=this
  have : ‖x l‖ > 0 := by
    by_contra sa
    have : ‖x l‖ > 0 ∨ ‖x l‖ = 0 :=by exact Decidable.lt_or_eq_of_le' (Metric.nonneg_of_mem_sphere rfl)
    rcases this with j1|j2
    exact sa j1
    exact sl ((AdicSeries_norm_eq_zero K).mp j2)
  have l0: ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ > 0 := by simpa[hy2]
  have l1 : (p : ℝ)^(-1 : ℤ) * ‖y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩‖ > 0 :=by
    refine Left.mul_pos ?_ l0
    simp
    exact Nat.pos_of_neZero p
  have j: Ideal_quot_map (K := K) l1 (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (y i)) = 0
   := by rw[← hy1, hp] ; simp
  have : Ideal_quot_map (K := K) l1 (∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
  varphi p (y i)) = ∑ i : Fin p , PowerSeries.binomialSeries (𝒪[K] ⧸ (norm_le_Ideal l1)) (i.1 : ℤ) • (p_pow (K := K) p l1
  (Ideal_quot_map (K := K) l1 (y i))) := by
    simp only [map_sum]
    sorry
  rw[j] at this
  have ln :  (Ideal_quot_map (K := K) l1 (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩)) = 0 := by
    ext s
    have j: ((Ideal_quot_map l1) (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩)).coeff s = (∑ i : Fin p , PowerSeries.binomialSeries (𝒪[K] ⧸ (norm_le_Ideal l1)) (i.1 : ℤ) • (p_pow (K := K) p l1
  (Ideal_quot_map (K := K) l1 (y i)))).coeff (s * p + p - 1) := by
      simp only [HahnSeries.coeff_sum]
      have :  ∑ i : Fin p , ((PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) (i.1 : ℤ)  • p_pow p l1
        ((Ideal_quot_map l1) (y i))).coeff (s * p + p - 1)) = ((PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) ((p - 1 : ℕ): ℤ)  • p_pow p l1
        ((Ideal_quot_map l1) (y ⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩))).coeff (s * p + p - 1)) := by
        refine Fintype.sum_eq_single (⟨p - 1, Nat.sub_one_lt_of_lt l.2⟩ : Fin p) fun ⟨s1,s2⟩ hs => ?_
        simp at hs
        have fb: s1 ≤ p - 2 :=by sorry
        have (f : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩){s : ℤ}: PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s • f =
         (PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩)* f := by
          rfl
        simp only[this, HahnSeries.coeff_mul]
        refine sum_eq_zero fun x hx => ?_
        rcases (Int.lt_or_le x.1 0) with j1 | j2
        rw[PowerSeries.coeff_coe]
        simp[j1]
        rcases (Int.lt_or_le x.1 (s1 + 1)) with j1 | j3
        rw[PowerSeries.coeff_coe]
        simp only [Int.not_lt_of_ge j2, ↓reduceIte, PowerSeries.binomialSeries_coeff]
        have :=(Finset.mem_addAntidiagonal.mp hx).2.2
        have : x.2 = s * p + p - 1 - x.1 := by
          exact Eq.symm ((fun {b a c} ↦ Int.sub_eq_iff_eq_add'.mpr) (id (Eq.symm this)))
        simp[p_pow, this]
        intro hx
        choose l sl using hx
        have w:  p - 1 - x.1 = p*(l - s) := by sorry
        have :  p - 1 - x.1 > 0 :=by sorry
        have w: p - 1 - x.1 ≥ p :=by sorry
        have : ¬ p - 1 - x.1 ≥ p :=by sorry
        exact False.elim (this w)
        rw[PowerSeries.coeff_coe]
        simp only [Int.not_lt_of_ge j2, ↓reduceIte, PowerSeries.binomialSeries_coeff]
        have : Ring.choose (s1 : ℤ) x.1.natAbs = 0 := by
          simpa[Ring.choose_natCast s1 x.1.natAbs] using Nat.choose_eq_zero_iff.mpr (Int.ofNat_lt.mp (by simpa[Int.natAbs_of_nonneg j2]))
        simp[this]
      rw[this]
      have (f : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩){s : ℤ}: PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s • f =
        (PowerSeries.binomialSeries (𝒪[K] ⧸ norm_le_Ideal l1) s : (𝒪[K] ⧸ norm_le_Ideal l1)⸨X⸩)* f := by
        rfl
      simp only[this, HahnSeries.coeff_mul]
      sorry

    -- a difficulit step
    rw[j, ← this]
    simp
  have : (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩) ∈  RingHom.ker (Ideal_quot_map (K := K) l1) := by simpa[RingHom.ker] using ln
  rw[ker_equiv] at this
  have : ‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ ≤ (p : ℝ)^(-1 : ℤ) *‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ :=by
    nth_rw 1 [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
    simp only[norm_mk, BoundedContinuousFunction.coe_mk]
    by_contra sa
    have : ¬ (Ideal_quot_map (K := K) l1 (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)).coeff x = 0 :=by
      by_contra hg
      simp[Ideal_quot_map] at hg
      have : (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩).coeff x  ∈ (norm_le_Ideal l1) := by
          exact (Submodule.Quotient.mk_eq_zero (norm_le_Ideal l1)).mp hg
      simp only [norm_le_Ideal, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq] at this
      exact sa this
    have n:(Ideal_quot_map (K := K) l1 (y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)).coeff x = 0 :=by
      rw[ln] ; simp
    exact this n
  have l: ¬  ‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ ≤ (p : ℝ)^(-1 : ℤ) *‖(y ⟨p - 1,  Nat.sub_one_lt_of_lt l.2⟩)‖ :=by
    simp only [not_le]
    refine (mul_lt_iff_lt_one_left l0).mpr ?_
    sorry
  exact l this

lemma psi_equiv  {x y : Fin p → AdicSeries 𝒪[K]} {f : AdicSeries 𝒪[K]} (hx : f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) ) (hy :  f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (y i) ) : ∀ i , x i = y i := by
  have : ∑ i : Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i - y i) = 0 := by
    simp only [map_sub, smul_sub,sum_sub_distrib , hx.symm , hy.symm , sub_self]
  refine fun i => ?_
  calc
  _ = (x i - y i) + y i := by simp
  _ = 0 + y i := by simp[psi_only p this i]
  _ = _ := by simp



lemma varphi_equiv : varphi p (single (-1) 1) = (L1 p (K := K) (t := 1) (by simp)).hsum := by sorry

lemma psi_exist00 : ∃ z : Fin p → AdicSeries 𝒪[K] , 1  =
 ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := sorry

lemma psi_exist01 : ∃! z : Fin p → AdicSeries 𝒪[K] , 1  =
 ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := sorry


lemma psi_exist1 : single (-1) (1 : 𝒪[K]) = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
varphi p (single (-1) 1) := by
  simp only[← sum_smul, Int.reduceNeg, PowerSeries.binomialSeries_nat]
  have M (a : 𝒪[K]⟦X⟧) (b c : AdicSeries 𝒪[K]) (ha : a ≠ 0 ) (habc  : a • b  =  a • c) :  b = c := by
     have : a • (b - c) = 0 := by simp[smul_sub, habc]
     simp[PowerSeries_Smul] at this
     rcases this with j1 | j2
     sorry
     sorry
  have : (PowerSeries.X) * (∑ i :Fin p , ((1 : 𝒪[K]⟦X⟧) + PowerSeries.X ) ^ i.1) = ((1 : 𝒪[K]⟦X⟧) + PowerSeries.X ) ^ p - 1
    := by sorry
  refine M (PowerSeries.X (R := 𝒪[K])) _ _ PowerSeries.X_ne_zero ?_
  simp[smul_smul, this]
  nth_rw 1 [PowerSeries_Smul]
  have : (PowerSeriesEmbadding K) PowerSeries.X = single 1 1 := by sorry
  simp[this , varphi_equiv]
  simpa[PowerSeries_Smul] using (varphi_inv p (K := K) 1).symm


lemma psi_exist2 : ∃! x : Fin p → AdicSeries 𝒪[K] ,
single (-1) 1 = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) := by
  refine ⟨fun i => single (-1) 1 , ⟨by simpa using psi_exist1 p, fun y hy => ?_ ⟩⟩
  simp only at hy
  refine _root_.funext fun t => (psi_equiv p hy (psi_exist1 p (K := K)) t)

lemma psi_mul  {x y : Fin p → AdicSeries 𝒪[K]} {f g: AdicSeries 𝒪[K]} (hx : f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) ) (hy :  g = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (y i) ): ∃ z : Fin p → AdicSeries 𝒪[K] , f * g  = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) :=by
  sorry

lemma single_psi_mul (n : ℕ)  :∃ z : Fin p → AdicSeries 𝒪[K] , single (- n : ℤ) (1 : 𝒪[K]) =  ∑ i :Fin p ,
 PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (z i) := by
  induction' n with d hd
  simp only [CharP.cast_eq_zero, neg_zero, Algebra_map_equiv, map_one]
  exact psi_exist00 p
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, Int.reduceNeg]
  rw[show single (-1 + -↑d) (1 : 𝒪[K]) = single (-1) 1 * single (-d : ℤ) 1 by simp only [Int.reduceNeg,
    single_mul, mul_one]]
  obtain ⟨m , hm⟩ := hd
  refine psi_mul p (psi_exist1 p) hm




variable[CharZero K]
lemma psi_exsit30 (f : 𝒪[K]⟦X⟧): ∃! x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  obtain ⟨u , ⟨su1, su2⟩⟩ := PowerSeries.psi_exsit p K f
  refine ⟨fun i => u i , ?_⟩
  sorry

lemma psi_exsit31 (f : 𝒪[K]⟦X⟧): ∃! x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  sorry


noncomputable def Composition_psi (f :  AdicSeries 𝒪[K]) (i : Fin p) : SummableFamily 𝒪[K] ℕ where
  toFun
    |  0 => (psi_exsit31 p (AdicSeries_to_PS f)).choose i
    |  n + 1 => f.coeff (- n) • (single_psi_mul p n).choose i
  Summable := sorry
  Zero_AtBot' := sorry




noncomputable def Composition_psi_varphi (f :  AdicSeries 𝒪[K]) (i : Fin p) : SummableFamily 𝒪[K] ℕ where
  toFun
    |  0 => varphi p ((psi_exsit31 p (AdicSeries_to_PS f)).choose i)
    |  n + 1 => varphi p ( f.coeff (- n) • (single_psi_mul p n).choose i)
  Summable := sorry
  Zero_AtBot' := sorry

lemma L4 (f :  AdicSeries 𝒪[K]) (i : Fin p) : varphi p ((Composition_psi p f i).hsum) =
(Composition_psi_varphi p f i).hsum := by
  rw[L3, L3 (Composition_psi_varphi p f i) , Composition_psi_varphi , Composition_psi]
  simp[L2]
  ext n
  simp only [varphi, LMap, comp, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, SummableFamily.coeff_hsum,
    SummableFamily.coe_mk, coeff_smul, smul_eq_mul, smul_dite, smul_zero, SetLike.coe_eq_coe]
  simp only[IsUnit_Hascomp p (r := p) (K := K) (Ne.symm (NeZero.ne' _)), ↓reduceDIte,  coeff_smul,
    smul_eq_mul]
  sorry


lemma psi_exsit_0 (f : AdicSeries 𝒪[K]): ∃ x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  refine ⟨fun i => (Composition_psi p f i).hsum , ?_⟩
  simp only[L4]
  have  (i : ℕ) (f : AdicSeries 𝒪[K]): PowerSeries.binomialSeries 𝒪[K] (i : ℤ) • f =
    ((1 : 𝒪[K][X]) + Polynomial.X) ^ i • f  := sorry
  simp only [this, AdicSeries.SummableFamily.smul_to_hsum, ← AdicSeries.SummableFamily.hsum_sum]
  nth_rw 1 [ ← L5 f]
  refine AdicSeries.SummableFamily.hsum_equiv _ _ ?_
  sorry


lemma psi_exsit (f : AdicSeries 𝒪[K]): ∃! x : Fin p → AdicSeries 𝒪[K] ,
f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) • varphi p (x i) :=by
  sorry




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
      sorry
    simp[← (l2 _ this)]

lemma varphi_is_inverse  : (psi p (K:=K)) ∘ (varphi p (K:=K))  = id :=by
  refine Eq.symm (funext fun f => ?_)
  simp[id_eq, psi]
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (varphi p f))
  have : (varphi p f) =∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
   varphi p (if i = 0 then f else 0) :=by sorry
  simp[← (l1 _ this)]
/-  apply?
lemma action_equiv (a : ℤ_[p]) :   G_action a  ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.G_action p (E := E) a)  :=by
  ext f s
  simp[G_action, AdicSeries.BoundedSeriesEmbadding, PowerSeries.G_action, AdicSeries.comp,
  PowerSeries.comp, IsUnit_Hascomp _, PowerSeries.has_comp' _ _]
  sorry


variable [CharZero E]
lemma psi_equiv  :   (psi (E:=E)) ∘ AdicSeries.BoundedSeriesEmbadding (E:=E) =
 AdicSeries.BoundedSeriesEmbadding (E:=E) ∘  (PowerSeries.psi p (E := E))  :=by
  sorry

lemma X_inverse_is_stab : (psi) (single (-1) (1 : E)) = single (-1) (1 : E) :=by
  have : (single (-1) (1 : E)) = ∑ i :Fin p , AdicSeries.binomialSeries p E i.1 • varphi (single (-1) (1 : E))
  :=by
    sorry
  obtain ⟨h1,l1⟩ :=Exists.choose_spec (psi_exsit p (single (-1) (1 : E)))
  simp[psi, ← (l1 _ this)]




/-lemma bounded_pow (i : ℕ):∃ C, ∀ X Y , dist (coeff X (1 + (X:E⟦X⟧))^i) (coeff Y (1 + (X:E⟦X⟧))^i) ≤ C :=by sorry-/
-/
