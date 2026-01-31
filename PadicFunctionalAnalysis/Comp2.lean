import PadicFunctionalAnalysis.TopologicalSpace


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
[Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries

namespace AdicSeries

def ToPS : AdicSeries 𝒪[K] →+ 𝒪[K]⟦X⟧ where
  toFun f := PowerSeries.mk (fun n => f.coeff n)
  map_zero' := by ext n ; simp
  map_add' _ _:= by ext n ; simp

lemma Has_Sum (f : AdicSeries 𝒪[K]): Summable (fun n : ℕ => single (- n - 1) (f.coeff (- n - 1)))
 := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (G := AdicSeries 𝒪[K]) ?_)
  simp only [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
  sorry

lemma Has_Sum' (f : AdicSeries 𝒪[K]): ∑' n : ℕ , single (- n - 1) (f.coeff (- n - 1)) = f - ToPS f
 := by
  sorry

def HasComp  (f : AdicSeries 𝒪[K]) (g : 𝒪[K]⟦X⟧): Prop :=
(IsUnit (g : AdicSeries 𝒪[K])) ∧ (PowerSeries.HasComp (ToPS f) g)


noncomputable def comp (f : AdicSeries 𝒪[K]) (g : 𝒪[K]⟦X⟧)
: AdicSeries 𝒪[K]  :=
  letI: Decidable (f.HasComp g) :=Classical.propDecidable (f.HasComp g)
  if h: (f.HasComp g) then (((ToPS f) ∘ᶠ g : AdicSeries 𝒪[K]) + ∑' i : ℕ , (f.coeff (- i - 1)) •
   ((IsUnit.unit h.1)^ (- (i : ℤ) - 1)).1) else 0

scoped infixr:90 " ∘ᵃ " => AdicSeries.comp

lemma Has_Sum_Comp {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h : f.HasComp g) : Summable
(fun i : ℕ => (f.coeff (- i - 1)) • ((IsUnit.unit h.1)^ (- (i : ℤ) - 1)).1) := sorry


@[simp]
theorem coeff_comp {f : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} {n} (h : f.HasComp g) :
     (f ∘ᵃ g).coeff n =  ∑' (i : ℤ) , (f.coeff i) * (((IsUnit.unit h.1) ^ i).1).coeff n :=by
  simp[AdicSeries.comp,h, ↓reduceDIte, AdicSeries.coeff_Summable_tsum (Has_Sum_Comp h)]
  sorry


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

theorem add_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ + f₂) ∘ᵃ g =f₁ ∘ᵃ g + f₂ ∘ᵃ g  :=by
  simp[comp, h₁ , h₂ , add_HasComp]
  sorry

theorem sub_comp {f₁ f₂ : AdicSeries 𝒪[K]} {g : 𝒪[K]⟦X⟧} (h₁ : f₁.HasComp g) (h₂ : f₂.HasComp g) :
    (f₁ - f₂) ∘ᵃ g =f₁ ∘ᵃ g - f₂ ∘ᵃ g  :=by
  simp[comp, h₁ , h₂ , sub_HasComp]
  sorry


theorem one_hascomp {g : 𝒪[K]⟦X⟧} (sh : IsUnit (g : AdicSeries 𝒪[K]))  :
  (1 : AdicSeries 𝒪[K]).HasComp g  :=by
   refine ⟨sh ,?_ ⟩
   have : ToPS 1 = (1 : 𝒪[K]⟦X⟧):= by sorry
   rw[this]
   exact PowerSeries.one_HasComp

theorem one_comp {g : 𝒪[K]⟦X⟧} (sh : IsUnit (g : AdicSeries 𝒪[K])) :
    1 ∘ᵃ g = 1  :=by
    ext n
    refine Subtype.ext_iff.mp ?_
    simp [coeff_comp ,one_hascomp sh, coeff_one]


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

theorem denseRange_L0 : DenseRange (L0 : 𝒪[K]⸨X⸩ →+* AdicSeries 𝒪[K]) := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  sorry




/-
#check summable_mul_left_iff
lemma varphi_inv {t : ℕ} (ht : t ≥ 1): (PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1 : AdicSeries 𝒪[K]) * (L1 p (K := K) ht).hsum  = 1 := by
  have : (PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t)  - 1 : AdicSeries 𝒪[K]) = (((Polynomial.X (R := 𝒪[K])) ^ (p ^ t) : 𝒪[K][X]) : AdicSeries 𝒪[K]) +
  (((1 + Polynomial.X) ^ (p ^ t) - 1 - (Polynomial.X (R := 𝒪[K])) ^ (p ^ t) : 𝒪[K][X]): AdicSeries 𝒪[K])  := by
    ext n
    have hbinom :
        (PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) : 𝒪[K]⟦X⟧) =
          (1 + PowerSeries.X) ^ (p ^ t) := by
      simpa [Nat.cast_pow] using
        (PowerSeries.binomialSeries_nat (A := 𝒪[K]) (R := ℤ_[p]) (d := p ^ t))
    simp [hbinom, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw[this, add_mul]
  nth_rw 1 [L3, mul_add, L1, SummableFamily.coe_mk]
  simp only [pow_zero, mul_one, zero_add, pow_one,
    one_mul, add_assoc]
  have  l: (((Polynomial.X (R := 𝒪[K])) ^ (p ^ t) : 𝒪[K][X]) : AdicSeries 𝒪[K]) = single (p ^ t) 1 := by
    ext n
    simp [coeff_single, PowerSeriesEmbadding]
    rcases Decidable.em (n < 0) with j1|j2
    simp[j1]
    by_contra ha
    simp[ha] at j1
    have : ¬ (p : ℤ)^ t < 0 :=by simp
    (expose_names; exact Ne.elim (fun a ↦ this j1) this_1)
    simp[j2, PowerSeries.coeff_X_pow]
    refine Eq.symm (ite_cond_congr ?_)
    simp
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    simp[ha]
    have : (p : ℤ)^ t =((p ^ t : ℕ): ℤ) := by exact Eq.symm (Int.natCast_pow p t)
    simp only [← (Int.natCast_pow p t), ← ha]
    refine Int.eq_natAbs_of_nonneg (Int.not_lt.mp j2)
  nth_rw 1 [l]
  simp only [single_mul, add_neg_cancel, mul_one, Algebra_map_equiv, map_one, add_eq_left,
  ← Poly_smul_equiv, AdicSeries.SummableFamily.smul_to_hsum, ← AdicSeries.SummableFamily.hsum_add]
  refine AdicSeries.SummableFamily.hsum_equiv_zero 𝒪[K] _ (SummableFamily.ext_iff.mpr fun a => ?_)
  simp only [SummableFamily.coe_add, Pi.add_apply, SummableFamily.coe_zero, Pi.zero_apply, SummableFamily.smul_to_hi,
  L2, L1]
  simp[Poly_smul_equiv]
  have :  ((1 + (PowerSeriesEmbadding K) PowerSeries.X) ^ p ^ t - 1 - (PowerSeriesEmbadding K) PowerSeries.X ^ p ^ t)
    = ((PowerSeriesEmbadding K) (PowerSeries.binomialSeries (𝒪[K]) ((p : ℤ_[p]) ^ t)) - 1 -   (PowerSeriesEmbadding K) PowerSeries.X ^ p ^ t)
    := by
    rw[← Nat.cast_pow , PowerSeries.binomialSeries_nat]
    simp
  rw[this]
  have : (PowerSeriesEmbadding K) PowerSeries.X ^ p ^ t = single (p ^ t) 1 := by
    simp only [←map_pow]
    ext n
    simp [coeff_single, PowerSeriesEmbadding]
    rcases Decidable.em (n < 0) with j1|j2
    simp[j1]
    by_contra ha
    simp[ha] at j1
    have : ¬ (p : ℤ)^ t < 0 :=by simp
    (expose_names; exact Ne.elim (fun a ↦ this j1) this_1)
    simp[j2, PowerSeries.coeff_X_pow]
    refine Eq.symm (ite_cond_congr ?_)
    simp
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    simp[ha]
    have : (p : ℤ)^ t =((p ^ t : ℕ): ℤ) := by exact Eq.symm (Int.natCast_pow p t)
    simp only [← (Int.natCast_pow p t), ← ha]
    refine Int.eq_natAbs_of_nonneg (Int.not_lt.mp j2)
  rw[this]
  sorry

lemma is_Unit_ppow {t : ℕ} (ht : t ≥ 1):  IsUnit  (PowerSeries.binomialSeries 𝒪[K] ((p : ℤ_[p]) ^ t) - 1 : AdicSeries 𝒪[K]) := by
  refine isUnit_iff_exists.mpr ⟨(L1 p (K := K) ht).hsum , ⟨varphi_inv p ht, by simpa only [mul_comm] using (varphi_inv p (K := K) ht)⟩⟩

lemma is_Unit_def {t : ℕ} (ht : t ≥ 1) :  (IsUnit.unit (is_Unit_ppow p (K := K) ht))⁻¹.1 = (L1 p (K := K) ht).hsum := by
  refine Units.inv_eq_of_mul_eq_one_left ?_
  have : (IsUnit.unit (is_Unit_ppow p (K := K) ht)).1 = (PowerSeries.binomialSeries 𝒪[K]
    ((p : ℤ_[p]) ^ t) - 1 : AdicSeries 𝒪[K]) := by rfl
  simpa only [this , mul_comm] using (varphi_inv p (K := K) ht)


 -/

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

lemma IsUnit_padic1 {r : ℤ_[p]} (hs : IsUnit r): IsUnit ((PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) :=by
  have : ((PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⟦X⟧) : AdicSeries 𝒪[K]) = L0 (PowerSeries.binomialSeries 𝒪[K] r - 1 : 𝒪[K]⸨X⸩) := by
    sorry
  rw[this]
  refine IsUnit.map L0 (IsUnit_padic0 p hs)


lemma IsUnit_Hascomp1 {f : AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: f.HasComp (PowerSeries.binomialSeries 𝒪[K] a - 1) := by
  refine ⟨IsUnit_padic1 _ ha ,PowerSeries.has_comp p K a⟩

lemma IsUnit_norm {f: AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: ‖f ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1)‖ ≤ ‖f‖ := by
  sorry


lemma IsUnit_mul10 {n1: 𝒪[K]⟦X⟧} {a : ℤ_[p]} (ha : IsUnit a) :  (n1 : AdicSeries 𝒪[K]) ∘ᵃ (PowerSeries.binomialSeries (𝒪[K]) a - 1)
= n1 ∘ᶠ (PowerSeries.binomialSeries (𝒪[K]) a - 1) := by sorry

lemma IsUnit_mul11 (y : ℤ) {a : ℤ_[p]} (ha : IsUnit a) :  (single y (1 : 𝒪[K])) ∘ᵃ (PowerSeries.binomialSeries (𝒪[K]) a - 1)
= ((IsUnit.unit (IsUnit_padic1 p ha)) ^ y).1 := by sorry

lemma IsUnit_mul12 {x : 𝒪[K]⟦X⟧} {y : ℤ} {a : ℤ_[p]} (ha : IsUnit a): (single y (1 : 𝒪[K]) * (x : AdicSeries 𝒪[K])) ∘ᵃ
    (PowerSeries.binomialSeries (↥𝒪[K]) a - 1) =  ((IsUnit.unit (IsUnit_padic1 p ha)) ^ y).1 * (x ∘ᶠ
    (PowerSeries.binomialSeries (↥𝒪[K]) a - 1) :  AdicSeries 𝒪[K]) := by
    sorry


lemma IsUnit_mul13 {n1 n2 : 𝒪[K]⸨X⸩} {a : ℤ_[p]} (ha : IsUnit a) :  ((L0 n1 * L0 n2) ∘ᵃ (PowerSeries.binomialSeries (𝒪[K]) a - 1) -
L0 n1 ∘ᵃ (PowerSeries.binomialSeries (↥𝒪[K]) a - 1) * L0 n2 ∘ᵃ (PowerSeries.binomialSeries (𝒪[K]) a - 1)) = 0
  := by
  rw[← map_mul, ← LaurentSeries.single_order_mul_powerSeriesPart (n1*n2)]
  nth_rw 3 [← LaurentSeries.single_order_mul_powerSeriesPart n1,
   ← LaurentSeries.single_order_mul_powerSeriesPart n2]
  have (x : 𝒪[K]⟦X⟧)(y : ℤ) : L0 ((HahnSeries.single y (1 : 𝒪[K])) * (x : 𝒪[K]⸨X⸩)) = single y 1 *
     (x : AdicSeries 𝒪[K]) := by
    simp
    have {a b c d : AdicSeries 𝒪[K]} (ha : a = b)(hb : c = d) : a * c = b * d := by rw[ha , hb]
    refine this ?_ ?_
    sorry
    sorry
  simp only [this, IsUnit_mul12 _ ha]
  sorry


lemma IsUnit_mul1 {f g : AdicSeries 𝒪[K]} {a : ℤ_[p]} (ha : IsUnit a)
: (f * g) ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) =
f ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) * g ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) := by
  by_contra hs
  have lm {x y x' y': AdicSeries 𝒪[K]}{s : ℝ}(hs : s > 0)(hx : ‖x - x'‖ < s)(hy : ‖y - y'‖ < s ) :
  ‖((x * y) ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) - (x' * y') ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1)) -
   (x ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) * y ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) - x' ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1) *
    y' ∘ᵃ (PowerSeries.binomialSeries 𝒪[K] a - 1))‖ < s  := by
    rw[sub_eq_add_neg]
    refine Std.lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw[← dist_neg, ← sub_comp (IsUnit_Hascomp1 p ha) (IsUnit_Hascomp1 p ha)]
    simp only [sup_lt_iff]
    have {a b c d :  AdicSeries 𝒪[K]}: a * b - c * d = (a - c) * b  + c * (b - d) := by ring
    refine ⟨Std.lt_of_le_of_lt (IsUnit_norm _ ha) ?_ , ?_⟩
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
    rw[← sub_comp (IsUnit_Hascomp1 p ha) (IsUnit_Hascomp1 p ha), ← mul_one s]
    refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (Std.lt_of_le_of_lt (IsUnit_norm _ ha) hx)
      (norm_le_one _ _) (norm_nonneg _) (Real.zero_lt_one)
    rw[← sub_comp (IsUnit_Hascomp1 p ha) (IsUnit_Hascomp1 p ha), ← one_mul s]
    refine mul_lt_mul_of_nonneg_of_pos' (norm_le_one _ _) (Std.lt_of_le_of_lt (IsUnit_norm _ ha) hy) (norm_nonneg _) (Real.zero_lt_one)
  obtain ⟨n1 , hn1⟩ := (denseRange_L0 (K := K)).exists_dist_lt f (norm_sub_pos_iff.mpr hs)
  obtain ⟨n2 , hn2⟩ := (denseRange_L0 (K := K)).exists_dist_lt g (norm_sub_pos_iff.mpr hs)
  simp only[NormedAddGroup.dist_eq] at hn1 hn2
  have f1:= lm (norm_sub_pos_iff.mpr hs) hn1 hn2
  rw[sub_sub_sub_comm, IsUnit_mul13 _ ha] at f1
  simp at f1
