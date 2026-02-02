import PadicFunctionalAnalysis.Comp2


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
[Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]


open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries

namespace AdicSeries



noncomputable def varphi :(AdicSeries 𝒪[K])  →ₐ[𝒪[K]]
 (AdicSeries 𝒪[K]) := (LMap p (r := p) (Ne.symm (NeZero.ne' _)))


theorem norm_eq_of_norm_sub_lt_right {z1 z2 : 𝒪[K]} (h : ‖z1 - z2‖ < ‖z2‖) : ‖z1‖ = ‖z2‖ := by
  have l1 := by exact IsUltrametricDist.norm_add_le_max (z1 - z2) z2
  simp only[max_eq_right_of_lt h, sub_add_cancel] at l1
  have l2 := IsUltrametricDist.norm_add_le_max z1 (z2 - z1)
  simp only [add_sub_cancel, le_sup_iff] at l2
  rcases l2 with j1|j2
  refine le_antisymm l1 j1
  simp only[← norm_neg (z2 - z1), neg_sub] at j2
  exact False.elim ((iff_false_intro (Std.not_lt.mpr j2)).mp h)


lemma varphi_norm_le (f : AdicSeries 𝒪[K]) : ‖f‖ = ‖varphi p f‖  := by
  rcases (lt_or_eq_of_le' (norm_nonneg f)) with j1 | j2
  apply le_antisymm
  simp
  have l (s : ℝ) (hs : s > 0) (hg : s ≤ ‖norm_mk K f‖ ) : ∃ a : ℤ  , ‖norm_mk K f a‖ ≥  ‖norm_mk K f‖ - s := by
    by_contra ha
    simp only [ge_iff_le, not_exists, not_le] at ha
    exact (iff_false_intro (Std.not_le.mpr hs)).mp (by simpa using ((BoundedContinuousFunction.norm_le (sub_nonneg_of_le hg)).mpr
      (fun x : ℤ  => Std.le_of_lt (ha x))))
  by_contra ha
  simp at ha
  have {x : ℤ} := by exact Std.lt_of_le_of_lt (BoundedContinuousFunction.norm_coe_le_norm _ x) ha  


  sorry
  simp only[varphi, LMap,AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  exact comp_norm
  sorry
lemma varphi_Injective  :Function.Injective  (varphi p  (K := K)) := by
  refine (injective_iff_map_eq_zero' (varphi p)).mpr fun a  =>  ⟨fun ha => (AdicSeries_norm_eq_zero K).mp  ?_,
   fun ha => (AdicSeries_norm_eq_zero K).mp  ?_⟩
  rw[← AdicSeries_norm_eq,varphi_norm_le p, ha]
  simp only [norm_zero]
  rw[← AdicSeries_norm_eq, ←varphi_norm_le p, ha]
  simp only [norm_zero]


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
  sorry

lemma psi_equiv  {x y : Fin p → AdicSeries 𝒪[K]} {f : AdicSeries 𝒪[K]} (hx : f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (x i) ) (hy :  f = ∑ i :Fin p , PowerSeries.binomialSeries 𝒪[K] (i.1 : ℤ) •
 varphi p (y i) ) : ∀ i , x i = y i := by
  sorry
