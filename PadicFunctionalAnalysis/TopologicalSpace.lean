import PadicFunctionalAnalysis.AdicSeries
import PadicFunctionalAnalysis.AmiceEquiv
import PadicFunctionalAnalysis.ColmezTrans
import PadicFunctionalAnalysis.AdicSummable



variable  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries

namespace AdicSeries

lemma dist_self (x : AdicSeries 𝒪[K]) :  ‖x - x‖ = 0 := by simp
lemma dist_neg (x : AdicSeries 𝒪[K]) :  ‖x‖ = ‖- x‖ := by
  simp
  have : norm_mk K (-x) = - norm_mk K x := by
    simp[norm_mk]
    ext n
    simp
  rw[this]
  exact Eq.symm (norm_neg (norm_mk K x))
lemma dist_comm (x y : AdicSeries 𝒪[K]) :  ‖x - y‖ = ‖y - x‖ := by
  simpa using dist_neg (x - y)
lemma dist_triangle (x y z : AdicSeries 𝒪[K]) :  ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  nth_rw 1 [AdicSeries.AdicSeries_norm_eq]
  refine (BoundedContinuousFunction.norm_le ?_).mpr fun t => ?_
  refine Left.add_nonneg (Metric.nonneg_of_mem_sphere rfl) (Metric.nonneg_of_mem_sphere rfl)
  simp only [AdicSeries.AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      AdicSeries.AdicSeries_norm_mk]
  have := norm_add_le ((x - y).coeff t) ((y - z).coeff t)
  nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
  nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
  simp only [sub_add_sub_cancel] at this
  refine Std.IsPreorder.le_trans _ _ _ this (add_le_add (AdicSeries_norm_le _ _ _) (AdicSeries_norm_le _ _ _))

noncomputable instance : NormedAddCommGroup (AdicSeries 𝒪[K]) where
  dist x y:= ‖x - y‖
  dist_self := dist_self
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  edist x y := ‖x - y‖.toNNReal
  edist_dist _ _ := ENNReal.ofNNReal_toNNReal _
  toUniformSpace := .ofDist (fun x y => ‖x - y‖ ) dist_self dist_comm dist_triangle
  uniformity_dist := rfl
  toBornology := Bornology.ofDist (fun x y => ‖x - y‖ ) dist_comm dist_triangle
  cobounded_sets := rfl
  eq_of_dist_eq_zero {x y} xy := by
    calc
    _ = (x - y) + y := by simp
    _ = 0 + y :=by rw[(AdicSeries_norm_eq_zero _).mp xy]
    _ = _ := by simp
  dist_eq _ _:= rfl



instance : IsUltrametricDist (AdicSeries 𝒪[K]) where
  dist_triangle_max x y z := by
    nth_rw 1 [dist_eq_norm, AdicSeries.AdicSeries_norm_eq]
    refine (BoundedContinuousFunction.norm_le ?_).mpr fun t => ?_
    simp only [le_sup_iff, dist_nonneg, or_self]
    simp only [AdicSeries.AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      AdicSeries.AdicSeries_norm_mk]
    have := IsUltrametricDist.norm_add_le_max ((x - y).coeff t) ((y - z).coeff t)
    nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
    nth_rw 1 [AdicSeries.coeff_sub', Pi.sub_apply] at this
    simp only [sub_add_sub_cancel, le_sup_iff] at this
    simp only[le_sup_iff]
    rcases this with j1 |j2
    have : ‖x.coeff t - z.coeff t‖ ≤ ‖x - y‖ := by
      exact Std.IsPreorder.le_trans _ _ _ j1 (AdicSeries.AdicSeries_norm_le K t (x - y))
    exact Or.symm (Or.inr this)
    have : ‖x.coeff t - z.coeff t‖ ≤ ‖y - z‖ := by
      exact Std.IsPreorder.le_trans _ _ _ j2 (AdicSeries.AdicSeries_norm_le K t _)
    exact Or.inr this

instance : NonarchimedeanAddGroup (AdicSeries 𝒪[K]) := IsUltrametricDist.nonarchimedeanAddGroup



variable[CompleteSpace K]

instance : CauSeq.IsComplete 𝒪[K] norm where
  isComplete {f} := by
    have := f.2
    simp only [IsCauSeq, gt_iff_lt, ge_iff_le] at this
    have : Summable (fun n : ℕ => (f.1 (n + 1) - f.1 n)) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [Nat.cofinite_eq_atTop, NormedAddCommGroup.tendsto_atTop]
      refine fun s hs => ?_
      obtain ⟨m, hm⟩ := f.2 s hs
      refine ⟨m , fun n hn => ?_⟩
      sorry
    use f.1 0 + (∑' n , (f.1 (n + 1) - f.1 n))
    intro s hs
    obtain ⟨m, hm⟩ := f.2 (s/2) (half_pos hs)
    refine ⟨m , fun n hn => ?_⟩
    simp only [CauSeq.sub_apply, CauSeq.const_apply, sub_add_eq_sub_sub, ← (sum_range_sub f.1 n)]
    rw[← norm_neg]
    simp only [neg_sub]
    have  : ∑' (t : ℕ), (f.1 (t + 1) - f.1 t) - (∑ x ∈ range n, (f.1 (x + 1) - f.1 x))
      = ∑' (t : ℕ), (f.1 (t + 1 + n) - f.1 (t + n)) := by
      sorry
    rw[this]
    refine Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hs)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
    sorry

def Coeff_lim (c : CauSeq (AdicSeries 𝒪[K]) norm) (m : ℤ) :  CauSeq 𝒪[K] norm where
  val n := (c.1 n).coeff m
  property := by sorry

def CauSeq_const (c : AdicSeries 𝒪[K])  :  CauSeq (AdicSeries 𝒪[K]) norm  where
  val n := c
  property := by sorry


def Coeff_Zero_AtBot (c : CauSeq (AdicSeries 𝒪[K]) norm) (m : ℤ)
: Tendsto (fun n ↦ (Coeff_lim c n).lim) atBot (nhds 0) := sorry

noncomputable def AdicLim (c : CauSeq (AdicSeries 𝒪[K]) norm) :  AdicSeries 𝒪[K] where
  coeff n := (Coeff_lim c n).lim
  Zero_AtBot' := sorry

lemma AdicLim_coeff (c : CauSeq (AdicSeries 𝒪[K]) norm) {n} : (AdicLim c).coeff n =
(Coeff_lim c n).lim :=rfl

lemma Tendsto_lim (f : CauSeq (AdicSeries 𝒪[K]) norm): Tendsto f.1 atTop
(nhds (AdicLim f)) := by
  refine NormedAddCommGroup.tendsto_atTop.mpr fun s hs => ?_
  obtain ⟨m, hm⟩ := f.2 (s/2) (half_pos hs)
  use m
  intro n hn
  rw[← norm_neg]
  simp only [neg_sub]
  refine Std.lt_of_le_of_lt ?_ (div_two_lt_of_pos hs)
  simp only [AdicSeries_norm_eq]
  refine (BoundedContinuousFunction.norm_le (Std.le_of_lt (half_pos hs))).mpr fun t => ?_
  simp only [AdicSeries_map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    AdicSeries_norm_mk, AdicLim_coeff]
  have : (Coeff_lim f t).lim - (f.1 n).coeff t = ∑' j , (f.1 (n + j + 1) - f.1 (n + j)).coeff t:= by
    refine sub_eq_iff_eq_add.mpr ?_
    refine CauSeq.lim_eq_of_equiv_const fun s' hs' => ⟨m, fun j hj => ?_⟩
    simp only [Coeff_lim, coeff_sub', Pi.sub_apply, CauSeq.sub_apply, CauSeq.const_apply]
    rw[← norm_neg]
    have (a b c : 𝒪[K]) : a + (b - c) = a - (c - b) := by ring
    simp only [neg_sub, add_sub_assoc,this]
    sorry
  rw[this]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  sorry

--NormedAddCommGroup.tendsto_atTop.mpr fun s hs =>
instance : CompleteSpace (AdicSeries 𝒪[K])  := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  refine ⟨AdicLim ⟨u, Metric.cauchySeq_iff'.mp hu⟩,
   Tendsto_lim ⟨u, Metric.cauchySeq_iff'.mp hu⟩⟩

theorem continuous_coeff (d : ℤ) : Continuous (coeff.addMonoidHom (K := 𝒪[K]) d) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr fun s hs =>
   ⟨s ,⟨hs, fun {x} ht => ?_⟩⟩
  sorry


#check Summable.map_tsum
theorem coeff_Summable_tsum {ι : Type*} [AddCommMonoid ι] [TopologicalSpace ι] [T2Space ι]
{f : ι → AdicSeries 𝒪[K]} (hf : Summable f) (n)  :
 (∑' i , f i).coeff n =  ∑' i , (f i).coeff n := by
  simpa[coeff.addMonoidHom] using (Summable.map_tsum hf (coeff.addMonoidHom
  (K := 𝒪[K]) n) (continuous_coeff _))

instance : IsTopologicalSemiring (AdicSeries 𝒪[K]) where
    continuous_mul := by
      -- Submultiplicative norm bound for `AdicSeries`.
      have hmul : ∀ a b : AdicSeries 𝒪[K], ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
        exact fun a b ↦ norm_mul_le K a b
      refine continuous_iff_continuousAt.2 ?_
      intro x
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have hbound :
          ∀ e : AdicSeries 𝒪[K] × AdicSeries 𝒪[K],
            ‖e.1 * e.2 - x.1 * x.2‖ ≤ ‖e.1‖ * ‖e.2 - x.2‖ + ‖e.1 - x.1‖ * ‖x.2‖ := by
        intro e
        calc
          ‖e.1 * e.2 - x.1 * x.2‖ = ‖e.1 * (e.2 - x.2) + (e.1 - x.1) * x.2‖ := by
            ring_nf
          _ ≤ ‖e.1‖ * ‖e.2 - x.2‖ + ‖e.1 - x.1‖ * ‖x.2‖ := by
            exact norm_add_le_of_le (norm_mul_le K _ _) (norm_mul_le K _ _)
      refine squeeze_zero (fun e => norm_nonneg _) hbound ?_
      convert
        ((continuous_fst.tendsto x).norm.mul
              ((continuous_snd.tendsto x).sub tendsto_const_nhds).norm).add
          (((continuous_fst.tendsto x).sub tendsto_const_nhds).norm.mul tendsto_const_nhds)
      simp
    toContinuousAdd :=
      instNonarchimedeanAddGroupSubtypeMemSubringIntegerValueGroupWithZeroValuation.toContinuousAdd

instance : T2Space (AdicSeries 𝒪[K]) := by
  infer_instance

end AdicSeries
