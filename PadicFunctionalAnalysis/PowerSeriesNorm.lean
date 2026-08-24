import PadicFunctionalAnalysis.PadicField
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed


namespace PowerSeriesNorm

open ValuativeRel

open scoped WithZero

open Finset IsUltrametricDist NNReal Filter PowerSeries

open scoped Topology


variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]



noncomputable def norm_mk : 𝒪[K]⟦X⟧ → BoundedContinuousFunction ℕ 𝒪[K] :=
fun a => {
  toFun n:=coeff n a
  map_bounded' := ⟨1,fun x y => by simpa only[NormedAddGroup.dist_eq]
    using PadicField.val_int_le_one K _⟩
}

noncomputable def norm_mk_addMonoidHom :
    𝒪[K]⟦X⟧ →+ BoundedContinuousFunction ℕ 𝒪[K] where
  toFun := norm_mk K
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance : NormedAddCommGroup 𝒪[K]⟦X⟧ :=
  NormedAddCommGroup.induced _ _ (norm_mk_addMonoidHom K) fun s t h => by
    apply PowerSeries.ext
    intro n
    exact DFunLike.congr_fun h n

@[simp]
theorem PowerSeries_norm_mk {n} {s : 𝒪[K]⟦X⟧}: norm_mk _ s n = s.coeff n := by rfl

@[simp]
theorem PowerSeries_zero : norm_mk _ (0 : 𝒪[K]⟦X⟧) = 0 := by rfl

@[simp]
theorem PowerSeries_mk_zero {n}: norm_mk _ (0 : 𝒪[K]⟦X⟧) n = 0 := by rfl

@[simp]
theorem PowerSeries_eq_zero_iff {s}: norm_mk _ s  = (0 : BoundedContinuousFunction ℕ 𝒪[K])
 ↔ s = 0 :=by
  constructor
  intro h1
  ext n
  simp only [← PowerSeries_norm_mk, h1, BoundedContinuousFunction.coe_zero, Pi.ofNat_apply,
    PowerSeries_zero]
  intro hs
  rw[hs]
  simp only [PowerSeries_zero]



@[simp]
theorem PowerSeries_map_add {s t : 𝒪[K]⟦X⟧} :norm_mk _ (s + t) = norm_mk _ s
+ norm_mk _ t:=by rfl

@[simp]
theorem PowerSeries_map_sub {s t : 𝒪[K]⟦X⟧} :norm_mk _ (s - t)  = norm_mk _ s -
norm_mk _ t := BoundedContinuousFunction.ext (congrFun rfl)

@[simp]
theorem PowerSeries_norm_eq (s : 𝒪[K]⟦X⟧) : ‖s‖  = ‖norm_mk _ s‖:=by rfl

@[simp]
theorem PowerSeries_norm_zero : ‖(0: PowerSeries 𝒪[K])‖  =0 :=by
  simp only [PowerSeries_norm_eq, PowerSeries_zero, norm_zero]

@[simp]
theorem PowerSeries_norm_le (n) (f : PowerSeries 𝒪[K]) : ‖f.coeff n‖ ≤ ‖f‖ :=by
  simp only [PowerSeries_norm_eq,←PowerSeries_norm_mk]
  exact BoundedContinuousFunction.norm_coe_le_norm (norm_mk K f) n

@[simp]
theorem PowerSeries_norm_eq_zero  {s : PowerSeries 𝒪[K]} : ‖norm_mk _ s‖ = 0 ↔ s = 0 :=by
 constructor
 intro g
 simpa using (norm_eq_zero.mp g)
 intro g
 rw[g]
 simp only [PowerSeries_zero, norm_zero]


@[simp]
theorem norm_mul_le (a b : PowerSeries 𝒪[K]): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [PowerSeries_norm_eq _ (a * b)]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun s => ?_
  simp only [PowerSeries_norm_mk, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ?_ fun i si => ?_
  refine Left.mul_nonneg ?_ ?_
  exact norm_nonneg (norm_mk K a)
  exact norm_nonneg (norm_mk K b)
  simp only [norm_mul]
  refine mul_le_mul_of_nonneg ?_ ?_ ?_ ?_
  exact PowerSeries_norm_le K i.1 a
  exact PowerSeries_norm_le K i.2 b
  exact norm_nonneg ((coeff i.1) a)
  exact Metric.nonneg_of_mem_sphere rfl
