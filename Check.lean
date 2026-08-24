import PadicFunctionalAnalysis.AmiceEquiv

open Finset Function Filter PowerSeries LaurentSeries ValuativeRel
noncomputable section
namespace PowerSeries

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
  [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K]
  [CharZero K] [CompleteSpace K]

lemma test_m1 (f : D(ℤ_[p], 𝒪[K])) (i : Fin p) :
    (PadicInt.Amice_Transform p K) ((PadicInt.Add_action p i) f) =
      binomialSeries 𝒪[K] (i.1 : ℤ) • ((PadicInt.Amice_Transform p K) f) := by
  change PowerSeries.mk (PadicInt.Amice_iso ((PadicInt.Add_action p i) f)) =
    binomialSeries 𝒪[K] (i.1 : ℤ) • PowerSeries.mk (PadicInt.Amice_iso f)
  rw [smul_eq_mul]
  ext n
  simp only [PowerSeries.coeff_mk, PadicInt.Amice_iso, LinearEquiv.coe_mk,
    PadicInt.Add_action, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, PowerSeries.coeff_mul, PowerSeries.binomialSeries_coeff,
    show ∀ (g : BoundedContinuousFunction ℕ 𝒪[K]) (m : ℕ), g m = g.1.1 m by
      exact fun _ _ => rfl]
  norm_cast
  rw [show (∑ q ∈ antidiagonal n,
      Ring.choose (i.1 : ℤ) q.1 • (1 : 𝒪[K]) *
        f (mahler (p := p) q.2 • (1 : C(ℤ_[p], 𝒪[K]))) ) =
      f (∑ q ∈ antidiagonal n,
        (Ring.choose (i.1 : ℤ) q.1 • (1 : 𝒪[K])) •
          (mahler (p := p) q.2 • (1 : C(ℤ_[p], 𝒪[K])))) by
    rw [map_sum]
    refine sum_congr rfl fun q hq => ?_
    simpa only [smul_eq_mul] using
      (map_smul f (Ring.choose (i.1 : ℤ) q.1 • (1 : 𝒪[K]))
        (mahler (p := p) q.2 • (1 : C(ℤ_[p], 𝒪[K])))).symm]
  refine DFunLike.congr rfl (ContinuousMap.ext fun x => ?_)
  simp only [ContinuousMap.comp_apply, mahler, ContinuousMap.coe_smul,
    Pi.smul_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
    Finset.sum_apply]
  change Ring.choose (x + (i.1 : ℤ_[p])) n • (1 : 𝒪[K]) =
    ∑ q ∈ antidiagonal n,
      (Ring.choose (i.1 : ℤ) q.1 • (1 : 𝒪[K])) *
        (Ring.choose x q.2 • (1 : 𝒪[K]))
  rw [show x + (i.1 : ℤ_[p]) = (i.1 : ℤ_[p]) + x by ac_rfl]
  rw [Ring.add_choose_eq n (Commute.all (i.1 : ℤ_[p]) x)]
  simp only [Finset.sum_smul]
  refine sum_congr rfl fun q hq => ?_
  have hchoose : Ring.choose (i.1 : ℤ_[p]) q.1 =
      (Ring.choose (i.1 : ℤ) q.1 : ℤ_[p]) := by
    exact (Ring.map_choose (Int.castRingHom ℤ_[p]) (i.1 : ℤ) q.1).symm
  rw [hchoose]
  simp [mul_comm, mul_smul]

end PowerSeries
