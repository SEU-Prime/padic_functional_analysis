/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang, Hanliu Jiang
-/
import PadicFunctionalAnalysis.PadicMeasure
import PadicFunctionalAnalysis.PowerSeriesNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Amice Transform of p-adic measure

## References

* [P. Colmez, *Fonctions d'une variable p-adique*][colmez2010]

## Tags

Bojanic
-/

set_option maxHeartbeats 0

open Finset IsUltrametricDist NNReal Filter PowerSeries ValuativeRel
open scoped fwdDiff ZeroAtInfty Topology

/-! `mathlib` has no bundled algebra equivalence that also records preservation of a norm. -/

/-- An algebra equivalence that preserves the norm. -/
structure IsometricAlgEquiv (R A B : Type*) [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [Norm A] [Norm B] extends A ≃ₐ[R] B where
  norm_map' : ∀ x, ‖toAlgEquiv x‖ = ‖x‖

namespace IsometricAlgEquiv

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
variable [Algebra R A] [Algebra R B] [Norm A] [Norm B]

instance : EquivLike (IsometricAlgEquiv R A B) A B where
  coe e := e.toAlgEquiv
  inv e := e.toAlgEquiv.invFun
  left_inv e := e.toAlgEquiv.left_inv
  right_inv e := e.toAlgEquiv.right_inv
  coe_injective' f g h₁ h₂ := by
    cases f
    cases g
    congr
    exact AlgEquiv.ext (congrFun h₁)

instance : AlgEquivClass (IsometricAlgEquiv R A B) R A B where
  map_add e := e.toAlgEquiv.map_add'
  map_mul e := e.toAlgEquiv.map_mul'
  commutes e := e.toAlgEquiv.commutes'

instance : CoeOut (IsometricAlgEquiv R A B) (A ≃ₐ[R] B) := ⟨toAlgEquiv⟩

@[simp]
theorem norm_map (e : IsometricAlgEquiv R A B) (x : A) : ‖e x‖ = ‖x‖ :=
  e.norm_map' x

/-- The inverse of an isometric algebra equivalence. -/
@[symm]
def symm (e : IsometricAlgEquiv R A B) : IsometricAlgEquiv R B A where
  toAlgEquiv := e.toAlgEquiv.symm
  norm_map' y := by
    simpa using (e.norm_map' (e.toAlgEquiv.symm y)).symm

@[simp]
theorem norm_symm_apply (e : IsometricAlgEquiv R A B) (y : B) : ‖e.symm y‖ = ‖y‖ :=
  e.symm.norm_map y

@[simp]
theorem apply_symm_apply (e : IsometricAlgEquiv R A B) (y : B) : e (e.symm y) = y :=
  e.toAlgEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (e : IsometricAlgEquiv R A B) (x : A) : e.symm (e x) = x :=
  e.toAlgEquiv.symm_apply_apply x

end IsometricAlgEquiv

variable {p : ℕ} [hp : Fact p.Prime]{ E :Type*}
variable [NormedCommRing E]

namespace PadicInt

section Amice1
lemma fwdDiff_sub (x:ℤ_[p]) (n:ℕ):
 ∀ a b : ℤ_[p] → E , Δ_[1] ^[n] (a - b) x = Δ_[1] ^[n] a x- Δ_[1] ^[n] b x := by
  revert x
  induction n with
  | zero => simp
  | succ n ih =>
      intro x a b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply]
      rw [show Δ_[1] (a - b) = Δ_[1] a - Δ_[1] b by
        ext y
        simp only [fwdDiff, Pi.sub_apply]
        abel]
      exact ih x (Δ_[1] a) (Δ_[1] b)

variable [IsUltrametricDist E][CompleteSpace E][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]

lemma mahler_vector (b n_1 : ℕ) : ((mahlerEquiv (p:=p) E) (mahler (p:=p) b • 1)) n_1 =
if n_1 = b then 1 else 0 :=by
  let qo:C₀(ℕ, E):=⟨⟨(fun n_1=>if n_1 = b then (1 : E) else 0)
  ,continuous_of_discreteTopology⟩,by simpa[cocompact_eq_atTop,Metric.tendsto_atTop]
   using (fun s hs => ⟨b + 1 , fun n sd => by simpa[Nat.ne_of_lt' sd] using hs ⟩)⟩
  have:((mahlerEquiv (p:=p) E)).symm qo = (mahler (p:=p) b • 1) :=by
    simp only [LinearIsometryEquiv.symm, mahlerEquiv, mahlerSeries, mahlerTerm,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, show  ∑' (n : ℕ), mahler (p:=p) n • (ContinuousMap.const (α := ℤ_[p]) (qo n)) =
    ∑ (n ∈ {b}), mahler (p:=p) n • (ContinuousMap.const (α := ℤ_[p]) (qo n)) by
      refine tsum_eq_sum fun n hn => ?_
      have hnb : n ≠ b := by simpa using hn
      simp [qo, hnb]]
    simp only [ContinuousMap.const, ZeroAtInftyContinuousMap.coe_mk, sum_singleton, ↓reduceIte, qo]
    rfl
  simp[← this,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma mahler_sum (s:C(ℤ_[p],E))(f: D(ℤ_[p],E))
 :∑' (n : ℕ), (f (mahler (p:=p) n • 1 ))*( Δ_[1] ^[n] (⇑s) 0) = f s :=by
   have:=(PadicInt.hasSum_mahler s).tsum_eq
   rw[congrArg (⇑f) (id (Eq.symm this)),
      ContinuousLinearMap.map_tsum f (HasSum.summable (PadicInt.hasSum_mahler s))]
   refine tsum_congr fun n =>?_
   simp only[mahlerTerm,mul_comm (f _),←smul_eq_mul,← map_smul]
   refine DFunLike.congr rfl (ContinuousMap.ext fun g => by simp)

variable [NormMulClass E]

lemma Inv_Summable (b: (BoundedContinuousFunction ℕ E))(f : C(ℤ_[p], E)):HasSum
  (fun n => (b n)*(Δ_[1] ^[n] (⇑f) 0)) (∑' (n : ℕ ) , (b n)*(Δ_[1] ^[n] (⇑f) 0)):=by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [Nat.cofinite_eq_atTop,Metric.tendsto_atTop]
  refine fun q qe => ?_
  have m:=Metric.tendsto_atTop.mp (PadicInt.fwdDiff_tendsto_zero f)
  simp only [gt_iff_lt, ge_iff_le, dist_zero_right] at m
  rcases (eq_or_lt_of_le' (norm_nonneg b)) with l1|l2
  refine ⟨0,fun s hs => by simpa [norm_eq_zero.mp l1] using qe⟩
  choose N sN using (m (q/‖b‖) ((div_pos_iff_of_pos_right l2).mpr qe))
  refine ⟨N,fun s hs => ?_⟩
  rw[← (mul_div_cancel₀ (b:=‖b‖) q (Ne.symm (ne_of_lt l2)))]
  simpa using mul_lt_mul_of_nonneg_of_pos' ( BoundedContinuousFunction.norm_coe_le_norm b s) (sN s hs)
   (norm_nonneg (Δ_[1] ^[s] (⇑f) 0)) (l2)

noncomputable def Amice_Inv (b: (BoundedContinuousFunction ℕ E)) : D(ℤ_[p],E) where
  toFun f:=∑'(n:ℕ ),(b n)*(Δ_[1] ^[n] (⇑f) 0)
  map_add' x y:= by simpa [LeftDistribClass.left_distrib]
  using Summable.tsum_add (HasSum.summable (Inv_Summable b x)) (HasSum.summable (Inv_Summable b y))
  map_smul' x u:= by simpa [← mul_assoc (b _) x _ ,mul_comm  (b _) x ]
  using HasSum.tsum_eq (by simpa only [mul_assoc x (b _) _]
  using (HasSum.mul_left x (Inv_Summable b u)))
  cont :=by
    refine continuous_iff_continuousAt.mpr fun g => (NormedAddCommGroup.tendsto_nhds_nhds.mpr fun
     s es => ?_)
    rcases (eq_or_lt_of_le' (norm_nonneg b)) with l1|l2
    refine ⟨1,⟨Real.zero_lt_one,fun x hx => by simpa[norm_eq_zero.mp l1] using es⟩⟩
    refine ⟨(s/(2*‖b‖)),⟨((div_pos_iff_of_pos_right ((mul_pos_iff_of_pos_left zero_lt_two).mpr l2)).mpr es)
    ,fun x hx => ?_⟩⟩
    simp only[← (Summable.tsum_sub (HasSum.summable (Inv_Summable  b _)) (HasSum.summable (Inv_Summable  b _)))]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (le_of_lt  (_root_.div_pos es (zero_lt_two))) fun i => ?_) ( div_two_lt_of_pos es)
    rw[←(mul_sub_left_distrib ),norm_mul,←(mul_div_cancel₀ s (Ne.symm (ne_of_lt l2))),mul_div_assoc]
    refine mul_le_mul_of_nonneg ( BoundedContinuousFunction.norm_coe_le_norm b _) ?_ (norm_nonneg (b i))
          (le_of_lt (by simpa[←(div_mul_eq_div_div_swap s 2 ‖b‖)] using
          ((div_pos_iff_of_pos_right ((mul_pos_iff_of_pos_left zero_lt_two).mpr l2)).mpr es)))
    simpa only[←(fwdDiff_sub (p:=p) 0 i (⇑x) (⇑g)),←ContinuousMap.coe_sub,←(div_mul_eq_div_div_swap s 2 ‖b‖)]
    using (le_of_lt (lt_of_le_of_lt (IsUltrametricDist.norm_fwdDiff_iter_apply_le
          (1:ℤ_[p])  (x - g) 0 i) hx))

variable(b n_1:ℕ)
lemma sss(x:ℕ )(hx : x ∈ range b): ↑(Ring.choose  (x:ℤ_[p]) b)=0 :=by
  simpa only [Ring.choose_natCast x b, Nat.cast_eq_zero]
  using  Nat.choose_eq_zero_iff.mpr (List.mem_range.mp hx)

lemma sse: ∑ x ∈ range b, (-(1)) ^ (b - x) * ((b.choose x):ℤ_[p]) * (Ring.choose (x:ℤ_[p]) b)=0:=by
  refine sum_eq_zero fun x hx => (by simpa [Ring.choose_natCast x b, Nat.cast_eq_zero]
  using (Or.intro_right _ (Nat.choose_eq_zero_iff.mpr (List.mem_range.mp hx))))

omit [NormMulClass E] in
lemma Sum_Equiv (l:(BoundedContinuousFunction ℕ E))(s: ℕ) :∑' (n_2 : ℕ),
l n_2 * Δ_[1] ^[n_2] (((mahler s (p:=p)) • 1 :C(ℤ_[p], E))) 0 = l s := by
  have hcoeff (n : ℕ) :
      Δ_[1] ^[n] (((mahler s (p := p)) • 1 : C(ℤ_[p], E))) 0 =
        if n = s then 1 else 0 := by
    change ((mahlerEquiv (p := p) E) (mahler (p := p) s • 1)) n = _
    exact mahler_vector (p := p) (E := E) s n
  rw [tsum_eq_single s]
  · rw [hcoeff, ite_eq_left rfl, mul_one]
  · intro b hb
    rw [hcoeff, ite_eq_right hb, mul_zero]

variable [NormOneClass E][CharZero E]

omit [CompleteSpace E] in
lemma Measure_Bounded (a:D(ℤ_[p],E)) : ∃ C , (∀ f : C(ℤ_[p],E), ‖f‖ ≤ 1 →
 ‖a f‖ ≤ C):=by
  obtain ⟨h,sh1,sh2⟩ := ((NormedAddCommGroup.tendsto_nhds_nhds.mp
   ((Continuous.tendsto' a.2 0 0 (ContinuousLinearMap.map_zero a))) 1 (Real.zero_lt_one)))
  obtain ⟨k, hk⟩ :=  @exists_pow_neg_lt p _ (h/2) (mod_cast ( half_pos sh1))
  refine ⟨‖(p:E)‖^(-k:ℤ), fun f hf => ?_ ⟩
  have : ‖(p:E)^k‖ ≤ (p:ℝ)^(-k:ℤ) := by
    calc
      ‖(p : E) ^ k‖ = ‖((p : ℤ_[p]) ^ k) • (1 : E)‖ := by
        congr 1
        simp [Algebra.smul_def]
      _ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖(1 : E)‖ := norm_smul_le _ _
      _ = (p : ℝ) ^ (-k : ℤ) := by rw [norm_one, mul_one, PadicInt.norm_p_pow]
  specialize sh2  (p^k•f)  (lt_of_le_of_lt ((ContinuousMap.norm_le_of_nonempty _).mpr fun s => (by
  simpa [nsmul_eq_mul, Nat.cast_pow, sub_zero, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.natCast_apply, norm_mul] using (le_of_lt (lt_of_le_of_lt (by simpa using (mul_le_mul_of_nonneg this ((le_trans (ContinuousMap.norm_coe_le_norm f s) hf))
  (norm_nonneg _) (le_of_lt Real.zero_lt_one))) hk)))) (div_two_lt_of_pos sh1))
  rw[show ‖a f‖ =‖(p:E)‖^(-k:ℤ) *(‖(p:E)‖^(k)*‖(a f)‖) by rw[zpow_neg, zpow_natCast,←mul_assoc,IsUnit.inv_mul_cancel (IsUnit.pow k (Ne.isUnit (norm_ne_zero_iff.mpr
  (Nat.cast_ne_zero.mpr (Ne.symm (NeZero.ne' p)))))),one_mul]]
  nth_rw 2 [← mul_one (‖(p:E)‖^(-k:ℤ ))]
  refine le_of_lt ( mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ( Preorder.le_refl _) (by
  simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,ContinuousLinearMap.coe_coe,
   sub_zero ,(show (p^k)•f=(p^k:E)•f by refine ContinuousMap.ext fun _ => (by simp)),map_smul,
  smul_eq_mul, norm_mul,norm_pow] using sh2) (Left.mul_nonneg (by simp only [norm_nonneg, pow_nonneg]) (norm_nonneg _)
  ) (by simpa [zpow_neg, zpow_natCast, inv_pos] using (pow_pos (norm_pos_iff.mpr (Ne.symm (NeZero.ne' _))) k)))

noncomputable def Amice_iso : D(ℤ_[p],E) ≃ₗ[ℤ_[p]]
(BoundedContinuousFunction ℕ E) where
  toFun a:= {
    toFun n:=a (mahler (p:=p) n • 1)
    continuous_toFun := { isOpen_preimage := fun s a ↦ trivial }
    map_bounded' :=by
      obtain ⟨k, hk⟩ :=(Measure_Bounded a)
      refine ⟨k,fun x y => by simpa only[dist_eq_norm ,← ContinuousLinearMap.map_sub]
      using (hk _ ((ContinuousMap.norm_le_of_nonempty _).mpr fun e => by
      simpa[sub_smul] using (le_trans (show ‖((mahler x) e - (mahler y) e) • (1 : E)‖ ≤ ‖(mahler x) e - (mahler y) e‖
      by simpa only [smul_zero, dist_eq_norm, sub_zero, norm_one, mul_one] using
       (dist_smul_pair ((mahler x) e - (mahler y) e)  (1:E) 0)) (norm_le_one _))))⟩
  }
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
  invFun b:=Amice_Inv b
  left_inv f:=ContinuousLinearMap.ext fun s =>
    (by simpa[Amice_Inv] using mahler_sum s f)
  right_inv l:=BoundedContinuousFunction.ext
    fun s => by
      change Amice_Inv l ((mahler s (p := p)) • 1) = l s
      exact Sum_Equiv l s

noncomputable instance amiceMeasureNormedAddCommGroup :
    NormedAddCommGroup D(ℤ_[p], E) :=
  NormedAddCommGroup.induced _ _ (Amice_iso (p := p) (E := E)).toAddEquiv.toAddMonoidHom
    (Amice_iso (p := p) (E := E)).injective

/-- The Amice coefficient map is an isometry for the Mahler coefficient norm on measures. -/
noncomputable def Amice_coefficient_isometry :
    D(ℤ_[p], E) ≃ₗᵢ[ℤ_[p]] BoundedContinuousFunction ℕ E where
  __ := Amice_iso (p := p) (E := E)
  norm_map' _ := rfl

@[simp]
theorem norm_Amice_iso (μ : D(ℤ_[p], E)) : ‖Amice_iso μ‖ = ‖μ‖ :=
  (Amice_coefficient_isometry (p := p) (E := E)).norm_map μ

theorem norm_mahler_moment_le (μ : D(ℤ_[p], E)) (n : ℕ) :
    ‖μ (mahler (p := p) n • 1)‖ ≤ ‖μ‖ := by
  rw [← norm_Amice_iso (p := p) μ]
  exact BoundedContinuousFunction.norm_coe_le_norm (Amice_iso μ) n

lemma Amice_Mul (μ_1 μ_2 : D(ℤ_[p],E)):  PowerSeries.mk (Amice_iso μ_1) *
PowerSeries.mk (Amice_iso μ_2) = PowerSeries.mk (Amice_iso (Convolution p μ_1 μ_2)) :=by
  refine PowerSeries.ext fun n => ?_
  simp only[coeff_mul,Amice_iso,Convolution,LinearEquiv.coe_mk, coeff_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk,show ∀ (f : BoundedContinuousFunction ℕ E ) ,∀ n : ℕ ,
    f n = f.1.1 n by exact fun f n ↦ rfl, ←smul_eq_mul (μ_1 _), ← map_smul, ← map_sum]
  refine DFunLike.congr rfl (ContinuousMap.ext fun s => ?_)
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_mk]
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_comm (μ_1 _) ((mahler (p := p) _ • (1 : C(ℤ_[p], E))) s)]
  rw [show (∑ x ∈ antidiagonal n,
      ((mahler (p := p) x.2 • 1 : C(ℤ_[p], E)) s) *
        μ_1 (mahler (p := p) x.1 • (1 : C(ℤ_[p], E)))) =
      μ_1 (∑ x ∈ antidiagonal n,
        ((mahler (p := p) x.2 • 1 : C(ℤ_[p], E)) s) •
          (mahler (p := p) x.1 • (1 : C(ℤ_[p], E)))) by
    rw [map_sum]
    refine sum_congr rfl fun x hx => ?_
    simpa only [smul_eq_mul] using
      (map_smul μ_1 ((mahler (p := p) x.2 • 1 : C(ℤ_[p], E)) s)
        (mahler (p := p) x.1 • (1 : C(ℤ_[p], E)))).symm]
  refine DFunLike.congr rfl (ContinuousMap.ext fun t => (by simpa [mahler, Ring.add_choose_eq n (Commute.all t s), mul_comm,smul_smul]
  using (Eq.symm sum_smul)))

end Amice1


section Amice2

/-!
The integral Amice transform below identifies the measure space with `𝒪[K]⟦X⟧`.  The algebra
equivalence records convolution as multiplication, and the same bundled object records the
coefficient-norm isometry.
-/

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type u_1)
variable [NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]
variable [IsUltrametricDist K] [CharZero K] [CompleteSpace K]

/-- The integral Amice transform as an isometric algebra equivalence. -/
noncomputable def Amice_Transform :
    IsometricAlgEquiv ℤ_[p] D(ℤ_[p], 𝒪[K]) 𝒪[K]⟦X⟧ where
  toAlgEquiv := {
    toFun a := PowerSeries.mk (Amice_iso a)
    invFun a := Amice_iso.symm (⟨⟨fun n => coeff n a, continuous_of_discreteTopology⟩,
      ⟨1, fun x y => by
        simpa [dist_eq_norm] using PadicField.val_int_le_one K (coeff x a - coeff y a)⟩⟩)
    left_inv x := by
      apply ContinuousLinearMap.ext
      intro s
      let b : BoundedContinuousFunction ℕ 𝒪[K] :=
        ⟨⟨fun n => coeff n (PowerSeries.mk (Amice_iso x)), continuous_of_discreteTopology⟩,
          ⟨1, fun a c => by
            simpa [dist_eq_norm] using PadicField.val_int_le_one K
              ((Amice_iso x) a - (Amice_iso x) c)⟩⟩
      have hb : b = Amice_iso x := by
        ext n
        simp [b]
      change (Amice_iso.symm b) s = x s
      rw [hb, LinearEquiv.symm_apply_apply]
    right_inv _ := PowerSeries.ext fun n => by simp
    map_mul' _ _ := by
      simpa [Measure_mul, MulMemClass.mk_mul_mk, Subtype.mk.injEq] using
        (Eq.symm (Amice_Mul _ _))
    map_add' _ _ := by simp; rfl
    commutes' r := by
      ext n
      cases n <;>
        simp [Algebra.algebraMap_eq_smul_one, Amice_iso, Measure_One, mahler] }
  norm_map' μ := by
    change ‖PowerSeriesNorm.norm_mk K (PowerSeries.mk (Amice_iso μ))‖ = ‖Amice_iso μ‖
    congr 1
    ext n
    simp [PowerSeriesNorm.norm_mk]

/-- The Amice transform viewed as a linear isometric equivalence. -/
noncomputable def Amice_Transform_isometry :
    D(ℤ_[p], 𝒪[K]) ≃ₗᵢ[ℤ_[p]] 𝒪[K]⟦X⟧ where
  __ := (Amice_Transform p K).toAlgEquiv.toLinearEquiv
  norm_map' := (Amice_Transform p K).norm_map'

@[simp]
theorem norm_Amice_Transform (μ : D(ℤ_[p], 𝒪[K])) :
    ‖Amice_Transform p K μ‖ = ‖μ‖ :=
  (Amice_Transform p K).norm_map μ

/-instance p_T_Topo : TopologicalSpace (𝒪[K]⟦X⟧) := Ideal.adicTopology
 (Ideal.span {(p : 𝒪[K]⟦X⟧) , X})

lemma continuous_toFun :  Continuous fun (a : WeakDual 𝒪[K] (C(ℤ_[p],𝒪[K])))
↦ Amice_Transform p K a :=by
  sorry

noncomputable def Amice_iso_3: ( WeakDual 𝒪[K] (C(ℤ_[p], 𝒪[K])))  ≃ₜ 𝒪[K]⟦X⟧ where
   toFun a :=Amice_iso_2 a
   invFun a :=Amice_iso_2.symm ⟨a, ⟨1,fun x y => norm_le_one (p:=p) (((coeff x) a)- ((coeff y) a))⟩⟩
   left_inv r :=by
    simp only [Subtype.coe_eta, AlgEquiv.symm_apply_apply]
   right_inv  g :=by simp only [AlgEquiv.apply_symm_apply]
   continuous_toFun :=by
    sorry
   continuous_invFun := sorry
-/
end Amice2

end PadicInt
