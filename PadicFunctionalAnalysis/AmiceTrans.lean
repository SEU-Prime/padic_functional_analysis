/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang, Hanliu Jiang
-/
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Basic
import PadicFunctionalAnalysis.PadicMeasure
import PadicFunctionalAnalysis.BoundedSeries
import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# The Amice Transform of p-adic measure

## References

* [P. Colmez, *Fonctions d'une variable p-adique*][colmez2010]

## Tags

Bojanic
-/

set_option maxHeartbeats 100000000000000

open Finset IsUltrametricDist NNReal Filter PowerSeries

open scoped fwdDiff ZeroAtInfty Topology

variable {p : ℕ} [hp : Fact p.Prime]{ E :Type*}
[NormedCommRing E]

namespace PadicInt

lemma fwdDiff_sub (x:ℤ_[p]) (n:ℕ):
 ∀ a b : ℤ_[p] → E , Δ_[1]^[n] (a - b) x = Δ_[1]^[n] a x- Δ_[1]^[n] b x := by
  induction' n with i si
  · simp
  · simpa using (fun a b => (by simp only[← si , show Δ_[1] (a - b)=Δ_[1] a - Δ_[1] b
  by refine funext fun n => (by simp[fwdDiff] ; ring)]))

variable [IsUltrametricDist E][CompleteSpace E][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]

lemma mahler_vector (b n_1 : ℕ) : ((mahlerEquiv (p:=p) E) (mahler (p:=p) b • 1)) n_1 =
if n_1 = b then 1 else 0 :=by
  let qo:C₀(ℕ, E):=⟨⟨(fun n_1=>if n_1 = b then (1 : E) else 0)
  ,continuous_of_discreteTopology⟩,by simpa[cocompact_eq_atTop,Metric.tendsto_atTop]
   using (fun s hs => ⟨b + 1 , fun n sd => by simpa[Nat.ne_of_lt' sd] using hs ⟩)⟩
  have:((mahlerEquiv (p:=p) E)).symm qo = (mahler (p:=p) b • 1) :=by
    simp only [LinearIsometryEquiv.symm, mahlerEquiv, mahlerSeries, mahlerTerm,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, show  ∑' (n : ℕ), mahler (p:=p) n • (ContinuousMap.const (α := ℤ_[p]) (qo n)) =
    ∑ (n ∈ {b}), mahler (p:=p) n • (ContinuousMap.const (α := ℤ_[p]) (qo n)) by refine tsum_eq_sum (fun n so => (by simpa [qo,ContinuousMap.const] using
    (ContinuousMap.ext fun s => by simp_all)))]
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
  (fun n => (b n)*(Δ_[1]^[n] (⇑f) 0)) (∑' (n : ℕ ) , (b n)*(Δ_[1]^[n] (⇑f) 0)):=by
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
   (norm_nonneg (Δ_[1]^[s] (⇑f) 0)) (l2)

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

lemma Sum_Equiv (l:(BoundedContinuousFunction ℕ E))(s: ℕ) :∑' (n_2 : ℕ),
l n_2 * Δ_[1]^[n_2] (((mahler s (p:=p)) • 1 :C(ℤ_[p], E))) 0 = l s := by
  simp only[show ∑' (n_2 : ℕ), l n_2 * Δ_[1]^[n_2] (((mahler s (p:=p)) • 1 :C(ℤ_[p], E))) 0 =
  ∑ (n_2 ∈ {s}), l n_2 * Δ_[1]^[n_2] (((mahler s (p:=p)) • 1 :C(ℤ_[p], E))) 0 by refine tsum_eq_sum fun b hs => (by simpa[ContinuousMap.coe_smul', ContinuousMap.coe_one, mul_eq_zero]
  using (Or.inr (by simpa [mahlerEquiv,show ¬ b = s by simpa using hs] using (mahler_vector (p:=p) (E:=E)  s b)))), sum_singleton,
  show Δ_[1]^[s] (((mahler s (p:=p)) • 1 :C(ℤ_[p], E))) 0 = 1 by simpa [mahlerEquiv] using (mahler_vector (p:=p) (E:=E) s s),
  mul_one]

variable [NormOneClass E][CharZero E]

omit [CompleteSpace E]
lemma Measure_Bounded (a:D(ℤ_[p],E)) : ∃ C , (∀ f : C(ℤ_[p],E), ‖f‖ ≤ 1 →
 ‖a f‖ ≤ C):=by
  obtain ⟨h,sh1,sh2⟩ := ((NormedAddCommGroup.tendsto_nhds_nhds.mp
   ((Continuous.tendsto' a.2 0 0 (ContinuousLinearMap.map_zero a))) 1 (Real.zero_lt_one)))
  obtain ⟨k, hk⟩ :=  @exists_pow_neg_lt p _ (h/2) (mod_cast ( half_pos sh1))
  refine ⟨‖(p:E)‖^(-k:ℤ), fun f hf => ?_ ⟩
  specialize sh2  (p^k•f)  (lt_of_le_of_lt ((ContinuousMap.norm_le_of_nonempty _).mpr fun s => (by
  simpa [nsmul_eq_mul, Nat.cast_pow, sub_zero, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.natCast_apply, norm_mul] using (le_of_lt (lt_of_le_of_lt (by simpa using (mul_le_mul_of_nonneg (show ‖(p:E)^k‖ ≤ (p:ℝ)^(-k:ℤ) by simpa
  using (Z_Norm_le_padic p (E:=E) ((p)^k))) ((le_trans (ContinuousMap.norm_coe_le_norm f s) hf))
  (norm_nonneg _) (le_of_lt Real.zero_lt_one))) hk)))) (div_two_lt_of_pos sh1))
  rw[show ‖a f‖ =‖(p:E)‖^(-k:ℤ) *(‖(p:E)‖^(k)*‖(a f)‖) by rw[zpow_neg, zpow_natCast,←mul_assoc,IsUnit.inv_mul_cancel (IsUnit.pow k (Ne.isUnit (norm_ne_zero_iff.mpr
  (Nat.cast_ne_zero.mpr (Ne.symm (NeZero.ne' p)))))),one_mul]]
  nth_rw 2 [← mul_one (‖(p:E)‖^(-k:ℤ ))]
  refine le_of_lt ( mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ( Preorder.le_refl _) (by
  simpa only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,ContinuousLinearMap.coe_coe,
   sub_zero ,(show (p^k)•f=(p^k:E)•f by refine ContinuousMap.ext fun _ => (by simp)),map_smul,
  smul_eq_mul, norm_mul,norm_pow] using sh2) (Left.mul_nonneg (by simp only [norm_nonneg, pow_nonneg]) (norm_nonneg _)
  ) (by simpa [zpow_neg, zpow_natCast, inv_pos] using (pow_pos (norm_pos_iff.mpr (Ne.symm (NeZero.ne' _))) k)))

variable [CompleteSpace E]
noncomputable def Amice_iso : D(ℤ_[p],E) ≃ₗ[ℤ_[p]]
(BoundedContinuousFunction ℕ E) where
  toFun a:= {
    toFun n:=a (mahler (p:=p) n • 1)
    map_bounded' :=by
      obtain ⟨k, hk⟩ :=(Measure_Bounded a)
      refine ⟨k,fun x y => by simpa only[NormedAddGroup.dist_eq,← ContinuousLinearMap.map_sub]
      using (hk _ ((ContinuousMap.norm_le_of_nonempty _).mpr fun e => by
      simpa[sub_smul] using (le_trans (show ‖((mahler x) e - (mahler y) e) • (1 : E)‖ ≤ ‖(mahler x) e - (mahler y) e‖
      by simpa only [smul_zero, NormedAddGroup.dist_eq, sub_zero, norm_one, mul_one] using
       (dist_smul_pair ((mahler x) e - (mahler y) e)  (1:E) 0)) (norm_le_one _))))⟩
  }
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
  invFun b:=Amice_Inv b
  left_inv f:=ContinuousLinearMap.ext fun s =>
    (by simpa[Amice_Inv] using mahler_sum s f)
  right_inv l:=BoundedContinuousFunction.ext
    fun s => (by simpa using Sum_Equiv _ _ )

lemma Amice_Mul (μ_1 μ_2 : D(ℤ_[p],E)):PowerSeries.mk (Amice_iso μ_1) *
PowerSeries.mk (Amice_iso μ_2) = PowerSeries.mk (Amice_iso (Convolution p μ_1 μ_2)) :=by
  refine PowerSeries.ext fun n => ?_
  simp only[coeff_mul,Amice_iso,Convolution,LinearEquiv.coe_mk, coeff_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk,show ∀ (f : BoundedContinuousFunction ℕ E ) ,∀ n : ℕ ,
    f n = f.1.1 n by exact fun f n ↦ rfl, ←smul_eq_mul (μ_1 _), ← map_smul, ← map_sum]
  refine DFunLike.congr rfl (ContinuousMap.ext fun s => ?_)
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, sum_apply, Pi.smul_apply, smul_eq_mul,
  ContinuousMap.coe_mk,mul_comm (μ_1 (_)) ((mahler _ (p:=p) • (1 : C(ℤ_[p] , E) )) s)]
  simp only[ ← smul_eq_mul _ (μ_1 _),← map_smul,← map_sum]
  refine DFunLike.congr rfl (ContinuousMap.ext fun t => (by simpa [mahler, Ring.add_choose_eq n (Commute.all t s), mul_comm,smul_smul]
  using (Eq.symm sum_smul)))

variable [ContinuousConstSMul ℤ_[p] E][Nontrivial E]

lemma Amice_commutes' (a :ℤ_[p]) : PowerSeries.mk (Amice_iso (p:=p)
((algebraMap ℤ_[p]  D(ℤ_[p],E)) a))=(algebraMap ℤ_[p] (PowerSeries.BoundedPowerSeries E)) a :=by
  refine PowerSeries.ext fun n => ?_
  simp only[show (algebraMap ℤ_[p] (PowerSeries.BoundedPowerSeries E)) a =((C E) ((algebraMap _ _ a))) by rfl,
  show ((algebraMap ℤ_[p]  D(ℤ_[p],E)) a) = a• (Measure_One (p:=p)) by rfl ,
  Amice_iso, Measure_One, map_smul, LinearEquiv.coe_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
  AddHom.coe_mk,ContinuousMap.coe_smul', ContinuousMap.coe_one, Pi.smul_apply', Pi.one_apply,
    BoundedContinuousFunction.coe_smul, coeff_mk, show ∀ (f : BoundedContinuousFunction ℕ E ) ,∀ n : ℕ ,
    f n = f.1.1 n by exact fun f n ↦ rfl]
  rcases (Or.symm (ne_or_eq n 0)) with l1|l2
  · simp only [mahler, l1, Ring.choose_zero_right', pow_zero, ContinuousMap.coe_mk, one_smul,
    Algebra.algebraMap_eq_smul_one a, coeff_zero_C]
  simp only [mahler, ContinuousMap.coe_mk, Ring.choose_zero_pos ℤ_[p] (Nat.zero_lt_of_ne_zero l2),
    zero_smul, smul_zero, coeff, MvPowerSeries.coeff, LinearMap.proj, Finsupp.single, l2, Pi.single,
    ↓reduceIte, C, MvPowerSeries.C, MvPowerSeries.monomial, LinearMap.single, AddHom.toFun_eq_coe,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.eval]
  rfl



noncomputable def Amice_iso_2: D(ℤ_[p],E)
 ≃ₐ[ℤ_[p]] PowerSeries.BoundedPowerSeries E where
  toFun a :={
    val := PowerSeries.mk (Amice_iso a)
    property := by
      rcases (Amice_iso a).2 with ⟨C,hs⟩
      refine ⟨C,by simpa [coeff_mk] using hs⟩
  }
  invFun a := Amice_iso.symm (⟨⟨fun n => coeff E n a , continuous_of_discreteTopology⟩,
    by rcases a.2 with ⟨C,hs⟩ ; refine ⟨C,by simpa using hs⟩⟩)
  left_inv _:= by refine ContinuousLinearMap.ext fun s => (by simpa only [coeff_mk] using
    (DFunLike.congr ((LinearEquiv.symm_apply_eq Amice_iso).mpr rfl) rfl))
  right_inv _ := Subtype.eq (PowerSeries.ext fun n => (by simp ; rfl))
  map_mul' _ _ := by simpa [Measure_mul, MulMemClass.mk_mul_mk,
  Subtype.mk.injEq] using (Eq.symm (Amice_Mul _ _))
  map_add' _ _ := by simp ; rfl
  commutes' _ := Subtype.eq (by simp only[Amice_commutes'])

section WeakTopo

noncomputable instance :TopologicalSpace (ℤ_[p]⟦X⟧) :=Ideal.adicTopology (Ideal.span {(p:ℤ_[p]⟦X⟧) ,X})

lemma continuous_toFun :  Continuous fun ( a: WeakDual ℤ_[p] (C(ℤ_[p],ℤ_[p])))
↦ PowerSeries.mk (Amice_iso a) :=by
  sorry

noncomputable def Amice_iso_3: ( WeakDual ℤ_[p] (C(ℤ_[p],ℤ_[p])))
 ≃ₜ  ℤ_[p]⟦X⟧ where
   toFun a :=Amice_iso_2 a
   invFun a :=Amice_iso_2.symm ⟨a, ⟨1,fun x y => norm_le_one (p:=p) (((coeff ℤ_[p] x) a)- ((coeff ℤ_[p] y) a))⟩⟩
   left_inv r :=by
    simp only [Subtype.coe_eta, AlgEquiv.symm_apply_apply]
   right_inv  g :=by simp only [AlgEquiv.apply_symm_apply]
   continuous_toFun :=by
    sorry
   continuous_invFun := sorry

end WeakTopo

end PadicInt
