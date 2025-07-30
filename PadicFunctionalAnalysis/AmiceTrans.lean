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

open Finset IsUltrametricDist NNReal Filter PowerSeries

open scoped fwdDiff ZeroAtInfty Topology

variable {p : ℕ} [hp : Fact p.Prime]{ E :Type*}
[NormedCommRing E]

namespace PadicInt

lemma help_p (f:ℕ→ E){b:Continuous f}{c: ∃ C, ∀ x y, dist (f x) (f y) ≤ C} (n:ℕ):
(⟨⟨f,b⟩,c⟩:(BoundedContinuousFunction ℕ E)) n= f n:=by  sorry

lemma find(x:ℤ_[p])(n:ℕ):
 ∀ a b:ℤ_[p]→ E,Δ_[1] ^[n] (a - b) x= Δ_[1] ^[n] (a ) x- Δ_[1] ^[n] ( b) x:=by
            induction' n with i si
            ·  simp
            · simp_all
              intro a b
              rw[← si ]
              have:Δ_[1] (a - b)=Δ_[1] a - Δ_[1] b :=by
                unfold fwdDiff
                ext n
                simp
                ring
              rw[this]


variable [IsUltrametricDist E][CompleteSpace E][Algebra ℤ_[p] E][IsBoundedSMul ℤ_[p] E]

lemma mahler_vector {b n_1}: ((mahlerEquiv (p:=p) E) (mahler (p:=p) b • 1)) n_1 =
if n_1 = b then 1 else 0 :=by
 have:Tendsto (fun n_1=>if n_1 = b then (1 : E) else 0) (cocompact ℕ) (𝓝 0) :=by
   rw[cocompact_eq_atTop,Metric.tendsto_atTop]
   intro s hs
   use b+1
   intro n sd
   simp[Nat.ne_of_lt' sd]
   exact hs
 let qo:C₀(ℕ, E):=⟨⟨(fun n_1=>if n_1 = b then (1 : E) else 0)
  ,continuous_of_discreteTopology⟩,this⟩
 have:((mahlerEquiv (p:=p) E)).symm qo
    =(mahler (p:=p) b • 1) :=by
       unfold PadicInt.mahlerEquiv PadicInt.mahlerSeries PadicInt.mahlerTerm
       have:∑' (n : ℕ), mahler (p:=p) n •
        (ContinuousMap.const (α := ℤ_[p])  (qo n))=(mahler (p:=p) b • 1) :=by
           have sh: ∀ n ∉ (({b}:Finset ℕ )), mahler (p:=p) n •
            (ContinuousMap.const ℤ_[p] (qo n))=0:=by
             intro n sb
             unfold qo ContinuousMap.const
             simp_all
             ext s
             simp
           rw[tsum_eq_sum  sh ]
           rw[sum_singleton]
           unfold qo ContinuousMap.const
           simp
           ext m
           simp

       exact this
 rw[← this]
 simp only [LinearIsometryEquiv.apply_symm_apply]
 rfl


lemma dts (s:C(ℤ_[p],E))(f: D(ℤ_[p],E))
 :∑' (n : ℕ), (f (mahler (p:=p) n • 1 ))*( Δ_[1] ^[n] (⇑s) 0) = f s :=by
   have:=(PadicInt.hasSum_mahler s).tsum_eq
   rw[congrArg (⇑f) (id (Eq.symm this)),
      ContinuousLinearMap.map_tsum f (HasSum.summable (PadicInt.hasSum_mahler s))]
   refine tsum_congr ?_
   intro n
   unfold mahlerTerm
   rw[mul_comm,←smul_eq_mul,← map_smul]
   refine DFunLike.congr rfl ?_
   ext g
   simp only [ContinuousMap.coe_smul, ContinuousMap.coe_smul', ContinuousMap.coe_one, Pi.smul_apply,
     Pi.smul_apply', Pi.one_apply, smul_eq_mul, Algebra.mul_smul_comm, mul_one,
     ContinuousMap.coe_const, Function.const_apply]

variable [NormMulClass E]

lemma Inv_Summable (b: (BoundedContinuousFunction ℕ E))(f : C(ℤ_[p], E)):HasSum
  (fun n => (b n)*( Δ_[1] ^[n] (⇑f) 0)) (∑'(n:ℕ ),(b n)*( Δ_[1] ^[n] (⇑f) 0)):=by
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
    simpa only[←(find (p:=p) 0 i (⇑x) (⇑g)),←ContinuousMap.coe_sub,←(div_mul_eq_div_div_swap s 2 ‖b‖)]
    using (le_of_lt (lt_of_le_of_lt (IsUltrametricDist.norm_fwdDiff_iter_apply_le
          (1:ℤ_[p])  (x - g) 0 i) hx))




     /-  rw[continuous_iff_continuousAt]
       intro g
       unfold ContinuousAt
       simp
       rw[NormedAddCommGroup.tendsto_nhds_nhds]
       intro s es
       rcases (LE.le.eq_or_gt (norm_nonneg b)) with l1|l2
       use 1
       constructor
       · exact Real.zero_lt_one
       · intro x hx
         rw[norm_eq_zero.mp l1]
         simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul, tsum_zero,
           sub_self, norm_zero]
         exact es
       use (s/(2*‖b‖))
       constructor
       · refine ((div_pos_iff_of_pos_right ((mul_pos_iff_of_pos_left zero_lt_two).mpr l2)).mpr es)
       · intro x' sx'
         rw[Eq.symm (Summable.tsum_sub (HasSum.summable (Inv_Summable  b x')) (HasSum.summable (Inv_Summable  b g)))]
         refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
          (le_of_lt  (_root_.div_pos es  (zero_lt_two))) ?_) ( div_two_lt_of_pos es)
         intro i

         rw[←(mul_sub_left_distrib ),norm_mul,←(mul_div_cancel₀ s (Ne.symm (ne_of_lt l2))),mul_div_assoc]
         refine mul_le_mul_of_nonneg ( BoundedContinuousFunction.norm_coe_le_norm b _) ?_ (norm_nonneg (b i))
          (le_of_lt (by simpa[←(div_mul_eq_div_div_swap s 2 ‖b‖)] using
          ((div_pos_iff_of_pos_right ((mul_pos_iff_of_pos_left zero_lt_two).mpr l2)).mpr es)))
         rw[←(find (p:=p) 0 i (⇑x') (⇑g)),←ContinuousMap.coe_sub,←(div_mul_eq_div_div_swap s 2 ‖b‖)]
         exact le_of_lt (lt_of_le_of_lt (IsUltrametricDist.norm_fwdDiff_iter_apply_le
          (1:ℤ_[p])  (x' - g) 0 i) sx')

-/




variable(b n_1:ℕ)
lemma sss(x:ℕ )(hx : x ∈ range b): ↑(Ring.choose  (x:ℤ_[p]) b)=0 :=by
  simpa only [Ring.choose_natCast x b, Nat.cast_eq_zero]
  using  Nat.choose_eq_zero_iff.mpr (List.mem_range.mp hx)

lemma sse: ∑ x ∈ range b, (-(1)) ^ (b - x) * ((b.choose x):ℤ_[p]) * (Ring.choose (x:ℤ_[p]) b)=0:=by
  refine sum_eq_zero fun x hx => (by simpa [Ring.choose_natCast x b, Nat.cast_eq_zero]
  using (Or.intro_right _ (Nat.choose_eq_zero_iff.mpr (List.mem_range.mp hx))))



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
   (by simpa[Amice_Inv] using dts s f)
  right_inv := sorry
/-where
  toFun a :={
       toFun n:=a (mahler (p:=p) n • 1)
       map_bounded' :=by
        choose C hc using  (Measure_Bounded a)
        use C
        intro x y
        rw[NormedAddGroup.dist_eq,← ContinuousLinearMap.map_sub]
        refine hc _ ?_
        rw[ContinuousMap.norm_le_of_nonempty]
        intro s
        simp only [ContinuousMap.sub_apply, ContinuousMap.coe_smul', ContinuousMap.coe_one,
          Pi.smul_apply', Pi.one_apply,← sub_smul]
        have:=(dist_smul_pair ((mahler x) s - (mahler y) s)  (1:E) 0)
        simp only [smul_zero, NormedAddGroup.dist_eq, sub_zero, norm_one, mul_one] at this
        refine le_trans this (norm_le_one _)


     }
     map_add' f g:=rfl
     map_smul' f g :=rfl
     invFun b:=Amice_iso_1 b
     left_inv f :=by
       ext s
       unfold Amice_iso_1
       simp_all
       exact dts s f

     right_inv s :=by
        ext b
        simp_all
        unfold Amice_iso_1
        rw[help_p]
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
         ]
        have sh1: ∀ n_1 ∉ (({b}:Finset ℕ )), s n_1 *
          ((PadicInt.mahlerEquiv (p:=p) E) (mahler (p:=p) b • 1)) n_1=0:=by
             intro n sb
             simp only[sh]
             simp_all
        unfold mahlerEquiv at sh1
        simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk] at sh1
        have: ∑' (n : ℕ), s n * (Δ_[1]^[n] (⇑((mahler (p:=p) b )• (1:C(ℤ_[p],E))))) 0 =
          ∑ n ∈ {b}, s n * Δ_[1]^[n] (⇑((mahler (p:=p) b )• (1:C(ℤ_[p],E)))) 0:=by
             exact tsum_eq_sum sh1

        rw[help_p ,this ,sum_singleton]
        have:Δ_[1]^[b] (⇑((mahler (p:=p) b )• (1:C(ℤ_[p],E)))) 0=
         ((mahlerEquiv (p:=p) E) (mahler (p:=p) b • 1)) b :=by
          simp only [ContinuousMap.coe_smul', ContinuousMap.coe_one]
          exact rfl
        rw[this,sh]
        simp
-/

lemma Amice_Mul (μ_1 μ_2 : D(ℤ_[p],E)):PowerSeries.mk (Amice_iso μ_1)*
PowerSeries.mk (Amice_iso μ_2) = PowerSeries.mk (Amice_iso (Convolution p μ_1 μ_2)) :=by
  ext  n
  rw[coeff_mul ]
  unfold Amice_iso
  unfold Convolution
  simp only [help_p,LinearEquiv.coe_mk, coeff_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk,←smul_eq_mul,← ContinuousLinearMap.map_smul_of_tower,← map_sum]
  refine DFunLike.congr rfl ?_
  ext s
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, sum_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousMap.coe_mk]
  simp[ mul_comm (μ_1 (_)) (_)]
  simp only [← ContinuousLinearMap.map_smul_of_tower,← map_sum]
  refine DFunLike.congr rfl ?_
  ext t
  unfold mahler
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul, sum_apply,
    Pi.smul_apply,  Function.comp_apply]
  simp only [ContinuousMap.coe_smul', ContinuousMap.coe_mk, ContinuousMap.coe_one, Pi.smul_apply',
    Pi.one_apply]
  rw[Ring.add_choose_eq n (Commute.all t s)]
  simp only[mul_comm,smul_smul]
  exact Eq.symm sum_smul


variable [ContinuousConstSMul ℤ_[p] E][Nontrivial E]

lemma Amice_commutes' (a :ℤ_[p]) : PowerSeries.mk (Amice_iso (p:=p)
 ((algebraMap ℤ_[p]  D(ℤ_[p],E)) a))=(algebraMap ℤ_[p] (PowerSeries.BoundedPowerSeries E)) a :=by
  have:(algebraMap ℤ_[p] (PowerSeries.BoundedPowerSeries E)) a =((C E) ((algebraMap _ _ a))) := rfl
  rw[this]
  have l1:((algebraMap ℤ_[p]  D(ℤ_[p],E)) a) = a• (Measure_One (p:=p))
   :=rfl
  rw[l1]
  unfold Amice_iso Measure_One
  simp only [map_smul, LinearEquiv.coe_mk, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk]
  ext n
  simp only [coeff_mk]
  rcases (Or.symm (ne_or_eq n 0)) with l1|l2
  · rw[l1]
    simp only [coeff_zero_C]
    unfold mahler
    simp only [help_p,ContinuousMap.coe_smul', ContinuousMap.coe_mk, ContinuousMap.coe_one, Pi.smul_apply',
      Pi.one_apply, BoundedContinuousFunction.coe_smul,Ring.choose_zero_right', zero_add, pow_zero, one_smul]
    exact Eq.symm (Algebra.algebraMap_eq_smul_one a)
  unfold mahler
  simp only [ContinuousMap.coe_smul', ContinuousMap.coe_mk, ContinuousMap.coe_one, Pi.smul_apply',
    Pi.one_apply,BoundedContinuousFunction.coe_smul,help_p,
     Ring.choose_zero_pos ℤ_[p] (Nat.zero_lt_of_ne_zero l2),zero_smul, smul_zero]
  unfold C MvPowerSeries.C MvPowerSeries.monomial LinearMap.single AddMonoidHom.single ZeroHom.single
     Pi.single Function.update coeff MvPowerSeries.coeff Finsupp.single LinearMap.proj Pi.single
     Function.update Function.eval
  simp only [eq_rec_constant, Pi.zero_apply, dite_eq_ite, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,l2,↓reduceIte]
  rfl



noncomputable def Amice_iso_2: D(ℤ_[p],E)
 ≃ₐ[ℤ_[p]] PowerSeries.BoundedPowerSeries E where
   toFun a:={
     val :=PowerSeries.mk (Amice_iso a)
     property :=by
      rcases (Amice_iso a).2 with ⟨C,hs⟩
      use C
      simp only [coeff_mk]
      exact hs



   }
   map_add'  _ _:=by
       simp
       exact rfl
   map_mul' a b:=by
      simp only [Measure_mul, MulMemClass.mk_mul_mk, Subtype.mk.injEq]
      calc
       _= PowerSeries.mk (Amice_iso ((Convolution  a b))):=rfl
       _=_ :=(Amice_Mul _  _).symm
   invFun a := Amice_iso.symm (⟨⟨fun n=> coeff  E n a,continuous_of_discreteTopology⟩,
    by rcases a.2 with ⟨C,hs⟩
       use C
⟩)
   left_inv r :=by
     simp only [coeff_mk]
     ext f
     unfold Amice_iso LinearEquiv.symm
     simp only [Equiv.invFun_as_coe, Equiv.symm_symm, LinearEquiv.coe_toEquiv, LinearEquiv.coe_mk,
       LinearMap.coe_mk, AddHom.coe_mk,help_p]
     have (a :C(ℤ_[p],E)→ E)(f:C(ℤ_[p],E)) {x}{y}{z}: (⟨⟨ ⟨a,x⟩,y⟩ ,z⟩:D(ℤ_[p],E)) f = a f :=by
       exact rfl
     simp only[this]
     simp only[AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe]
     unfold LinearMap.inverse
     simp only [LinearMap.coe_mk, AddHom.coe_mk]
     unfold Amice_iso_1
     simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,help_p]
     exact dts f r

   right_inv  g :=by
     ext n
     simp only [LinearEquiv.apply_symm_apply, coeff_mk,help_p]
   commutes' r:=by
      rw[Subtype.eq_iff]
      exact Amice_commutes' r





section WeakTopo
noncomputable instance :TopologicalSpace (ℤ_[p]⟦X⟧) :=Ideal.adicTopology (Ideal.span {(p:ℤ_[p]⟦X⟧) ,X})
lemma continuous_toFun :  Continuous fun ( a: WeakDual ℤ_[p] (C(ℤ_[p],ℤ_[p])))
↦ PowerSeries.mk (Amice_iso a) :=by
  sorry
noncomputable def Amice_iso_3: ( WeakDual ℤ_[p] (C(ℤ_[p],ℤ_[p])))
 ≃ₜ  ℤ_[p]⟦X⟧ where
   toFun a :=Amice_iso_2 a
   invFun a :=Amice_iso_2.symm ⟨a,
    by use 1
       intro x y
       exact norm_le_one (p:=p) (((coeff ℤ_[p] x) a)- ((coeff ℤ_[p] y) a) )⟩
   left_inv r :=by
    simp only [Subtype.coe_eta, AlgEquiv.symm_apply_apply]

   right_inv  g :=by simp only [AlgEquiv.apply_symm_apply]
   continuous_toFun := sorry
   continuous_invFun := sorry
end WeakTopo
end PadicInt
