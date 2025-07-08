/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.CocompactMap
import Mathlib.RingTheory.HahnSeries.Multiplication
import PadicFunctionalAnalysis.Lemmas2
import PadicFunctionalAnalysis.BoundedSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module
/-!
# Adic Series



## Main Definitions


## References
-/


open Finset Function Filter Metric
noncomputable section


@[ext]
structure AdicSeries ( E: Type*)
 [NormedCommRing E] where

  coeff : ℤ → E
  Zero_AtBot' : Tendsto (coeff) (atBot) (nhds 0)
  map_bounded' : ∃ C, ∀ x y, dist (coeff x) (coeff y) ≤ C


namespace AdicSeries

section Zero

variable {E : Type*}[NormedCommRing E]

lemma help_p (f:ℤ→ E){b:Continuous f}{c: ∃ C, ∀ x y, dist (f x) (f y) ≤ C} (n:ℤ):
(⟨⟨f,b⟩,c⟩:(BoundedContinuousFunction ℤ E)) n= f n:=by exact rfl

theorem coeff_injective : Injective (coeff : AdicSeries  E → ℤ → E) :=
  fun _ _ => AdicSeries.ext

@[simp]
theorem coeff_inj {x y :AdicSeries  E} : x.coeff = y.coeff ↔ x = y :=
  coeff_injective.eq_iff

/-- The support of a Hahn series is just the set of indices whose coefficients are nonzero.
  Notably, it is well-founded. -/


@[simp]
theorem isZero_AtBot (x : AdicSeries  E) :Tendsto (x.coeff) (atBot) (nhds 0) := x.Zero_AtBot'


lemma isPWO_to_ZeroAtBot (f:ℤ → E)( hf :(Function.support f).IsPWO):
Tendsto f (atBot) (nhds 0) :=by
  let I:=(⟨f,hf⟩: HahnSeries ℤ  E)
  rw[NormedAddCommGroup.tendsto_atBot]
  intro s hs
  use I.order-1
  intro g hg
  have :=HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one hg)
  have:I.coeff g= f g :=rfl
  rw[← this,(HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one hg))]
  simp only [sub_self, norm_zero, gt_iff_lt]
  exact hs



instance : Zero (AdicSeries  E) :=
  ⟨{  coeff := 0
      Zero_AtBot' :=tendsto_const_nhds
      map_bounded' :=by
        use 0
        intro x y
        simp only [Pi.zero_apply, dist_self, le_refl]

}⟩

instance : Inhabited (AdicSeries E) :=
  ⟨0⟩

instance [Subsingleton E] : Subsingleton (AdicSeries  E) :=
  ⟨fun _ _ => AdicSeries.ext (by subsingleton)⟩

@[simp]
theorem coeff_zero {a : ℤ} : (0 : AdicSeries  E).coeff a = 0 :=
  rfl

@[simp]
theorem coeff_fun_eq_zero_iff {x : AdicSeries  E} : x.coeff = 0 ↔ x = 0 :=
  coeff_injective.eq_iff' rfl

theorem ne_zero_of_coeff_ne_zero {x : AdicSeries  E} {g : ℤ} (h : x.coeff g ≠ 0) : x ≠ 0 :=
  mt (fun x0 => (x0.symm ▸ coeff_zero : x.coeff g = 0)) h




@[simp]
lemma mk_eq_zero (f : ℤ → E) (h)(s) : AdicSeries.mk f h s = 0 ↔ f = 0 := by
  simp_rw [AdicSeries.ext_iff, funext_iff, coeff_zero, Pi.zero_apply]



open Classical in
def single (a : ℤ) : ZeroHom E (AdicSeries E) where
  toFun r :=
    { coeff := Pi.single a r
      Zero_AtBot' :=isPWO_to_ZeroAtBot _ ((Set.isPWO_singleton a).mono Pi.support_single_subset)
      map_bounded':=by
        use ‖r‖
        intro x y
        unfold Pi.single update
        simp only [eq_rec_constant, Pi.zero_apply, dite_eq_ite]
        rcases (eq_or_ne x a) with h1|h2
        simp only [h1, ↓reduceIte]
        rcases (eq_or_ne y a) with h1|h3
        simp only [h1, ↓reduceIte, dist_self, norm_nonneg]
        simp only [h3, ↓reduceIte, dist_zero_right, le_refl]
        simp only [h2, ↓reduceIte]
        rcases (eq_or_ne y a) with h1|h3
        simp only [h1, ↓reduceIte, dist_zero, le_refl]
        simp only [h3, ↓reduceIte, dist_self, norm_nonneg]

}
  map_zero' := AdicSeries.ext (Pi.single_zero _)

variable {a b : ℤ} {r : E}

@[simp]
theorem coeff_single_same (a : ℤ) (r : E) : (single a r).coeff a = r := by
  unfold single
  simp only [ZeroHom.coe_mk, Pi.single_eq_same]


@[simp]
theorem coeff_single_of_ne (h : b ≠ a) : (single a r).coeff b = 0 := by
  unfold single Pi.single update
  simp only [ZeroHom.coe_mk]
  exact (Ne.dite_eq_right_iff fun h_1 a ↦ h h_1).mpr h
open Classical in
theorem coeff_single : (single a r).coeff b = if b = a then r else 0 := by
  split_ifs with h <;> simp [h]


theorem single_eq_zero : single a (0 : E) = 0 :=
  (single a).map_zero

theorem single_injective (a : ℤ) : Function.Injective (single a : E → AdicSeries  E) :=
  fun r s rs => by rw [← coeff_single_same a r, ← coeff_single_same a s, rs]

theorem single_ne_zero (h : r ≠ 0) : single a r ≠ 0 := fun con =>
  h (single_injective a (con.trans single_eq_zero.symm))

@[simp]
theorem single_eq_zero_iff {a : ℤ} {r : E} : single a r = 0 ↔ r = 0 :=
  map_eq_zero_iff _ <| single_injective a

/-@[simp]
protected lemma map_single {R: Type*}[NormedCommRing R]
 [IsUltrametricDist R](f : ZeroHom R E) : (single a r).map f = single a (f r) := by
  ext g
  by_cases h : g = a <;> simp [h]-/

end Zero

section Add
variable {E : Type*}[NormedCommRing E]

instance : Add (AdicSeries E) where
  add x y :=
    { coeff := x.coeff + y.coeff
      Zero_AtBot' := by simpa only [add_zero] using (Zero_AtBot' x).add (Zero_AtBot' _)
      map_bounded':=add_bounded_of_bounded_of_bounded  x.3 y.3 }

instance : AddMonoid (AdicSeries E) where
  zero := 0
  add := (· + ·)
  nsmul := nsmulRec
  add_assoc x y z := by
    ext
    apply add_assoc
  zero_add x := by
    ext
    apply zero_add
  add_zero x := by
    ext
    apply add_zero

@[simp]
theorem coeff_add' {x y : AdicSeries E} : (x + y).coeff = x.coeff + y.coeff :=
  rfl

@[simp]
theorem coeff_add {x y : AdicSeries E} {a} : (x + y).coeff a = x.coeff a + y.coeff a :=
  rfl


@[simp]
theorem coeff_nsmul {x  : AdicSeries E} {n : ℕ} : (n • x).coeff = n • x.coeff := by
  induction n with
  | zero => simp
  | succ n ih => simp only [add_nsmul,coeff_add', ih, one_nsmul, one_smul]

/-- `single` as an additive monoid/group homomorphism -/
@[simps!]
def single.addMonoidHom (a:ℤ) : E →+ AdicSeries E :=
  { single a with
    map_add' := fun x y => by
      ext b
      by_cases h : b = a <;> simp [h] }

/-- `coeff g` as an additive monoid/group homomorphism -/
@[simps]
def coeff.addMonoidHom (g : ℤ) : AdicSeries E →+ E where
  toFun f := f.coeff g
  map_zero' := coeff_zero
  map_add' _ _ := coeff_add

instance : AddCommMonoid (AdicSeries E) :=
  { inferInstanceAs (AddMonoid (AdicSeries E)) with
    add_comm := fun x y => by
      ext
      apply add_comm }

@[simp]
theorem coeff_sum {α :Type*} {s : Finset α} {x : α → AdicSeries E} (g : ℤ) :
    (∑ i ∈ s, x i).coeff g = ∑ i ∈ s, (x i).coeff g :=
  cons_induction rfl (fun i s his hsum => by rw [sum_cons, sum_cons, coeff_add, hsum]) s

instance : Neg (AdicSeries E) where
  neg x :=
    { coeff := fun a => -x.coeff a
      Zero_AtBot' :=by simpa only [neg_zero] using (Zero_AtBot' x).neg
      map_bounded':=by
        let ⟨b, hb⟩ := x.3
        use b
        intro s y
        simp only [dist_neg_neg]
        exact hb _ _
        }


instance : AddGroup (AdicSeries E) :=
  { inferInstanceAs (AddMonoid (AdicSeries E)) with
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      ext
      apply neg_add_cancel }

@[simp]
theorem coeff_neg' {x : AdicSeries E} : (-x).coeff = -x.coeff :=
  rfl


theorem coeff_neg {x : AdicSeries E} {a} : (-x).coeff a = -x.coeff a :=
  rfl


@[simp]
theorem coeff_sub' {x y :AdicSeries E} : (x - y).coeff = x.coeff - y.coeff := by
  ext
  simp [sub_eq_add_neg]



theorem coeff_sub {x y : AdicSeries E} {a} : (x - y).coeff a = x.coeff a - y.coeff a := by
  simp

end Add

instance {E:Type*}[NormedCommRing E] : AddCommGroup (AdicSeries E) :=
  { inferInstanceAs (AddCommMonoid (AdicSeries E)),
    inferInstanceAs (AddGroup (AdicSeries E)) with }


section SMulZeroClass

variable{R E :Type*}[Zero R][PseudoMetricSpace R]
[NormedCommRing E][SMulWithZero R E] [ContinuousConstSMul R E]
[IsBoundedSMul R E]
instance : SMul R (AdicSeries E) :=
  ⟨fun r x =>
    { coeff := r • x.coeff
      Zero_AtBot' :=by simpa [smul_zero] using (Zero_AtBot' x).const_smul r
      map_bounded':=by
       let ⟨b, hb⟩ := x.3
       use dist r 0 * b
       intro s y
       refine (dist_smul_pair r (x.1 s) (x.1 y)).trans ?_
       gcongr
       apply hb

         }⟩

@[simp]
theorem coeff_smul {r : R} {x : AdicSeries E} {a} : (r • x).coeff a = r • x.coeff a :=
  rfl

instance : SMulZeroClass R (AdicSeries E) :=
  { inferInstanceAs (SMul R (AdicSeries E)) with
    smul_zero := by
      intro
      ext
      simp only [coeff_smul, coeff_zero, smul_zero]}


def norm_mk : (AdicSeries E)→ (BoundedContinuousFunction ℤ E):=
fun a=> {
  toFun :=a.1
  map_bounded' :=a.3
}

instance :Norm (AdicSeries E)  where
  norm s:= ‖norm_mk s‖



@[simp]
theorem AdicSeries_norm_mk {n:ℤ}{s :(AdicSeries E)}: norm_mk s n  =s.coeff n :=by rfl

@[simp]
theorem AdicSeries_zero : norm_mk (0:(AdicSeries E))  =0 :=by rfl

@[simp]
theorem AdicSeries_mk_zero {n}: norm_mk (0:(AdicSeries E)) n =0 :=by rfl

@[simp]
theorem AdicSeries_eq_zero_iff {s}: norm_mk (s)  =(0 :(BoundedContinuousFunction ℤ E))
 ↔ s=0 :=by
  constructor
  intro h1
  simp only at h1
  ext n
  simp only [← AdicSeries_norm_mk, h1, BoundedContinuousFunction.coe_zero, Pi.ofNat_apply,
    AdicSeries_zero]
  intro hs
  rw[hs]
  simp only [AdicSeries_zero]



@[simp]
theorem AdicSeries_map_add {s t:(AdicSeries E)} :norm_mk (s+t)  =norm_mk s+ norm_mk t:=by rfl

@[simp]
theorem AdicSeries_map_sub {s t:(AdicSeries E)} :norm_mk (s-t)  =norm_mk s- norm_mk t:=by
 exact Eq.symm (Mathlib.Tactic.Ring.sub_pf rfl rfl)

@[simp]
theorem AdicSeries_norm_eq {s:(AdicSeries E)} : ‖s‖  =‖norm_mk s‖:=by rfl

@[simp]
theorem AdicSeries_norm_zero : ‖(0:(AdicSeries E))‖  =0 :=by
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]

@[simp]
theorem AdicSeries_norm_le (n:ℤ)(f:(AdicSeries E)): ‖f.coeff n‖≤ ‖f‖ :=by
  simp only [AdicSeries_norm_eq,←AdicSeries_norm_mk]
  exact BoundedContinuousFunction.norm_coe_le_norm f.norm_mk n

@[simp]
theorem AdicSeries_norm_eq_zero  {s:(AdicSeries E)} : ‖norm_mk s‖= 0 ↔  s=0 :=by
 constructor
 intro g
 simpa using (norm_eq_zero.mp g)
 intro g
 rw[g]
 simp only [AdicSeries_zero, norm_zero]

end SMulZeroClass


section DistribMulAction
variable{E :Type*}[NormedCommRing E]

instance instIsCentralScalar {R : Type*} [Zero R] [SMulWithZero R E][PseudoMetricSpace R]
[SMulWithZero R E] [ContinuousConstSMul R E] [IsBoundedSMul R E] [SMulWithZero Rᵐᵒᵖ E]
    [ContinuousConstSMul R E] [IsCentralScalar R E] : IsCentralScalar R (AdicSeries E) :=
  ⟨fun a b =>by ext n ;simp⟩

instance instSMulWithZero {R : Type*} [Zero R] [SMulWithZero R E]
 [PseudoMetricSpace R][IsBoundedSMul R E]   [ContinuousConstSMul R E] : SMulWithZero R (AdicSeries E) :=
    { toSMulZeroClass := instSMulZeroClass, zero_smul r:= by ext n ;simp }

instance instMulActionWithZero  {R : Type*} [MonoidWithZero R] [MulActionWithZero R E]
    [PseudoMetricSpace R][IsBoundedSMul R E]    [ContinuousConstSMul R E] : MulActionWithZero R (AdicSeries E) where
      __ :=instSMulWithZero
      one_smul r:= by ext n ;simp
      mul_smul r j d:= by
        ext n
        simp only [coeff_smul,mul_smul]

instance instModule  {R : Type*} [Semiring R] [Module R E]
  [PseudoMetricSpace R][IsBoundedSMul R E]      [ContinuousConstSMul R E] : Module R (AdicSeries E)where
      __ :=instMulActionWithZero
      smul_add _ _ _ :=by ext _;simp only [coeff_smul, coeff_add, smul_add]
      add_smul _ _ _ :=by ext _; simp only [coeff_smul, coeff_add,add_smul]
      zero_smul _:=by ext _;simp only [zero_smul, coeff_zero]


variable {R : Type*} [Semiring R] [Module R E] [ContinuousConstSMul R E] [PseudoMetricSpace R][IsBoundedSMul R E]
/-- `single` as a linear map -/
@[simps]
def single.linearMap (a :ℤ) : E →ₗ[R] (AdicSeries E) :=
  { single.addMonoidHom a with
    map_smul' r s:=by
      ext b
      simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      addMonoidHom_apply_coeff, RingHom.id_apply, coeff_smul]
      unfold Pi.single update
      simp only [eq_rec_constant, Pi.zero_apply, dite_eq_ite, smul_ite, smul_zero]
      }

/-- `coeff g` as a linear map -/
@[simps]
def coeff.linearMap (g :ℤ) : (AdicSeries E)→ₗ[R]  E :=
  { coeff.addMonoidHom g with map_smul' := fun _ _ => by simp only [ZeroHom.toFun_eq_coe,
    AddMonoidHom.toZeroHom_coe, addMonoidHom_apply, coeff_smul, RingHom.id_apply] }


end DistribMulAction

section Mul


variable {E:Type*}[NormedCommRing E]



instance : One (AdicSeries E) :=
  ⟨single 0 1⟩

open Classical in
@[simp]
theorem coeff_one  {a} :
    (1 : AdicSeries E).coeff a = if a = 0 then 1 else 0 :=
  coeff_single

@[simp]
theorem single_zero_one  : single 0 (1:E) = 1 :=
  rfl

variable [IsUltrametricDist E]

lemma IsUltrametricDist.Nonarchimedean {α : Type*} {F : α → E} {t : ℝ } {s : Finset α} :
    s.Nonempty → (∀ i ∈ s, ‖F i‖  < t) →  ‖(∑ i ∈ s, F i)‖  < t := by
  classical
    refine s.induction_on (by rintro ⟨-, ⟨⟩⟩) ?_
    rintro a S haS IH - ht
    by_cases hs : S.Nonempty
    · rw [Finset.sum_insert haS]
      exact
        lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _ )
          (max_lt (ht a (Finset.mem_insert_self a S))
            (IH hs fun b hb ↦ ht b (Finset.mem_insert_of_mem hb)))
    · simp_all




variable [NormMulClass E]


instance : Mul (AdicSeries E) where
  mul x y:={
    coeff n:= ∑' a :(Set.addAntidiagonal ⊤ ⊤ n) ,x.coeff a.1.1* y.coeff a.1.2
    Zero_AtBot' :=by
      rcases (Or.symm (gt_or_eq_of_le ( norm_nonneg (norm_mk x)))) with l1|l2
      rw[AdicSeries_norm_eq_zero] at l1
      simp only [Set.top_eq_univ, l1, coeff_zero, zero_mul, tsum_zero, tendsto_const_nhds_iff]
      rcases (Or.symm (gt_or_eq_of_le ( norm_nonneg (norm_mk y)))) with l1|l3
      rw[AdicSeries_norm_eq_zero] at l1
      simp only [Set.top_eq_univ, l1, coeff_zero, mul_zero, tsum_zero, tendsto_const_nhds_iff]

      have a:=x.2
      have b:=y.2
      rw[NormedAddCommGroup.tendsto_atBot] at a b ⊢
      intro s hs
      choose  N hn using (a ((s/2)/(‖norm_mk y‖)) (div_pos (half_pos hs) (l3)))
      choose  M hm using (b ((s/2)/(‖norm_mk x‖)) (div_pos (half_pos hs) (l2)))
      use (N+M)
      intro l hl
      simp only [sub_zero]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (M:=E) (le_of_lt
       (half_pos hs)) ?_) (div_two_lt_of_pos hs)
      intro s
      rcases s with ⟨⟨s1,s2⟩,ts2,ts3,ts4⟩
      simp only [norm_mul]
      simp only[←ts4] at hl
      rcases (le_or_le_of_add_le_add hl) with t1|t2
      rw[Eq.symm (IsUnit.div_mul_cancel (Ne.isUnit (Ne.symm (ne_of_lt l3))) (s / 2))]
      refine mul_le_mul_of_nonneg (α :=ℝ) (le_of_lt (by simpa using (hn s1 t1))) (by simpa
      using (AdicSeries_norm_le (E:=E) s2 y)) (norm_nonneg (x.coeff s1)) (norm_nonneg _)
      rw[Eq.symm (mul_div_cancel₀ (s / 2) (Ne.symm (ne_of_lt l2)) )]
      refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa using (AdicSeries_norm_le (E:=E) s1 x))
       (le_of_lt (by simpa using (hm s2 t2))) (norm_nonneg _) (div_nonneg (le_of_lt (half_pos hs)) (norm_nonneg _))

    map_bounded' :=by
      have (n:ℤ):‖ ∑' a :(Set.addAntidiagonal ⊤ ⊤ n) ,x.coeff a.1.1* y.coeff a.1.2‖ ≤ ‖norm_mk x‖*‖norm_mk y‖:=by
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (M:=E)
         (Left.mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
        intro s
        simp only [Set.top_eq_univ, norm_mul]
        refine mul_le_mul_of_nonneg (α :=ℝ) (by simpa using (AdicSeries_norm_le (E:=E) _ _)) (by simpa
           using (AdicSeries_norm_le (E:=E) _ _)) (norm_nonneg _) (norm_nonneg _)
      use ‖norm_mk x‖*‖norm_mk y‖
      intro s1 s2
      rw[NormedAddGroup.dist_eq,sub_eq_add_neg]
      refine le_trans' ?_ (IsUltrametricDist.norm_add_le_max _ _ )
      simp only [ norm_neg, sup_le_iff]
      exact ⟨this _,this _⟩


 }

@[simp]
theorem coeff_mul {x y : (AdicSeries E)} {a} :
    (x * y).coeff a =
    ∑' a :(Set.addAntidiagonal ⊤ ⊤ a) ,x.coeff a.1.1* y.coeff a.1.2:=
  rfl

@[simp]
theorem coeff_mul_comm {x y : (AdicSeries E)} {a} :
    (x * y).coeff a = (y*x).coeff a:=by
    simp only[coeff_mul]
    refine Equiv.tsum_eq_tsum_of_support ?_ fun s ↦ ?_
    refine Set.BijOn.equiv (fun n =>(⟨⟨n.1.2,n.1.1⟩,⟨trivial,⟨trivial, by simpa [add_comm] using n.2.2⟩⟩⟩
    :(Set.univ.addAntidiagonal Set.univ a))) ?_
    constructor
    · intro s hs
      simp at hs
      simp
      exact id (And.symm hs)
    constructor
    · intro a ha b sb ns
      simp_all
      refine Set.AddAntidiagonal.eq_of_snd_eq_snd ns.1
    intro t hs
    simp_all
    use t.1.2
    use t.1.1
    constructor
    · exact id (And.symm hs)
    use (by simpa [add_comm] using t.2.2)
    simp only [Set.top_eq_univ, Prod.mk.eta, Subtype.coe_eta]
    unfold Set.BijOn.equiv
    simp only [Set.top_eq_univ, Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply]
    ring

theorem coeff_single_mul_add {r : E} {a  b }
    {x: (AdicSeries E)} : (single b r * x).coeff (a + b) = r * x.coeff a := by
  simp only[coeff_mul]
  unfold single Pi.single update
  simp only [ eq_rec_constant, Pi.zero_apply, dite_eq_ite, ZeroHom.coe_mk,
  ite_mul, zero_mul,Set.top_eq_univ]
  have :Function.support  (fun a : (Set.univ.addAntidiagonal Set.univ (a+b)) ↦
   if a.1.1 = b then (r * x.coeff a.1.2) else 0)  ⊆ ({(⟨⟨b,a⟩,⟨trivial,⟨trivial, Int.add_comm _ _⟩⟩⟩
    :(Set.univ.addAntidiagonal Set.univ (a+b))) }  : Finset
    (Set.univ.addAntidiagonal Set.univ (a+b))) :=by
      intro c hc
      simp_all
      refine Set.AddAntidiagonal.eq_of_fst_eq_fst (by simpa using hc.1)
  simpa[sum_singleton, ↓reduceIte] using (tsum_eq_sum' ( this))

@[simp]
theorem coeff_mul_single_add {r : E} {a  b }
    {x: (AdicSeries E)} : (x * single b r).coeff (a + b) = x.coeff a * r := by
     rw[mul_comm,coeff_mul_comm, coeff_single_mul_add]

@[simp]
theorem coeff_mul_single_zero {r : E} {a }
    {x: (AdicSeries E)} :
    (x * single 0 r).coeff a = x.coeff a * r := by rw [← add_zero a, coeff_mul_single_add, add_zero]

@[simp]
theorem coeff_single_zero_mul {r : E} {a } {x: (AdicSeries E)}  :
    ((single 0 r) * x).coeff a = r * x.coeff a := by
  rw [← add_zero a, coeff_single_mul_add, add_zero]

@[simp]
theorem single_zero_mul_eq_smul {r : E}  {x: (AdicSeries E)} :
    single 0 r * x = r • x := by
  ext
  exact coeff_single_zero_mul



@[simp]
theorem single_mul {r s: E}  {a b} :
    single a r * single b s = single (a+b) (r*s) := by
  ext n
  simp only [coeff_mul]
  rcases ( eq_or_ne n (a + b)) with l1|l2
  simp only[l1,coeff_single_same]
  rw[l1]
  calc
   _= ∑ a_1 ∈ ({ ( ⟨⟨a,b⟩,⟨by simp,⟨by simp,rfl⟩⟩⟩ : (Set.addAntidiagonal ⊤ ⊤ (a+b)))}:Finset _),
     ((single a) r).coeff (a_1).1.1 * ((single b) s).coeff (a_1).1.2 :=by
     refine tsum_eq_sum' (α:=E) ?_
     intro n sn
     simp only [Set.top_eq_univ, coe_singleton, Set.mem_singleton_iff]
     simp only [Set.top_eq_univ, support_mul, Set.mem_inter_iff, mem_support, ne_eq] at sn
     refine Set.AddAntidiagonal.eq_of_snd_eq_snd ?_
     simp only [Set.top_eq_univ]
     by_contra sb
     exact sn.2 (coeff_single_of_ne sb)
   _=_ :=by simp only [Set.top_eq_univ, sum_singleton, coeff_single_same]
  simp only [coeff_single_of_ne l2]
  calc
   (∑' a_1 :(Set.addAntidiagonal ⊤ ⊤ n) , ((single a) r).coeff (a_1).1.1 * ((single b) s).coeff (a_1).1.2)
     = ∑' a :(Set.addAntidiagonal ⊤ ⊤ n) ,0 :=by
      refine tsum_congr ?_
      intro c
      simp only [Set.top_eq_univ, mul_eq_zero]
      have:¬ c.1.1=a∨¬ c.1.2=b :=by
        by_contra sf
        simp only [Set.top_eq_univ, not_or, Decidable.not_not] at sf
        exact l2 (by calc
           _= c.1.1+c.1.2 :=by rw[c.2.2.2]
           _=_:=by rw[sf.1,sf.2])
      rcases this with j1|j2
      simp only [(coeff_single_of_ne (r:=r) j1),true_or]
      simp only [(coeff_single_of_ne (r:=s) j2),or_true]
   _=0 :=by simp only [Set.top_eq_univ, tsum_zero]



omit [NormMulClass E]
variable [CompleteSpace E]



lemma Summable_of_addAntidiagonal (n : ℤ) {f g : ℤ → E}
    (hf : Tendsto f atBot (nhds 0)) (hg : Tendsto g atBot (nhds 0))
    (hf_2: ∃ C, ∀ x y, dist (f x) (f y) ≤ C)(hg_2: ∃ C, ∀ x y, dist (g x) (g y) ≤ C):
    Summable (fun a : (Set.univ.addAntidiagonal Set.univ n) ↦ f a.val.1 * g a.val.2) := by
  let e : ℤ ≃ (Set.univ.addAntidiagonal Set.univ n) :=
  { toFun := fun x₀ ↦ (⟨(x₀, n - x₀),by simp only [Set.mem_addAntidiagonal, Set.mem_univ, add_sub_cancel, and_self] ⟩ :(Set.univ.addAntidiagonal Set.univ n) ),
    invFun := fun pair_in_S ↦ pair_in_S.val.1,
    left_inv := fun x₀ ↦ by simp,
    right_inv := fun pair_in_S ↦ by
      apply Subtype.ext
      rcases pair_in_S with ⟨⟨l1,l2⟩,l3⟩
      simp only [Prod.mk.injEq, true_and]
      simp at l3
      rw[← l3]
      simp only [add_sub_cancel_left]}
  rw [←  Equiv.summable_iff e ]
  have: (fun a : (Set.univ.addAntidiagonal Set.univ n) ↦ f a.val.1 * g a.val.2) ∘ e =
  (fun (x₀ : ℤ) => f x₀ * g (n - x₀)) :=by
   unfold e
   ext n
   simp only [Equiv.coe_fn_mk, Function.comp_apply]
  simp only [this]
  rw[summable_iff_vanishing_norm]
  intro ε hs
  rw[NormedAddCommGroup.tendsto_atBot] at hf hg
  rcases (Or.symm (gt_or_eq_of_le ( norm_nonneg (⟨⟨g,continuous_of_discreteTopology⟩,hg_2⟩
   :(BoundedContinuousFunction ℤ E))))) with l1|l3
  have: g=0 :=by
    ext n
    simp only [← help_p (b := continuous_of_discreteTopology) (c := hg_2) g n, norm_eq_zero.mp l1,
      BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  simp only [this, Pi.zero_apply, mul_zero, sum_const_zero, norm_zero]
  use (Ioo 1 2)
  intro s sz
  exact hs
  rcases (Or.symm (gt_or_eq_of_le ( norm_nonneg (⟨⟨f,continuous_of_discreteTopology⟩,hf_2⟩
   :(BoundedContinuousFunction ℤ E))))) with l1|l2
  have: f=0 :=by
    ext n
    simp only [← help_p (b := continuous_of_discreteTopology) (c := hf_2) f n, norm_eq_zero.mp l1,
      BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  simp only [this, Pi.zero_apply, zero_mul, sum_const_zero, norm_zero]
  use (Ioo 1 2)
  intro s sz
  exact hs
  choose  N1 hN1 using (hf (ε/‖(⟨⟨g,continuous_of_discreteTopology⟩,hg_2⟩:(BoundedContinuousFunction ℤ E))‖)
  (div_pos hs l3))
  choose  N2 hN2 using (hg (ε/‖(⟨⟨f,continuous_of_discreteTopology⟩,hf_2⟩:(BoundedContinuousFunction ℤ E))‖)
  (div_pos hs l2))
  simp at hN1 hN2
  use (Ioo N1 (n-N2))
  intro t ht
  rcases (Finset.eq_empty_or_nonempty t) with j1|j2
  · rw[j1]
    simp only [Finset.sum_empty, norm_zero]
    exact hs
  refine IsUltrametricDist.Nonarchimedean j2 ?_
  intro k jk
  have : ¬ k ∈ (Ioo N1 (n-N2)) :=by exact Disjoint.notMem_of_mem_left_finset ht jk
  simp only [mem_Ioo, not_and, not_lt, tsub_le_iff_right] at this
  rcases (Decidable.em (N1 < k)) with j1|j2
  have s1:n-k≤ N2 :=by exact Int.sub_left_le_of_le_add (this j1)
  have s2:‖f k * g (n - k)‖ ≤ ‖f k‖  * ‖ g (n - k)‖ :=by exact norm_mul_le (f k) (g (n - k))
  refine lt_of_le_of_lt (norm_mul_le _ _ ) ?_
  rw[Eq.symm (mul_div_cancel₀ (ε ) (Ne.symm (ne_of_lt l2)) ),
   ←help_p (b := continuous_of_discreteTopology) (c := hf_2) f _]
  refine mul_lt_mul' ( BoundedContinuousFunction.norm_coe_le_norm _ k)
    (hN2 (n-k) (Int.sub_left_le_of_le_add (this j1))) (norm_nonneg _) l2
  simp only [not_lt] at j2
  refine lt_of_le_of_lt (norm_mul_le _ _ ) ?_
  rw[Eq.symm (IsUnit.div_mul_cancel (Ne.isUnit (Ne.symm (ne_of_lt l3))) (ε)),
   ←help_p (b := continuous_of_discreteTopology) (c := hg_2) g _]
  refine
   mul_lt_mul_of_nonneg_of_pos (hN1 k j2) (BoundedContinuousFunction.norm_coe_le_norm _ _)
     (norm_nonneg _) l3


variable [NormMulClass E]

instance: Distrib ((AdicSeries E)) :=
  { inferInstanceAs (Mul _),
    inferInstanceAs (Add _) with
    left_distrib := fun x y z => by
      ext n
      simp only[coeff_add,coeff_mul]
      rw[← Summable.tsum_add]
      refine tsum_congr ?_
      intro b
      ring
      exact Summable_of_addAntidiagonal  n  x.2 y.2 x.3 y.3
      exact Summable_of_addAntidiagonal  n x.2 z.2 x.3 z.3
    right_distrib  x y z:=by
      ext n
      simp only[coeff_add,coeff_mul]
      rw[← Summable.tsum_add]
      refine tsum_congr ?_
      intro b
      ring
      exact Summable_of_addAntidiagonal  n x.2 z.2 x.3 z.3
      exact Summable_of_addAntidiagonal  n y.2 z.2 y.3 z.3
  }

@[simp]
theorem left_distrib : ∀ (x y z : AdicSeries E), x * (y + z) = x * y + x * z:=LeftDistribClass.left_distrib

@[simp]
theorem right_distrib : ∀ (x y z : AdicSeries E),
 (x + y) * z = x * z + y * z :=RightDistribClass.right_distrib






private theorem mul_assoc' (x y z : (AdicSeries E)) :
    x * y * z = x * (y * z) := by
  ext n
  simp only[coeff_mul]
  rw[tsum_congr (fun b => by refine Eq.symm (Summable.tsum_mul_right (z.coeff b.1.2) (Summable_of_addAntidiagonal _ x.2 y.2 x.3 y.3))),
   ]
  have: ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   x.coeff (a.1).1 * (∑' (a_1 : (Set.addAntidiagonal ⊤ ⊤ a.1.2)), y.coeff (a_1.1).1 * z.coeff (a_1.1).2)
    =∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
    ∑' (a_1 : (Set.addAntidiagonal ⊤ ⊤ a.1.2)), x.coeff (a.1).1 * y.coeff (a_1.1).1 * z.coeff (a_1.1).2 :=by
       refine tsum_congr (fun b => by simpa [mul_assoc] using (Eq.symm
         (Summable.tsum_mul_left (x.coeff b.1.1) (Summable_of_addAntidiagonal _ y.2 z.2 y.3 z.3))))
  rw[this]
  sorry

instance : NonUnitalNonAssocSemiring (AdicSeries E) :=
  { inferInstanceAs (AddCommMonoid (AdicSeries E)),
    inferInstanceAs (Distrib (AdicSeries E)) with
    zero_mul := fun _ => by
      ext
      simp [coeff_mul]
    mul_zero := fun _ => by
      ext
      simp [coeff_mul] }

instance : NonUnitalSemiring (AdicSeries E) :=
  { inferInstanceAs (NonUnitalNonAssocSemiring (AdicSeries E)) with
    mul_assoc := mul_assoc' }

instance : NonAssocSemiring (AdicSeries E) :=
  { AddMonoidWithOne.unary,
    inferInstanceAs (NonUnitalNonAssocSemiring (AdicSeries E)) with
    one_mul := fun x => by
      ext
      exact coeff_single_zero_mul.trans (one_mul _)
    mul_one := fun x => by
      ext
      exact coeff_mul_single_zero.trans (mul_one _) }

instance  : Semiring (AdicSeries E) :=
  { inferInstanceAs (NonAssocSemiring (AdicSeries E)),
    inferInstanceAs (NonUnitalSemiring (AdicSeries E)) with }

instance : NonUnitalCommSemiring (AdicSeries E) where
  __ : NonUnitalSemiring (AdicSeries E) := inferInstance
  mul_comm x y := by
    ext n
    rw[coeff_mul_comm]

instance  : CommSemiring (AdicSeries E) :=
  { inferInstanceAs (NonUnitalCommSemiring (AdicSeries E)),
    inferInstanceAs (Semiring (AdicSeries E)) with }

instance  : NonUnitalNonAssocRing (AdicSeries E) :=
  { inferInstanceAs (NonUnitalNonAssocSemiring (AdicSeries E)),
    inferInstanceAs (AddGroup (AdicSeries E)) with }

instance: NonUnitalRing (AdicSeries E) :=
  { inferInstanceAs (NonUnitalNonAssocRing (AdicSeries E)),
    inferInstanceAs (NonUnitalSemiring (AdicSeries E)) with }

instance : NonAssocRing (AdicSeries E) :=
  { inferInstanceAs (NonUnitalNonAssocRing (AdicSeries E)),
    inferInstanceAs (NonAssocSemiring (AdicSeries E)) with }

instance: Ring (AdicSeries E) :=
  { inferInstanceAs (Semiring (AdicSeries E)),
    inferInstanceAs (AddCommGroup (AdicSeries E)) with }

instance  : NonUnitalCommRing (AdicSeries E) :=
  { inferInstanceAs (NonUnitalCommSemiring (AdicSeries E)),
    inferInstanceAs (NonUnitalRing (AdicSeries E)) with }

instance : CommRing (AdicSeries E) :=
  { inferInstanceAs (CommSemiring (AdicSeries E)),
    inferInstanceAs (Ring (AdicSeries E)) with }

@[simps]
def single_zero.ringMap  : E →+* (AdicSeries E) :=
  { single.addMonoidHom 0 with
    map_one' :=rfl
    map_mul' a  b :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, single_mul, add_zero]
    map_zero'  :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, map_zero]

      }

end Mul


section BoundedSeriesEmbadding

variable{ E :Type*}[NormedCommRing E]







variable[IsUltrametricDist E][NormMulClass E]


@[simp]
theorem norm_mul_le (a b : AdicSeries E): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro s
  simp only [AdicSeries_norm_mk,AdicSeries.coeff_mul]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by
  simpa using  mul_le_mul_of_nonneg (α :=ℝ)  (norm_nonneg _) (norm_nonneg _) (
    Preorder.le_refl 0) (norm_nonneg _)) ?_
  intro i
  simp only [Set.top_eq_univ, norm_mul]
  refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa[← AdicSeries_norm_mk] using
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk a) i.1.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← AdicSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk b) i.1.2


theorem ISPWO : {x:ℤ| x≥ 0}.IsPWO :=by
 refine Set.IsWF.isPWO  (BddBelow.isWF (bddBelow_def.mpr ?_))
 use 0
 intro y sy
 exact (by simpa only [ge_iff_le, Set.mem_setOf_eq] using sy)
variable [CompleteSpace E]
#check tsum_eq_zero_of_not_summable
def BoundedSeriesEmbadding : PowerSeries.BoundedPowerSeries E →+* AdicSeries E where
  toFun f:= {
    coeff n:= if n < 0 then 0 else PowerSeries.coeff E n.natAbs f
    Zero_AtBot' := by
     rw[NormedAddCommGroup.tendsto_atBot]
     intro s hs
     use (-1)
     intro x sx
     have: x<0 :=by exact Int.lt_of_le_sub_one sx
     simp only [sub_zero,this,↓reduceIte, norm_zero, gt_iff_lt]
     exact hs

    map_bounded' := by
      use ‖f‖+‖f‖
      intro x y
      rcases ( Decidable.em (x < 0)) with h1|h2
      simp only [h1, ↓reduceIte, dist_zero]
      rcases ( Decidable.em (y < 0)) with h1|h3
      simp only [h1, ↓reduceIte, norm_zero, PowerSeries.BoundedPowerSeries_norm_eq,
        nonneg_add_self_iff, norm_nonneg]
      simp only [h3, ↓reduceIte]
      refine  le_trans'  ?_ (PowerSeries.BoundedPowerSeries_norm_le (E:=E) _ _ )
      simp only [PowerSeries.BoundedPowerSeries_norm_eq, le_add_iff_nonneg_right, norm_nonneg]
      simp only [h2, ↓reduceIte]
      rcases ( Decidable.em (y < 0)) with h1|h3
      simp only [h1, ↓reduceIte, dist_zero_right]
      refine  le_trans'  ?_ (PowerSeries.BoundedPowerSeries_norm_le (E:=E) _ _ )
      simp only [PowerSeries.BoundedPowerSeries_norm_eq, le_add_iff_nonneg_right, norm_nonneg]
      simp only [h3, ↓reduceIte, NormedAddGroup.dist_eq,sub_eq_add_neg]
      refine  le_trans'  ?_ (norm_add_le _ _ )
      simpa [norm_neg] using (add_le_add (PowerSeries.BoundedPowerSeries_norm_le (E:=E) _ _ )
      (PowerSeries.BoundedPowerSeries_norm_le (E:=E) _ _ ))
  }
  map_one' :=by
   ext n
   simp only [OneMemClass.coe_one, PowerSeries.coeff_one, Int.natAbs_eq_zero, coeff_one,
     ite_eq_right_iff, right_eq_ite_iff]
   intro x y
   exact False.elim ((Int.ne_of_lt x) y)
  map_mul' f g:=by
    ext n
    rcases ( Decidable.em (n < 0)) with h1|h2
    simp only [h1, ↓reduceIte, coeff_mul, mul_ite, mul_zero, ite_mul, zero_mul,]
    rw[←tsum_zero (α :=E) (β:=(Set.addAntidiagonal ⊤ ⊤  n))]
    refine tsum_congr ?_
    intro s
    have: s.1.1+s.1.2<0 := by
     rw[s.2.2.2]
     exact h1
    have:s.1.1<0∨ s.1.2<0 :=by exact lt_or_lt_of_add_lt_add this
    rcases this with j1|j2
    simp only [Set.top_eq_univ, tsum_zero, j1, ↓reduceIte, ite_self]
    simp only [Set.top_eq_univ, j2, ↓reduceIte, tsum_zero]
    have: (f*g).1=f.1*g.1 :=by exact rfl

    simp only[this,h2, ↓reduceIte, coeff_mul, mul_ite, mul_zero, ite_mul, zero_mul,PowerSeries.coeff_mul]
    have(a :ℤ× ℤ ): Decidable  (a∈ (Set.addAntidiagonal ⊤ ⊤ n)) :=Classical.propDecidable
     (a ∈ (Set.addAntidiagonal ⊤ ⊤ n))

    have l1 :  ∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),( if a.1.2 < 0 then 0
       else if a.1.1 < 0 then (0:E) else ((PowerSeries.coeff E a.1.1.natAbs) f.1
        *(PowerSeries.coeff E a.1.2.natAbs) ↑g)) =∑' ( a  :ℤ× ℤ  ),( if a.1<0  then 0 else if a.2<0 then 0 else
        if a∈ (Set.addAntidiagonal ⊤ ⊤ n)
         then ((PowerSeries.coeff E a.1.natAbs) f.1
        *(PowerSeries.coeff E a.2.natAbs) g.1) else (0:E) ) :=by
        refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
        refine Set.BijOn.equiv (fun x => x.1) ?_
        · constructor
          · intro a fa
            simp only [Set.top_eq_univ, mem_support, ne_eq, ite_eq_left_iff, not_lt, mul_eq_zero,
              Classical.not_imp, not_or] at fa
            simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
              mem_support, ne_eq, ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero,
              Classical.not_imp, not_or]
            exact ⟨fa.2.1,⟨fa.1,⟨a.2.2.2,fa.2.2⟩⟩⟩
          · constructor
            · exact Set.injOn_subtype_val
            · intro a ha
              simp only [Set.top_eq_univ, Set.mem_image, mem_support, ne_eq, ite_eq_left_iff,
                not_lt, mul_eq_zero, Classical.not_imp, not_or, Subtype.exists,
                Set.mem_addAntidiagonal, Set.mem_univ, true_and, exists_and_left, exists_prop,
                exists_eq_right_right]
              simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
                mem_support, ne_eq, ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero,
                Classical.not_imp, not_or] at ha
              exact ⟨⟨ha.2.1,⟨ha.1,ha.2.2.2⟩⟩,ha.2.2.1⟩

        · unfold Set.BijOn.equiv
          rcases x with ⟨⟨x,j1⟩,j2⟩
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and] at j1
          simp only [Set.top_eq_univ, mem_support, ne_eq, ite_eq_left_iff, mul_eq_zero,
            Classical.not_imp, not_or] at j2
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ,
            Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, j2.2.1, ↓reduceIte, j2.1, j1,
            and_self]





    rw[l1]
    have:  ∑ p ∈ antidiagonal n.natAbs, (PowerSeries.coeff E p.1) ↑f * (PowerSeries.coeff E p.2) ↑g
     = ∑ a∈ addAntidiagonal ISPWO ISPWO (n.natAbs:ℤ), ( if a.1<0  then 0 else if a.2<0 then 0 else
        if a∈ (Set.addAntidiagonal ⊤ ⊤ n)
         then ((PowerSeries.coeff E a.1.natAbs) f.1
        *(PowerSeries.coeff E a.2.natAbs) g.1) else (0:E) )  :=by
          refine sum_bij' (fun a ha ↦ ⟨a.1,a.2⟩ ) (fun a ha ↦ ⟨a.1.natAbs,a.2.natAbs⟩ )
           (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
          simp only [ge_iff_le, mem_addAntidiagonal, Set.mem_setOf_eq, Nat.cast_nonneg, true_and]
          simp only [mem_antidiagonal] at ha
          rw[← ha,Nat.cast_add]
          simp only [ge_iff_le, Int.natCast_natAbs, mem_addAntidiagonal, Set.mem_setOf_eq] at ha
          simp only [mem_antidiagonal]
          refine Int.ofNat_inj.mp ?_
          simp only [Nat.cast_add,Int.natAbs_of_nonneg ha.1,Int.natAbs_of_nonneg ha.2.1,ha.2.2,Int.natCast_natAbs]
          simp only [Int.natAbs_cast, Prod.mk.eta]
          refine Prod.ext_iff.mpr ?_
          constructor
          simp only [ge_iff_le, Int.natCast_natAbs, mem_addAntidiagonal, Set.mem_setOf_eq] at ha
          simp only [Int.natCast_natAbs, abs_eq_self]
          exact ha.1
          simp only [ge_iff_le, Int.natCast_natAbs, mem_addAntidiagonal, Set.mem_setOf_eq] at ha
          simp only [Int.natCast_natAbs, abs_eq_self]
          exact ha.2.1
          simp only [mem_antidiagonal, ← Int.ofNat_inj, Nat.cast_add] at ha
          simp only [Int.not_ofNat_neg, ↓reduceIte, Set.top_eq_univ, Int.natCast_natAbs,
            Set.mem_addAntidiagonal, Set.mem_univ, ha,Int.natAbs_cast,
             abs_of_nonneg (by simpa only [not_lt] using h2),and_self, ↓reduceIte]

    rw[this,eq_comm]
    refine tsum_eq_sum' ?_
    intro s sg
    simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and, mem_support, ne_eq,
      ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or] at sg
    simp only [ge_iff_le, Int.natCast_natAbs, mem_coe, mem_addAntidiagonal, Set.mem_setOf_eq]
    have :|n|=n :=by
     refine abs_of_nonneg ?_
     rw[← sg.2.2.1]
     refine Int.add_nonneg sg.1 sg.2.1
    rw[this]
    exact ⟨sg.1 ,⟨sg.2.1,sg.2.2.1⟩⟩

  map_zero' :=by
    ext n
    simp only [ZeroMemClass.coe_zero, map_zero, ite_self, coeff_zero]
  map_add' a b:=by
    ext n
    simp only [Subring.coe_add, map_add, coeff_add]
    rcases ( Decidable.em (n < 0)) with h1|h2
    simp only [h1, ↓reduceIte, add_zero]
    simp only [h2, ↓reduceIte]
#check HahnSeries.coeff_mul

@[simp]
theorem BoundedSeriesEmbadding_mul (f g:(PowerSeries.BoundedPowerSeries E)): BoundedSeriesEmbadding (f*g)=
BoundedSeriesEmbadding (f)*(BoundedSeriesEmbadding (g)):=by
  exact RingHom.map_mul BoundedSeriesEmbadding f g


theorem Injective_Embadding :Function.Injective (BoundedSeriesEmbadding (E:=E)) :=by
  intro a1 a2 hab
  ext n
  simpa[RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.not_ofNat_neg n, ↓reduceIte,
    Int.natAbs_cast] using (congrFun (congrArg coeff hab) n)

instance :Algebra (PowerSeries.BoundedPowerSeries E)
  (AdicSeries E) :=RingHom.toAlgebra BoundedSeriesEmbadding

instance : Coe (PowerSeries.BoundedPowerSeries E) (AdicSeries E) :=
  ⟨BoundedSeriesEmbadding⟩



end BoundedSeriesEmbadding


section  Algebra
variable{ E :Type*}[NormedCommRing E][IsUltrametricDist E][CompleteSpace E][NormMulClass E]
{R : Type*} [CommRing R][PseudoMetricSpace R][Algebra R E][IsBoundedSMul R E]



instance :IsScalarTower E (AdicSeries E) (AdicSeries E) where
  smul_assoc a b c:=by
   ext n
   simp only [smul_eq_mul, coeff_mul, coeff_smul,mul_assoc]
   refine Summable.tsum_mul_left a (Summable_of_addAntidiagonal n b.2 c.2 b.3 c.3)


#check Summable.tsum_const_smul



instance :Algebra R (AdicSeries E) :=by
  refine Algebra.ofModule ?_ ?_
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.smul_mul_assoc]
  refine  Summable.tsum_const_smul a (Summable_of_addAntidiagonal n b.2 c.2 b.3 c.3)
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.mul_smul_comm]
  refine Summable.tsum_const_smul a (Summable_of_addAntidiagonal n b.2 c.2 b.3 c.3)

@[simp]
theorem Algbra_map_equiv {e:E}: single 0 e =algebraMap _ _ e :=by
  unfold algebraMap Algebra.algebraMap  instAlgebra
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  ext n
  simp only [coeff_smul, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact coeff_single


instance : IsScalarTower R E (AdicSeries E)where
  smul_assoc a b c:=by
   ext n
   simp only [coeff_smul, smul_eq_mul, Algebra.smul_mul_assoc]

@[simp]
theorem Algbra_map_equiv' {r :R}: single 0 (algebraMap _ E r) =algebraMap _ _ r :=by
  simp only[Algbra_map_equiv]
  exact Eq.symm (IsScalarTower.algebraMap_apply R E (AdicSeries E) r)

end Algebra



end AdicSeries
