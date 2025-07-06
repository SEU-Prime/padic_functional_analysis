/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import PadicFunctionalAnalysis.Lemmas2
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LaurentSeries
/-!
# BoundedPowerSeries



## Main Definitions


## References
-/
set_option maxHeartbeats 0

open Finset Function Filter   PowerSeries LaurentSeries
noncomputable section



--BoundedPowerSeries
namespace PowerSeries
def BoundedPowerSeries( E: Type*)[NormedCommRing E][IsUltrametricDist E]:Subring E⟦X⟧ where
  carrier :={p| ∃ C, ∀ x y, dist (coeff E x p) (coeff  E y p) ≤ C}
  mul_mem' :=by
    intro a b ha hb
    choose a1 ha1 using ha
    choose b1 hb1 using hb
    use (‖coeff E 0 a‖ + abs a1)*(‖coeff E 0 b‖ + abs b1)
    intro m n
    simp only [NormedAddGroup.dist_eq, sub_eq_add_neg]
    have :=by
     simpa only [norm_neg, le_sup_iff] using
       (IsUltrametricDist.norm_add_le_max ((coeff E m) (a * b)) (-(coeff E n) (a * b)))
    rcases this with l1|l2
    refine Preorder.le_trans _ _ _ l1 ?_
    simp only[coeff_mul]
    rcases (eq_empty_or_nonempty (antidiagonal m)) with h1|h2
    rw[h1]
    simp only [sum_empty, norm_zero, coeff_zero_eq_constantCoeff]
    refine Right.mul_nonneg (Left.add_nonneg (norm_nonneg ((constantCoeff E) a)) (abs_nonneg a1))
     (Left.add_nonneg (norm_nonneg ((constantCoeff E) _)) (abs_nonneg _))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty h2 ?_
    intro i si
    refine Preorder.le_trans _ _ _ (norm_mul_le _ _) (mul_le_mul_of_nonneg (norm_le_norm_add_const_of_dist_le
      (Preorder.le_trans _ _ _ (ha1 _ _) (le_abs_self _))) (norm_le_norm_add_const_of_dist_le
       (Preorder.le_trans _ _ _ (hb1 _ _) (le_abs_self _))) (norm_nonneg ((coeff E i.1) a))
     (Left.add_nonneg (norm_nonneg ((coeff E 0) b)) (abs_nonneg b1)))
    refine Preorder.le_trans _ _ _ l2 ?_
    simp only[coeff_mul]
    rcases (eq_empty_or_nonempty (antidiagonal n)) with h1|h2
    rw[h1]
    simp only [sum_empty, norm_zero, coeff_zero_eq_constantCoeff]
    refine Right.mul_nonneg (Left.add_nonneg (norm_nonneg ((constantCoeff E) a)) (abs_nonneg a1))
     (Left.add_nonneg (norm_nonneg ((constantCoeff E) _)) (abs_nonneg _))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty h2 ?_
    intro i si
    refine Preorder.le_trans _ _ _ (norm_mul_le _ _) (mul_le_mul_of_nonneg (norm_le_norm_add_const_of_dist_le
      (Preorder.le_trans _ _ _ (ha1 _ _) (le_abs_self _))) (norm_le_norm_add_const_of_dist_le
       (Preorder.le_trans _ _ _ (hb1 _ _) (le_abs_self _))) (norm_nonneg ((coeff E i.1) a))
     (Left.add_nonneg (norm_nonneg ((coeff E 0) b)) (abs_nonneg b1)))



  one_mem' :=by
   simp only [Set.mem_setOf_eq, coeff_one]
   use ‖(1:E)‖
   intro x y
   rcases (eq_or_ne x 0) with j1|j2
   simp only [j1, ↓reduceIte]
   rcases (eq_or_ne y 0) with j1|j2
   simp only [j1, ↓reduceIte, dist_self, norm_nonneg]
   simp only [j2, ↓reduceIte, dist_zero_right, le_refl]
   simp only [j2, ↓reduceIte, dist_zero]
   rcases (eq_or_ne y 0) with j1|j2
   simp only [j1, ↓reduceIte,le_refl]
   simp only [j2, ↓reduceIte, norm_zero, norm_nonneg]

  add_mem' :=by
    intro a b ha hb
    choose l1 hl1 using add_bounded_of_bounded_of_bounded  ha hb
    simp only [Pi.add_apply] at hl1
    use l1
    simp only [map_add]
    exact hl1

  zero_mem' :=by
   use 0
   intro x y
   simp only [map_zero, dist_self, le_refl]
  neg_mem' :=by
   intro a ha
   choose a1 ha1 using ha
   use a1
   simp only [map_neg, dist_neg_neg]
   exact ha1


variable{E:Type*}[NormedCommRing E][IsUltrametricDist E]

/-lemma Boundedbuild (a:ℕ → E)(hc:∃ C, ∀ x y, dist (a x) (a y) ≤ C): PowerSeries.mk a ∈
BoundedPowerSeries E :=by
  use hc.choose
  simpa[coeff_mk] using Classical.choose_spec hc-/

def norm_mk : (BoundedPowerSeries E)≃+ (BoundedContinuousFunction ℕ E)where
  toFun a:={
  toFun :=(fun n => (coeff E n a))
  map_bounded' :=a.2


     }

  invFun r:=⟨PowerSeries.mk r.1.1,⟨(r.2).choose,by simpa[coeff_mk] using Classical.choose_spec r.2⟩⟩
  left_inv r:=by ext n; simp only [coeff_mk]
  right_inv r:=by
    ext n
    simp only [ContinuousMap.toFun_eq_coe,
    BoundedContinuousFunction.coe_toContinuousMap, coeff_mk]
    rfl
  map_add' a b :=by
    ext n
    simp only [Subring.coe_add, map_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
    rfl

instance :Norm (BoundedPowerSeries E)  where
  norm s:= ‖norm_mk s‖

@[simp]
theorem BoundedPowerSeries_norm_mk {n:ℕ}{s :(BoundedPowerSeries E)}: norm_mk s n
   =coeff E n s :=by rfl

@[simp]
theorem BoundedPowerSeries_zero : norm_mk (0:(BoundedPowerSeries E))  =0 :=by rfl

@[simp]
theorem BoundedPowerSeries_mk_zero {n}: norm_mk (0:(BoundedPowerSeries E)) n =0 :=by rfl

@[simp]
theorem BoundedPowerSeries_eq_zero_iff {s}: norm_mk (s)  =(0 :(BoundedContinuousFunction ℕ E))
 ↔ s=0 :=by
  constructor
  intro h1
  simp only at h1
  ext n
  simp only [ZeroMemClass.coe_zero, map_zero,←BoundedPowerSeries_norm_mk,h1,
   BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  intro hs
  rw[hs]
  simp only [BoundedPowerSeries_zero]



@[simp]
theorem BoundedPowerSeries_map_add {s t:(BoundedPowerSeries E)} :norm_mk (s+t)  =norm_mk s+ norm_mk t:=by rfl

@[simp]
theorem BoundedPowerSeries_map_sub {s t:(BoundedPowerSeries E)} :norm_mk (s-t)  =norm_mk s- norm_mk t:=by
 exact rfl

@[simp]
theorem BoundedPowerSeries_norm_eq {s:(BoundedPowerSeries E)} : ‖s‖  =‖norm_mk s‖:=by rfl

@[simp]
theorem BoundedPowerSeries_norm_zero : ‖(0:(BoundedPowerSeries E))‖  =0 :=by
  simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_zero, norm_zero]

@[simp]
theorem BoundedPowerSeries_norm_le (n:ℕ)(f:(BoundedPowerSeries E)): ‖coeff E  n f‖≤ ‖f‖ :=by
  simp only [BoundedPowerSeries_norm_eq,←BoundedPowerSeries_norm_mk]
  exact BoundedContinuousFunction.norm_coe_le_norm _ n


variable[NormMulClass E]


@[simp]
theorem norm_mul_le (a b : BoundedPowerSeries E): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [BoundedPowerSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro s
  simp only [BoundedPowerSeries_norm_mk, Subring.coe_mul,coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by
  simpa using  mul_le_mul_of_nonneg (α :=ℝ)  (norm_nonneg _) (norm_nonneg _) (
    Preorder.le_refl 0) (norm_nonneg _)) ?_
  intro i hs
  simp only [norm_mul]
  refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa[← BoundedPowerSeries_norm_mk] using
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk a) i.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← BoundedPowerSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk b) _





instance :NormedCommRing  (BoundedPowerSeries E) where
  norm a:=‖a‖
  dist a b :=‖a-b‖
  dist_self :=by simp only [sub_self, BoundedPowerSeries_norm_eq, BoundedPowerSeries_zero, norm_zero,
    implies_true]
  dist_comm x y:=by
   simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub]
   exact norm_sub_rev (norm_mk x) (norm_mk y)
  dist_triangle a b c:=by
    simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  edist_dist a b:=by
    simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub, ofReal_norm]
    exact rfl
  uniformity_dist :=by
    simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub, gt_iff_lt]
    exact rfl
  cobounded_sets :=by
    simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub, Bornology.ofBounded_cobounded,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    exact rfl
  eq_of_dist_eq_zero :=by
    simp only [BoundedPowerSeries_norm_eq, norm_eq_zero]
    intro a b hab
    rw[BoundedPowerSeries_eq_zero_iff] at hab
    calc
     _=(a-b)+b :=by ring
     _=0+b:=by rw[hab]
     _=_:=by simp only [zero_add]
  dist_eq a b:=by simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub]
  norm_mul_le a b:=by
    exact norm_mul_le a b


variable {R:Type*}[CommSemiring R][Algebra R E]
def Alg_map :E →+* (BoundedPowerSeries E)where
  toFun a:= {
    val :=(algebraMap  E E⟦X⟧) a
    property :=by
     use ‖a‖
     intro x y
     simp only [algebraMap_eq]
     rcases (eq_or_ne x 0) with j1|j2
     simp only [j1,coeff_zero_C]
     rcases (eq_or_ne y 0) with j1|j2
     simp only [j1,coeff_zero_C, dist_self, norm_nonneg,coeff_zero_C]
     simp only[coeff_ne_zero_C j2,dist_zero_right, le_refl]
     rcases (eq_or_ne y 0) with j1|j3
     simp only [j1,coeff_zero_C,coeff_ne_zero_C j2,dist_zero, le_refl]
     simp only[coeff_ne_zero_C j2,coeff_ne_zero_C j3,dist_self, norm_nonneg]

  }
  map_one' :=by
    simp only [algebraMap_eq, map_one]
    rfl
  map_mul' a b:=by
    simp only [algebraMap_eq, map_mul, MulMemClass.mk_mul_mk]
  map_zero' :=by
    simp only [algebraMap_eq, map_zero]
    rfl
  map_add' _ _:=by
    simp only [algebraMap_eq, map_add, AddMemClass.mk_add_mk]
instance: Algebra E (BoundedPowerSeries E) :=by
 refine RingHom.toAlgebra (Alg_map)

instance :Algebra R (BoundedPowerSeries E) :=by
    refine RingHom.toAlgebra (((algebraMap  E (BoundedPowerSeries E))).comp (algebraMap R E))

end PowerSeries

/-namespace LaurentSeries

--BoundedLaurentSeries
def BoundedLaurentSeries( E: Type*)[NormedCommRing E][IsUltrametricDist E]:Subring E⸨X⸩ where
  carrier :={p| ∃ C, ∀ x y, dist (p.coeff x) (p.coeff  y) ≤ C}
  mul_mem' :=by
    intro a b ha hb
    choose a1 ha1 using ha
    choose b1 hb1 using hb
    use (‖a.coeff 0‖ + abs a1)*(‖b.coeff 0‖ + abs b1)
    intro m n
    simp only [le_sup_iff,NormedAddGroup.dist_eq,Lean.Grind.CommRing.sub_eq_add_neg]
    have :=by
     simpa only [norm_neg, le_sup_iff] using
       (IsUltrametricDist.norm_add_le_max ((a * b).coeff m) (-((a * b).coeff n )))
    rcases this with l1|l2
    refine Preorder.le_trans _ _ _ l1 ?_
    simp only[HahnSeries.coeff_mul]
    rcases (eq_empty_or_nonempty (addAntidiagonal _ _ m)) with h1|h2
    rw[h1]
    simp only [sum_empty, norm_zero, coeff_zero_eq_constantCoeff]
    refine Right.mul_nonneg (Left.add_nonneg (norm_nonneg _) (abs_nonneg a1))
     (Left.add_nonneg (norm_nonneg _) (abs_nonneg _))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty h2 ?_
    intro i si
    refine Preorder.le_trans _ _ _ (norm_mul_le _ _) (mul_le_mul_of_nonneg (norm_le_norm_add_const_of_dist_le
      (Preorder.le_trans _ _ _ (ha1 _ _) (le_abs_self _))) (norm_le_norm_add_const_of_dist_le
       (Preorder.le_trans _ _ _ (hb1 _ _) (le_abs_self _))) (norm_nonneg _)
     (Left.add_nonneg (norm_nonneg _) (abs_nonneg b1)))
    refine Preorder.le_trans _ _ _ l2 ?_
    simp only[HahnSeries.coeff_mul]
    rcases (eq_empty_or_nonempty (addAntidiagonal _ _  n)) with h1|h2
    rw[h1]
    simp only [sum_empty, norm_zero, coeff_zero_eq_constantCoeff]
    refine Right.mul_nonneg (Left.add_nonneg (norm_nonneg _) (abs_nonneg a1))
     (Left.add_nonneg (norm_nonneg _) (abs_nonneg _))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty h2 ?_
    intro i si
    refine Preorder.le_trans _ _ _ (norm_mul_le _ _) (mul_le_mul_of_nonneg (norm_le_norm_add_const_of_dist_le
      (Preorder.le_trans _ _ _ (ha1 _ _) (le_abs_self _))) (norm_le_norm_add_const_of_dist_le
       (Preorder.le_trans _ _ _ (hb1 _ _) (le_abs_self _))) (norm_nonneg _)
     (Left.add_nonneg (norm_nonneg _) (abs_nonneg b1)))
  one_mem' :=by
   simp only [Set.mem_setOf_eq, coeff_one]
   use ‖(1:E)‖
   intro x y
   simp only [HahnSeries.coeff_one]
   rcases (eq_or_ne x 0) with j1|j2
   simp only [j1, ↓reduceIte]
   rcases (eq_or_ne y 0) with j1|j2
   simp only [j1, ↓reduceIte, dist_self, norm_nonneg]
   simp only [j2, ↓reduceIte, dist_zero_right, le_refl]
   simp only [j2, ↓reduceIte, dist_zero]
   rcases (eq_or_ne y 0) with j1|j2
   simp only [j1, ↓reduceIte,le_refl]
   simp only [j2, ↓reduceIte, dist_zero_right, le_refl,norm_zero, norm_nonneg]


  add_mem' :=by
    intro a b ha hb
    choose l1 hl1 using add_bounded_of_bounded_of_bounded  ha hb
    simp only [Pi.add_apply] at hl1
    use l1
    simp only [HahnSeries.coeff_add', Pi.add_apply]
    exact hl1

  zero_mem' :=by
   use 0
   intro x y
   simp only [HahnSeries.coeff_zero, dist_self, le_refl]
  neg_mem' :=by
   intro a ha
   choose a1 ha1 using ha
   use a1
   simp only [HahnSeries.coeff_neg', Pi.neg_apply, dist_neg_neg]
   exact ha1


variable{E:Type*}[NormedCommRing E][IsUltrametricDist E]


def norm_mk : (BoundedLaurentSeries E)→+(BoundedContinuousFunction ℤ E)where
  toFun a:={
  toFun :=a.1.1
  map_bounded' :=a.2}
  map_zero' :=by
    ext n
    simp only [ZeroMemClass.coe_zero, BoundedContinuousFunction.coe_zero, Pi.zero_apply]
    rfl
  map_add' _ _:=by
    ext n
    simp only [Subring.coe_add, HahnSeries.coeff_add', BoundedContinuousFunction.coe_add,
      Pi.add_apply]
    rfl


instance :Norm (BoundedLaurentSeries E)  where
  norm s:= ‖norm_mk s‖

@[simp]
theorem BoundedLaurentSeries_norm_mk {n}{s :(BoundedLaurentSeries E)}: norm_mk s n
   =s.1.coeff n:=rfl

@[simp]
theorem BoundedLaurentSeries_zero : norm_mk (0:(BoundedLaurentSeries E))  =0 :=by rfl

@[simp]
theorem BoundedLaurentSeries_mk_zero {n}: norm_mk (0:(BoundedLaurentSeries E)) n =0 :=by rfl

@[simp]
theorem BoundedLaurentSeries_eq_zero_iff {s}: norm_mk (s)  =(0 :(BoundedContinuousFunction ℤ E))
 ↔ s=0 :=by
  constructor
  intro h1
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
  ext n
  simp only [ZeroMemClass.coe_zero, HahnSeries.coeff_zero,←BoundedLaurentSeries_norm_mk,h1,
   BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  intro hs
  rw[hs]
  simp only [BoundedLaurentSeries_zero]



@[simp]
theorem BoundedLaurentSeries_map_add {s t:(BoundedLaurentSeries E)} :norm_mk (s+t)  =norm_mk s+ norm_mk t:=by rfl

@[simp]
theorem BoundedLaurentSeries_map_sub {s t:(BoundedLaurentSeries E)} :norm_mk (s-t)  =norm_mk s- norm_mk t:=by
  ext n
  simp only [BoundedLaurentSeries_norm_mk, AddSubgroupClass.coe_sub, HahnSeries.coeff_sub',
    Pi.sub_apply, BoundedContinuousFunction.coe_sub]

@[simp]
theorem BoundedLaurentSeries_norm_eq {s:(BoundedLaurentSeries E)} : ‖s‖  =‖norm_mk s‖:=by rfl

@[simp]
theorem BoundedLaurentSeries_norm_zero : ‖(0:(BoundedLaurentSeries E))‖  =0 :=by
  simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_zero, norm_zero]


variable[NormMulClass E]


@[simp]
theorem norm_mul_le (a b : BoundedLaurentSeries E): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [BoundedLaurentSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro s
  simp only [BoundedLaurentSeries_norm_mk, Subring.coe_mul,HahnSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by
  simpa using  mul_le_mul_of_nonneg (α :=ℝ)  (norm_nonneg _) (norm_nonneg _) (
    Preorder.le_refl 0) (norm_nonneg _)) ?_
  intro i hs
  simp only [Set.top_eq_univ, norm_mul]
  refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa[← BoundedPowerSeries_norm_mk] using
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk a) i.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← BoundedPowerSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk b) _





instance :NormedCommRing  (BoundedLaurentSeries E) where
  norm a:=‖a‖
  dist a b :=‖a-b‖
  dist_self :=by simp only [sub_self, BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_zero,
    norm_zero, implies_true]
  dist_comm x y:=by
   simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_map_sub]
   exact norm_sub_rev (norm_mk x) (norm_mk y)
  dist_triangle a b c:=by
    simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  edist_dist a b:=by
    simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_map_sub, ofReal_norm]
    exact rfl
  uniformity_dist :=by
    simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_map_sub, gt_iff_lt]
    exact rfl
  cobounded_sets :=by
    simp only [BoundedLaurentSeries_norm_eq, BoundedLaurentSeries_map_sub, Bornology.ofBounded_cobounded,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    exact rfl
  eq_of_dist_eq_zero :=by
    simp only [BoundedLaurentSeries_norm_eq, norm_eq_zero]
    intro a b hab
    rw[BoundedLaurentSeries_eq_zero_iff] at hab
    calc
     _=(a-b)+b :=by ring
     _=0+b:=by rw[hab]
     _=_:=by simp only [zero_add]
  dist_eq a b:=by simp only [BoundedPowerSeries_norm_eq, BoundedPowerSeries_map_sub]
  norm_mul_le a b:=by
    exact norm_mul_le a b

end LaurentSeries-/
