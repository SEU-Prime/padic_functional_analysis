/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang , Hanliu Jiang
-/
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Set.MulAntidiagonal
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.CocompactMap
import Mathlib.RingTheory.HahnSeries.Multiplication
import PadicFunctionalAnalysis.Lemmas2
import Mathlib.Topology.Algebra.InfiniteSum.Module
import PadicFunctionalAnalysis.PadicField
/-!
# Adic Series



## Main Definitions


## References
-/


open Finset Function Filter Metric PowerSeries Polynomial
open ValuativeRel

open scoped WithZero
noncomputable section


@[ext]
structure AdicSeries (K : Type*) [NormedCommRing K] where
  coeff : ℤ → K
  Zero_AtBot' : Tendsto (coeff) (atBot) (nhds 0)

namespace AdicSeries

section Zero

variable {K : Type*}[NormedCommRing K]

theorem coeff_injective : Injective (coeff : AdicSeries K → ℤ → K) :=
  fun _ _ => AdicSeries.ext

@[simp]
theorem coeff_inj {x y :AdicSeries K} : x.coeff = y.coeff ↔ x = y :=
  coeff_injective.eq_iff

@[simp]
theorem isZero_AtBot (x : AdicSeries K) :Tendsto (x.coeff) (atBot) (nhds 0) := x.Zero_AtBot'


lemma isPWO_to_ZeroAtBot (f: ℤ → K)( hf : (Function.support f).IsPWO):
Tendsto f (atBot) (nhds 0) :=by
  let I:=(⟨f,hf⟩: HahnSeries ℤ K)
  rw[NormedAddCommGroup.tendsto_atBot]
  intro s hs
  use I.order-1
  intro g hg
  have := HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one hg)
  have : I.coeff g = f g :=rfl
  rw[← this,(HahnSeries.coeff_eq_zero_of_lt_order (Int.lt_of_le_sub_one hg))]
  simp only [sub_self, norm_zero, gt_iff_lt]
  exact hs



instance : Zero (AdicSeries K) :=⟨{
  coeff := 0
  Zero_AtBot' :=tendsto_const_nhds }⟩

instance : Inhabited (AdicSeries K) :=
  ⟨0⟩

instance [Subsingleton K] : Subsingleton (AdicSeries K) :=
  ⟨fun _ _ => AdicSeries.ext (by subsingleton)⟩

@[simp]
theorem coeff_zero {a : ℤ} : (0 : AdicSeries K).coeff a = 0 :=
  rfl

@[simp]
theorem coeff_fun_eq_zero_iff {x : AdicSeries K} : x.coeff = 0 ↔ x = 0 :=
  coeff_injective.eq_iff' rfl

theorem ne_zero_of_coeff_ne_zero {x : AdicSeries K} {g : ℤ} (h : x.coeff g ≠ 0) : x ≠ 0 :=
  mt (fun x0 => (x0.symm ▸ coeff_zero : x.coeff g = 0)) h

@[simp]
lemma mk_eq_zero (f : ℤ → K) (h) : AdicSeries.mk f h = 0 ↔ f = 0 := by
  simp_rw [AdicSeries.ext_iff, funext_iff, coeff_zero, Pi.zero_apply]



open Classical in
def single (a : ℤ) : ZeroHom K (AdicSeries K) where
  toFun r :=
    { coeff := Pi.single a r
      Zero_AtBot' :=isPWO_to_ZeroAtBot _ ((Set.isPWO_singleton a).mono Pi.support_single_subset)
}
  map_zero' := AdicSeries.ext (Pi.single_zero _)

variable {a b : ℤ} {r : K}

@[simp]
theorem coeff_single_same (a : ℤ) (r : K) : (single a r).coeff a = r := by
  simp [single,ZeroHom.coe_mk, Pi.single_eq_same]


@[simp]
theorem coeff_single_of_ne (h : b ≠ a) : (single a r).coeff b = 0 := by
  unfold single Pi.single Function.update
  simp only [ZeroHom.coe_mk]
  exact (Ne.dite_eq_right_iff fun h_1 a ↦ h h_1).mpr h

open Classical in
theorem coeff_single : (single a r).coeff b = if b = a then r else 0 := by
  split_ifs with h <;> simp [h]

theorem single_eq_zero : single a (0 : K) = 0 :=
  (single a).map_zero

theorem single_injective (a : ℤ) : Function.Injective (single a : K → AdicSeries K) :=
  fun r s rs => by rw [← coeff_single_same a r, ← coeff_single_same a s, rs]

theorem single_ne_zero (h : r ≠ 0) : single a r ≠ 0 := fun con =>
  h (single_injective a (con.trans single_eq_zero.symm))

@[simp]
theorem single_eq_zero_iff {a : ℤ} {r : K} : single a r = 0 ↔ r = 0 :=
  map_eq_zero_iff _ <| single_injective a

/-@[simp]
protected lemma map_single {R: Type*}[NormedCommRing R]
 [IsUltrametricDist R](f : ZeroHom R E) : (single a r).map f = single a (f r) := by
  ext g
  by_cases h : g = a <;> simp [h]-/

end Zero

section Add
variable {K : Type*}[NormedCommRing K]

instance : Add (AdicSeries K) where
  add x y :=
    { coeff := fun n => x.coeff n + y.coeff n
      Zero_AtBot' := by
        change Tendsto (fun n => x.coeff n + y.coeff n) atBot (nhds 0)
        simpa only [add_zero] using (Zero_AtBot' x).add (Zero_AtBot' y)
 }

instance : AddMonoid (AdicSeries K) where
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
theorem coeff_add' {x y : AdicSeries K} : (x + y).coeff = x.coeff + y.coeff :=
  rfl

@[simp]
theorem coeff_add {x y : AdicSeries K} {a} : (x + y).coeff a = x.coeff a + y.coeff a :=
  rfl


@[simp]
theorem coeff_nsmul {x  : AdicSeries K} {n : ℕ} : (n • x).coeff = n • x.coeff := by
  induction n with
  | zero => simp
  | succ n ih => simp only [add_nsmul,coeff_add', ih,  one_smul]

/-- `single` as an additive monoid/group homomorphism -/
@[simps!]
def single.addMonoidHom (a:ℤ) : K →+ AdicSeries K :=
  { single a with
    map_add' := fun x y => by
      ext b
      by_cases h : b = a <;> simp [h] }

/-- `coeff g` as an additive monoid/group homomorphism -/
@[simps]
def coeff.addMonoidHom (g : ℤ) : AdicSeries K →+ K where
  toFun f := f.coeff g
  map_zero' := coeff_zero
  map_add' _ _ := coeff_add




instance : AddCommMonoid (AdicSeries K) :=
  { add_comm := fun x y => by
      ext
      apply add_comm }

@[simp]
theorem coeff_sum {α :Type*} {s : Finset α} {x : α → AdicSeries K} (g : ℤ) :
    (∑ i ∈ s, x i).coeff g = ∑ i ∈ s, (x i).coeff g :=
  cons_induction rfl (fun i s his hsum => by rw [sum_cons, sum_cons, coeff_add, hsum]) s

instance : Neg (AdicSeries K) where
  neg x := {
  coeff := fun a => -x.coeff a
  Zero_AtBot' :=by simpa only [neg_zero] using (Zero_AtBot' x).neg }


instance : AddGroup (AdicSeries K) :=
  { zsmul := zsmulRec
    neg_add_cancel := fun x => by
      ext
      apply neg_add_cancel }

@[simp]
theorem coeff_neg' {x : AdicSeries K} : (-x).coeff = -x.coeff :=
  rfl


theorem coeff_neg {x : AdicSeries K} {a} : (-x).coeff a = -x.coeff a :=
  rfl


@[simp]
theorem coeff_sub' {x y :AdicSeries K} : (x - y).coeff = x.coeff - y.coeff := by
  ext
  simp [sub_eq_add_neg]



theorem coeff_sub {x y : AdicSeries K} {a} : (x - y).coeff a = x.coeff a - y.coeff a := by
  simp

end Add

instance {K : Type*} [NormedCommRing K] : AddCommGroup (AdicSeries K) :=
  {  }


section Mul

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*)
variable [NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]
variable [IsUltrametricDist K]

instance : SMul 𝒪[K] (AdicSeries 𝒪[K]) :=
  ⟨fun r x =>
    { coeff := fun n => r • x.coeff n
      Zero_AtBot' := by
        change Tendsto (fun n => r • x.coeff n) atBot (nhds 0)
        simpa only [smul_zero] using (Zero_AtBot' x).const_smul r
         }⟩

@[simp]
theorem coeff_smul {r : 𝒪[K]} {x : AdicSeries 𝒪[K]} {a} : (r • x).coeff a =
  r • x.coeff a :=
  rfl

instance : SMulZeroClass 𝒪[K] (AdicSeries 𝒪[K]) :=
  { smul_zero := by
      intro
      ext
      simp only [coeff_smul, coeff_zero, smul_zero]}

instance :  SMulWithZero 𝒪[K] (AdicSeries 𝒪[K]) :=
  { zero_smul := by
      intro
      ext
      simp[coeff_smul, coeff_zero]}

instance : MulActionWithZero 𝒪[K] (AdicSeries 𝒪[K]) where
  smul_zero := smul_zero
  zero_smul _ := zero_smul (𝒪[K]) _
  one_smul r:= by ext n ;simp
  mul_smul r j d:= by
    ext n
    simp only [coeff_smul,mul_smul]

instance : Module 𝒪[K] (AdicSeries 𝒪[K]) where
  smul_zero := smul_zero
  smul_add _ _ _ :=by ext _;simp only [coeff_smul, coeff_add, smul_add]
  add_smul _ _ _ :=by ext _; simp only [coeff_smul, coeff_add,add_smul]
  zero_smul _:=by ext _;simp only [zero_smul, coeff_zero]


instance : SMul ℤ_[p] (AdicSeries 𝒪[K]) :=
  ⟨fun r x =>
    { coeff := fun n => r • x.coeff n
      Zero_AtBot' := by
        change Tendsto (fun n => r • x.coeff n) atBot (nhds 0)
        simpa only [smul_zero] using (Zero_AtBot' x).const_smul r
         }⟩

@[simp]
theorem coeff_smul' {r : ℤ_[p]} {x : AdicSeries 𝒪[K]} {a} : (r • x).coeff a =
  r • x.coeff a :=
  rfl

instance : SMulZeroClass ℤ_[p] (AdicSeries 𝒪[K]) :=
  { smul_zero := by
      intro
      ext
      simp only [coeff_smul', coeff_zero, smul_zero]}

instance :  SMulWithZero ℤ_[p] (AdicSeries 𝒪[K]) :=
  { zero_smul := by
      intro
      ext
      simp[coeff_smul', coeff_zero]}

instance : MulActionWithZero ℤ_[p] (AdicSeries 𝒪[K]) where
  smul_zero := smul_zero
  zero_smul _ := zero_smul (ℤ_[p]) _
  one_smul r:= by ext n ;simp
  mul_smul r j d:= by
    ext n
    simp only [coeff_smul',mul_smul]

instance : Module ℤ_[p] (AdicSeries 𝒪[K]) where
  smul_zero := smul_zero
  zero_smul _ := zero_smul (ℤ_[p]) _
  smul_add _ _ _ :=by ext _;simp only [coeff_smul', coeff_add, smul_add]
  add_smul _ _ _ :=by ext _; simp only [coeff_smul', coeff_add,add_smul]


@[simps]
def single.linearMap (a :ℤ) : 𝒪[K] →ₗ[ℤ_[p]] (AdicSeries 𝒪[K]) :=
  { single.addMonoidHom a with
    map_smul' r s:=by
      ext b
      simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
      addMonoidHom_apply_coeff, RingHom.id_apply, coeff_smul']
      unfold Pi.single Function.update
      simp only [eq_rec_constant, Pi.zero_apply, dite_eq_ite, smul_ite, smul_zero]
      }

/-- `coeff g` as a linear map -/
@[simps]
def coeff.linearMap (g :ℤ) : AdicSeries 𝒪[K] →ₗ[ℤ_[p]] 𝒪[K] :=
  { coeff.addMonoidHom g with map_smul' := fun _ _ => by simp only [ZeroHom.toFun_eq_coe,
    AddMonoidHom.toZeroHom_coe, addMonoidHom_apply, coeff_smul', RingHom.id_apply] }

def norm_mk : AdicSeries 𝒪[K] → BoundedContinuousFunction ℤ 𝒪[K] :=
fun a => {
  toFun :=a.1
  map_bounded' := ⟨1,fun x y => by simpa only[NormedAddGroup.dist_eq]
    using PadicField.val_int_le_one K _⟩
}

instance :Norm (AdicSeries 𝒪[K])  where
  norm s:= ‖norm_mk _ s‖

@[simp]
theorem AdicSeries_norm_mk {n:ℤ}{s : AdicSeries 𝒪[K]}: norm_mk _ s n  =s.coeff n := by rfl

@[simp]
theorem AdicSeries_zero : norm_mk _ (0 : AdicSeries 𝒪[K]) = 0 := by rfl

@[simp]
theorem AdicSeries_mk_zero {n}: norm_mk _ (0 : AdicSeries 𝒪[K]) n = 0 := by rfl

@[simp]
theorem AdicSeries_eq_zero_iff {s}: norm_mk _ s  = (0 : BoundedContinuousFunction ℤ 𝒪[K])
 ↔ s = 0 :=by
  constructor
  intro h1
  ext n
  simp only [← AdicSeries_norm_mk, h1, BoundedContinuousFunction.coe_zero, Pi.ofNat_apply,
    AdicSeries_zero]
  intro hs
  rw[hs]
  simp only [AdicSeries_zero]



@[simp]
theorem AdicSeries_map_add {s t : AdicSeries 𝒪[K]} :norm_mk _ (s + t) = norm_mk _ s
+ norm_mk _ t:=by rfl

@[simp]
theorem AdicSeries_map_sub {s t : AdicSeries 𝒪[K]} :norm_mk _ (s - t) = norm_mk _ s -
norm_mk _ t := by
  refine BoundedContinuousFunction.ext_iff.mpr fun x => ?_
  simp

@[simp]
theorem AdicSeries_norm_eq {s : AdicSeries 𝒪[K]} : ‖s‖ = ‖norm_mk _ s‖:=by rfl

@[simp]
theorem AdicSeries_norm_zero : ‖(0 : AdicSeries 𝒪[K])‖ = 0 :=by
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]

@[simp]
theorem AdicSeries_norm_le_one  (f : AdicSeries 𝒪[K]) : ‖f‖ ≤ 1 :=by
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk]
  exact PadicField.val_int_le_one K (f.coeff x)


@[simp]
theorem AdicSeries_norm_le (n : ℤ) (f : AdicSeries 𝒪[K]) : ‖f.coeff n‖ ≤ ‖f‖ :=by
  simp only [AdicSeries_norm_eq,←AdicSeries_norm_mk]
  exact BoundedContinuousFunction.norm_coe_le_norm f.norm_mk n

@[simp]
theorem AdicSeries_norm_eq_single {a} {b : 𝒪[K]}: ‖single a b‖ = ‖b‖ :=by
  apply le_antisymm
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk, AdicSeries.coeff_single]
  rcases eq_or_ne x a with j1 | j2
  simp[j1]
  simp[j2]
  nth_rw 1 [show b = (single a b).coeff a by simp only [coeff_single_same]]
  refine AdicSeries_norm_le K _ _

@[simp]
theorem AdicSeries_smul  {a : 𝒪[K]} (f : AdicSeries 𝒪[K]): ‖a • f‖ = ‖a‖ * ‖f‖ :=by
  apply le_antisymm
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk, coeff_smul, smul_eq_mul, norm_mul]
  refine mul_le_mul (by simp) (by simpa using AdicSeries_norm_le K x f) (norm_nonneg _) (norm_nonneg _)
  rcases (Decidable.lt_or_eq_of_le' (norm_nonneg a)) with j1 | j2
  refine (le_mul_inv_iff₀' j1).mp ?_
  nth_rw 1 [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_
  simp only [AdicSeries_norm_mk]
  refine (le_mul_inv_iff₀' j1).mpr ?_
  rw[← norm_mul, ← smul_eq_mul, ← coeff_smul]
  exact AdicSeries_norm_le K x (a • f)
  simp[norm_eq_zero.mp j2]


@[simp]
theorem AdicSeries_norm_eq_zero  {s : AdicSeries 𝒪[K]} : ‖norm_mk _ s‖ = 0 ↔ s = 0 :=by
 constructor
 intro g
 simpa using (norm_eq_zero.mp g)
 intro g
 rw[g]
 simp only [AdicSeries_zero, norm_zero]

instance : One (AdicSeries 𝒪[K]) :=
  ⟨single 0 1⟩

open Classical in
@[simp]
theorem coeff_one  {a} : (1 : AdicSeries 𝒪[K]).coeff a = if a = 0 then 1 else 0 :=
  coeff_single

@[simp]
theorem single_zero_one  : single 0 (1:𝒪[K]) = 1 :=
  rfl


instance : Mul (AdicSeries 𝒪[K]) where
  mul x y:={
    coeff n:= ∑' a : (Set.antidiagonal ⊤ ⊤ n) , x.coeff a.1.1 * y.coeff a.1.2
    Zero_AtBot' :=by
      rcases (Or.symm (lt_or_eq_of_le (norm_nonneg (norm_mk _ x)))) with l1|l2
      have l1:=id (Eq.symm l1)
      rw[AdicSeries_norm_eq_zero] at l1
      simp only [Set.top_eq_univ, l1, coeff_zero, zero_mul, tsum_zero, tendsto_const_nhds_iff]
      rcases (Or.symm (lt_or_eq_of_le (norm_nonneg (norm_mk _ y)))) with l1|l3
      have l1:=id (Eq.symm l1)
      rw[AdicSeries_norm_eq_zero] at l1
      simp only [Set.top_eq_univ, l1, coeff_zero, mul_zero, tsum_zero, tendsto_const_nhds_iff]
      have a:=x.2
      have b:=y.2
      rw[NormedAddCommGroup.tendsto_atBot] at a b ⊢
      intro s hs
      choose N hn using (a (s/2) (half_pos hs))
      choose M hm using (b (s/2) (half_pos hs))
      use (N + M)
      intro l hl
      simp only [sub_zero]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_of_lt
       (half_pos hs)) fun s => ?_) (div_two_lt_of_pos hs)
      rcases s with ⟨⟨s1,s2⟩,ts2,ts3,ts4⟩
      simp only [norm_mul]
      simp only[← ts4] at hl
      rcases (le_or_le_of_add_le_add hl) with t1|t2
      rw[← mul_one (s / 2)]
      refine mul_le_mul_of_nonneg (α := ℝ) (le_of_lt (by simpa using (hn s1 t1))) (PadicField.val_int_le_one K (y.coeff s2))
        (norm_nonneg (x.coeff s1)) (zero_le_one' ℝ)
      rw[← one_mul (s / 2)]
      refine mul_le_mul_of_nonneg (α := ℝ) (PadicField.val_int_le_one K _) (le_of_lt (by simpa using (hm s2 t2)))
        (norm_nonneg _) (div_nonneg (le_of_lt hs) zero_le_two)
 }

@[simp]
theorem coeff_mul {x y : (AdicSeries 𝒪[K])} {a} :
    (x * y).coeff a =
    ∑' a :(Set.antidiagonal ⊤ ⊤ a) , x.coeff a.1.1* y.coeff a.1.2:=
  rfl

@[simp]
theorem coeff_mul_comm {x y : (AdicSeries 𝒪[K])} {a} :
    (x * y).coeff a = (y * x).coeff a:=by
    simp only[coeff_mul]
    refine Equiv.tsum_eq_tsum_of_support ?_ fun s ↦ ?_
    refine Set.BijOn.equiv (fun n =>(⟨⟨n.1.2,n.1.1⟩,⟨trivial,⟨trivial, by simpa [add_comm] using n.2.2⟩⟩⟩
    :(Set.univ.antidiagonal Set.univ a))) ?_
    constructor
    · intro s hs
      simp at hs
      simp
      exact id (And.symm hs)
    constructor
    · intro a ha b sb ns
      apply Subtype.ext
      have h : (a.1.2, a.1.1) = (b.1.2, b.1.1) := congrArg Subtype.val ns
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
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

theorem coeff_single_mul_add {r : 𝒪[K]} {a b} {x: (AdicSeries 𝒪[K])}
: (single b r * x).coeff (a + b) = r * x.coeff a := by
  simp only[coeff_mul]
  unfold single Pi.single Function.update
  simp only [ eq_rec_constant, Pi.zero_apply, dite_eq_ite, ZeroHom.coe_mk,
  ite_mul, zero_mul,Set.top_eq_univ]
  have :Function.support  (fun a : (Set.univ.antidiagonal Set.univ (a+b)) ↦
   if a.1.1 = b then (r * x.coeff a.1.2) else 0)  ⊆ ({(⟨⟨b,a⟩,⟨trivial,⟨trivial, Int.add_comm _ _⟩⟩⟩
    :(Set.univ.antidiagonal Set.univ (a+b))) }  : Finset
    (Set.univ.antidiagonal Set.univ (a+b))) :=by
      intro c hc
      simp_all
      refine Set.AddAntidiagonal.eq_of_fst_eq_fst (by simpa using hc.1)
  simpa[sum_singleton, ↓reduceIte] using (tsum_eq_sum' ( this))

@[simp]
theorem coeff_mul_single_add {r : 𝒪[K]} {a b} {x: AdicSeries 𝒪[K]}
: (x * single b r).coeff (a + b) = x.coeff a * r := by
   rw[mul_comm,coeff_mul_comm, coeff_single_mul_add]

@[simp]
theorem coeff_mul_single_zero {r : 𝒪[K]} {a} {x: AdicSeries 𝒪[K]} :
(x * single 0 r).coeff a = x.coeff a * r := by rw [← add_zero a, coeff_mul_single_add, add_zero]

@[simp]
theorem coeff_single_zero_mul {r : 𝒪[K]} {a} {x: AdicSeries 𝒪[K]} :
    ((single 0 r) * x).coeff a = r * x.coeff a := by
  rw [← add_zero a, coeff_single_mul_add, add_zero]

@[simp]
theorem single_zero_mul_eq_smul {r} {x: AdicSeries 𝒪[K]} :
    single 0 r * x = r • x := by
  ext y
  rw[coeff_single_zero_mul]
  rfl

@[simp]
theorem single_zero_mul_eq_smul_nat {r : ℕ} {x: AdicSeries 𝒪[K]} :
    single 0 (r : 𝒪[K]) * x = r • x := by
  rw[single_zero_mul_eq_smul]
  exact Nat.cast_smul_eq_nsmul (↥𝒪[K]) r x

@[simp]
theorem single_mul {r s : 𝒪[K]} {a b} :
    single a r * single b s = single (a + b) (r * s) := by
  ext n
  simp only [coeff_mul]
  rcases (eq_or_ne n (a + b)) with l1|l2
  simp only[l1,coeff_single_same]
  rw[l1]
  refine Subtype.ext_iff.mp ?_
  simp
  calc
   _= ∑ a_1 ∈ ({(⟨⟨a,b⟩,⟨by simp,⟨by simp,rfl⟩⟩⟩ : (Set.antidiagonal ⊤ ⊤ (a + b)))} : Finset _) ,
     ((single a) r).coeff (a_1).1.1 * ((single b) s).coeff (a_1).1.2 := by
     refine tsum_eq_sum' (α := 𝒪[K]) ?_
     intro n sn
     simp only [Set.top_eq_univ, coe_singleton, Set.mem_singleton_iff]
     simp only [support_mul, Set.mem_inter_iff, mem_support, ne_eq] at sn
     refine Set.AddAntidiagonal.eq_of_snd_eq_snd ?_
     by_contra sb
     exact sn.2 (coeff_single_of_ne sb)
   _= _ := by
      simp only [Set.top_eq_univ, sum_singleton, coeff_single_same]
  simp only [coeff_single_of_ne l2]
  simp
  calc
   (∑' a_1 :(Set.antidiagonal ⊤ ⊤ n) , ((single a) r).coeff (a_1).1.1 * ((single b) s).coeff (a_1).1.2)
     = ∑' a :(Set.antidiagonal ⊤ ⊤ n) , 0 :=by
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
   _= 0 :=by simp only [Set.top_eq_univ, tsum_zero]



variable [CompleteSpace K]

lemma Summable_of_addAntidiagonal (n : ℤ) {f g : ℤ → 𝒪[K]} (hf : Tendsto f atBot (nhds 0))
(hg : Tendsto g atBot (nhds 0)) : Summable (fun a : (Set.univ.antidiagonal Set.univ n) ↦ f a.val.1 * g a.val.2) := by
  let e : ℤ ≃ (Set.univ.antidiagonal Set.univ n) :=
  { toFun := fun x₀ ↦ (⟨(x₀, n - x₀),by simp only [Set.mem_antidiagonal, Set.mem_univ, add_sub_cancel, and_self] ⟩ :(Set.univ.antidiagonal Set.univ n) ),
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
  have: (fun a : (Set.univ.antidiagonal Set.univ n) ↦ f a.val.1 * g a.val.2) ∘ e =
  (fun (x₀ : ℤ) => f x₀ * g (n - x₀)) :=by
   unfold e
   ext n
   simp only [Equiv.coe_fn_mk, Function.comp_apply]
  simp only [this]
  rw[summable_iff_vanishing_norm]
  intro ε hs
  rw[NormedAddCommGroup.tendsto_atBot] at hf hg
  choose  N1 hN1 using (hf ε hs)
  choose  N2 hN2 using (hg ε hs)
  simp at hN1 hN2
  refine ⟨(Ioo N1 (n-N2)) , fun t ht => ?_ ⟩
  rcases (Finset.eq_empty_or_nonempty t) with j1|j2
  · rw[j1]
    simp only [Finset.sum_empty, norm_zero]
    exact hs
  refine IsUltrametricDist.Nonarchimedean j2 fun k jk => ?_
  have : ¬ k ∈ (Ioo N1 (n-N2)) :=by exact Disjoint.notMem_of_mem_left_finset ht jk
  simp only [mem_Ioo, not_and, not_lt, tsub_le_iff_right] at this
  rcases (Decidable.em (N1 < k)) with j1|j2
  have s1: n - k ≤ N2 :=by exact Int.sub_left_le_of_le_add (this j1)
  rw[norm_mul,← one_mul ε]
  refine mul_lt_mul' (PadicField.val_int_le_one K (f k)) (hN2 (n - k) s1)
   (norm_nonneg _) Real.zero_lt_one
  simp only [not_lt] at j2
  rw[norm_mul,← mul_one ε]
  refine mul_lt_mul_of_nonneg_of_pos (hN1 k j2) (PadicField.val_int_le_one K _)
    (norm_nonneg _) Real.zero_lt_one

instance: Distrib ((AdicSeries 𝒪[K])) :=
  {
    left_distrib := fun x y z => by
      ext n
      simp only[coeff_add,coeff_mul]
      rw[← Summable.tsum_add]
      simp
      refine tsum_congr ?_
      intro b
      ring
      exact Summable_of_addAntidiagonal _ n x.2 y.2
      exact Summable_of_addAntidiagonal _ n x.2 z.2
    right_distrib := fun x y z => by
      ext n
      simp only[coeff_add,coeff_mul]
      rw[← Summable.tsum_add]
      simp
      refine tsum_congr ?_
      intro b
      ring
      exact Summable_of_addAntidiagonal _ n x.2 z.2
      exact Summable_of_addAntidiagonal _ n y.2 z.2
  }

@[simp]
theorem left_distrib : ∀ (x y z : AdicSeries 𝒪[K]),
  x * (y + z) = x * y + x * z:=LeftDistribClass.left_distrib

@[simp]
theorem right_distrib : ∀ (x y z : AdicSeries 𝒪[K]),
  (x + y) * z = x * z + y * z := RightDistribClass.right_distrib


private def intEquivAntidiagonal (n : ℤ) :
    ℤ ≃ (Set.univ.antidiagonal Set.univ n) where
  toFun i := ⟨(i, n - i), by
    simp only [Set.mem_antidiagonal, Set.mem_univ, add_sub_cancel, and_self]⟩
  invFun a := a.1.1
  left_inv i := rfl
  right_inv a := by
    apply Subtype.ext
    rcases a with ⟨⟨i, j⟩, hij⟩
    simp only [Prod.mk.injEq, true_and]
    simp at hij
    rw [← hij]
    simp only [add_sub_cancel_left]

private lemma summable_coeff_mul (x y : AdicSeries 𝒪[K]) (n : ℤ) :
    Summable (fun i : ℤ => x.coeff i * y.coeff (n - i)) := by
  let e := intEquivAntidiagonal n
  have h := Summable_of_addAntidiagonal K n x.2 y.2
  have heq :
      (fun a : (Set.univ.antidiagonal Set.univ n) =>
        x.coeff a.1.1 * y.coeff a.1.2) ∘ e =
        fun i : ℤ => x.coeff i * y.coeff (n - i) := rfl
  rw [← heq]
  exact (Equiv.summable_iff e).mpr h

private lemma coeff_mul_eq_tsum (x y : AdicSeries 𝒪[K]) (n : ℤ) :
    (x * y).coeff n = ∑' i : ℤ, x.coeff i * y.coeff (n - i) := by
  rw [coeff_mul]
  let e := intEquivAntidiagonal n
  exact (e.tsum_eq (fun a : (Set.univ.antidiagonal Set.univ n) =>
    x.coeff a.1.1 * y.coeff a.1.2)).symm

private lemma summable_assoc_coeff (x y z : AdicSeries 𝒪[K]) (n : ℤ) :
    Summable (Function.uncurry fun a i : ℤ =>
      (x.coeff i * y.coeff (a - i)) * z.coeff (n - a)) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hx := x.2
  have hy := y.2
  have hz := z.2
  rw [NormedAddCommGroup.tendsto_atBot] at hx hy hz
  obtain ⟨Nx, hNx⟩ := hx ε hε
  obtain ⟨Ny, hNy⟩ := hy ε hε
  obtain ⟨Nz, hNz⟩ := hz ε hε
  let core : Finset (ℤ × ℤ) :=
    (Ioc (Nx + Ny) (n - Nz)).product (Ioc Nx (n - Nz - Ny))
  refine ⟨core, fun t ht => ?_⟩
  rcases t.eq_empty_or_nonempty with hzero | htne
  · rw [hzero]
    simpa only [sum_empty, norm_zero] using hε
  · apply IsUltrametricDist.Nonarchimedean htne
    intro q hq
    have hqcore : q ∉ core := (Finset.disjoint_left.mp ht) hq
    have hsmall : q.2 ≤ Nx ∨ q.1 - q.2 ≤ Ny ∨ n - q.1 ≤ Nz := by
      by_contra hs
      simp only [not_or, not_le] at hs
      apply hqcore
      change q ∈ (Ioc (Nx + Ny) (n - Nz)).product
        (Ioc Nx (n - Nz - Ny))
      apply Finset.mem_product.mpr
      constructor <;> simp only [mem_Ioc] <;> omega
    change ‖(x.coeff q.2 * y.coeff (q.1 - q.2)) * z.coeff (n - q.1)‖ < ε
    rw [norm_mul, norm_mul]
    rcases hsmall with hi | hj | hk
    · calc
        ‖x.coeff q.2‖ * ‖y.coeff (q.1 - q.2)‖ * ‖z.coeff (n - q.1)‖
            ≤ ‖x.coeff q.2‖ * 1 * 1 := by
              gcongr
              · exact PadicField.val_int_le_one K _
              · exact PadicField.val_int_le_one K _
        _ = ‖x.coeff q.2‖ := by ring
        _ < ε := by simpa only [sub_zero] using hNx _ hi
    · calc
        ‖x.coeff q.2‖ * ‖y.coeff (q.1 - q.2)‖ * ‖z.coeff (n - q.1)‖
            ≤ 1 * ‖y.coeff (q.1 - q.2)‖ * 1 := by
              gcongr
              · exact PadicField.val_int_le_one K _
              · exact PadicField.val_int_le_one K _
        _ = ‖y.coeff (q.1 - q.2)‖ := by ring
        _ < ε := by simpa only [sub_zero] using hNy _ hj
    · calc
        ‖x.coeff q.2‖ * ‖y.coeff (q.1 - q.2)‖ * ‖z.coeff (n - q.1)‖
            ≤ 1 * 1 * ‖z.coeff (n - q.1)‖ := by
              gcongr
              · exact PadicField.val_int_le_one K _
              · exact PadicField.val_int_le_one K _
        _ = ‖z.coeff (n - q.1)‖ := by ring
        _ < ε := by simpa only [sub_zero] using hNz _ hk

private theorem mul_assoc' (x y z : AdicSeries 𝒪[K]) :
    x * y * z = x * (y * z) := by
  ext n
  rw [coeff_mul_eq_tsum K (x * y) z n, coeff_mul_eq_tsum K x (y * z) n]
  refine SetLike.coe_eq_coe.mpr ?_
  calc
    ∑' a : ℤ, (x * y).coeff a * z.coeff (n - a) =
        ∑' a : ℤ, (∑' i : ℤ, x.coeff i * y.coeff (a - i)) *
          z.coeff (n - a) := by
            apply tsum_congr
            intro a
            rw [coeff_mul_eq_tsum K x y a]
    _ = ∑' a : ℤ, ∑' i : ℤ,
          (x.coeff i * y.coeff (a - i)) * z.coeff (n - a) := by
            apply tsum_congr
            intro a
            exact (summable_coeff_mul K x y a).tsum_mul_right _ |>.symm
    _ = ∑' i : ℤ, ∑' a : ℤ,
          (x.coeff i * y.coeff (a - i)) * z.coeff (n - a) :=
            (summable_assoc_coeff K x y z n).tsum_comm.symm
    _ = ∑' i : ℤ, x.coeff i *
          (∑' j : ℤ, y.coeff j * z.coeff (n - i - j)) := by
            apply tsum_congr
            intro i
            calc
              ∑' a : ℤ, (x.coeff i * y.coeff (a - i)) * z.coeff (n - a) =
                  ∑' j : ℤ, (x.coeff i * y.coeff (j + i - i)) *
                    z.coeff (n - (j + i)) :=
                      ((Equiv.addRight i).tsum_eq fun a : ℤ =>
                        (x.coeff i * y.coeff (a - i)) * z.coeff (n - a)).symm
              _ = ∑' j : ℤ, x.coeff i *
                    (y.coeff j * z.coeff (n - i - j)) := by
                      apply tsum_congr
                      intro j
                      have hji : j + i - i = j := by omega
                      have hnij : n - (j + i) = n - i - j := by omega
                      rw [hji, hnij, mul_assoc]
              _ = x.coeff i *
                    (∑' j : ℤ, y.coeff j * z.coeff (n - i - j)) := by
                      exact (summable_coeff_mul K y z (n - i)).tsum_mul_left _
    _ = ∑' i : ℤ, x.coeff i * (y * z).coeff (n - i) := by
            apply tsum_congr
            intro i
            rw [coeff_mul_eq_tsum K y z (n - i)]

instance : NonUnitalNonAssocSemiring (AdicSeries 𝒪[K]) :=
  {
    zero_mul := fun _ => by
      ext
      simp [coeff_mul]
    mul_zero := fun _ => by
      ext
      simp [coeff_mul] }

instance : NonUnitalSemiring (AdicSeries 𝒪[K]) :=
  {
    mul_assoc := mul_assoc' _ }

instance : NonAssocSemiring (AdicSeries 𝒪[K]) :=
  {
    one_mul := fun x => by
      ext n
      rw [show (1 : AdicSeries 𝒪[K]) = single 0 1 by rfl]
      exact congrArg Subtype.val ((coeff_single_zero_mul K).trans (one_mul _))
    mul_one := fun x => by
      ext n
      simp only [SetLike.coe_eq_coe]
      rw[coeff_mul_comm]
      exact (coeff_single_zero_mul K).trans (one_mul _) }

instance  : Semiring (AdicSeries 𝒪[K]) :=
  { }

instance : NonUnitalCommSemiring (AdicSeries 𝒪[K]) where
  __ : NonUnitalSemiring (AdicSeries 𝒪[K]) := inferInstance
  mul_comm x y := by
    ext n
    rw[coeff_mul_comm]

instance  : CommSemiring (AdicSeries 𝒪[K]) :=
  { }

instance  : NonUnitalNonAssocRing (AdicSeries 𝒪[K]) :=
  { }

instance: NonUnitalRing (AdicSeries 𝒪[K]) :=
  { }

instance : NonAssocRing (AdicSeries 𝒪[K]) :=
  { }

instance: Ring (AdicSeries 𝒪[K]) :=
  { }

instance  : NonUnitalCommRing (AdicSeries 𝒪[K]) :=
  { }

instance : CommRing (AdicSeries 𝒪[K]) :=
  { }


@[simps]
def single_zero.ringMap  : 𝒪[K] →+* (AdicSeries 𝒪[K]) :=
  { single.addMonoidHom 0 with
    map_one' :=rfl
    map_mul' a  b :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, single_mul, add_zero]
    map_zero'  :=by
      unfold  single.addMonoidHom
      simp only [ZeroHom.toFun_eq_coe, map_zero]

      }

instance :Algebra 𝒪[K] (AdicSeries 𝒪[K]) :=by
  refine Algebra.ofModule ?_ ?_
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.smul_mul_assoc]
  refine Subtype.ext_iff.mp ?_
  refine  Summable.tsum_const_smul a (Summable_of_addAntidiagonal _ n b.2 c.2)
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.mul_smul_comm]
  refine Subtype.ext_iff.mp (Summable.tsum_const_smul a (Summable_of_addAntidiagonal _ n b.2 c.2))

@[simp]
theorem Algebra_map_equiv {e : 𝒪[K]}: single 0 e =algebraMap _ _ e :=by
  rw [Algebra.algebraMap_eq_smul_one]
  ext n
  simp only [coeff_smul, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Subtype.ext_iff.mp coeff_single

instance :Algebra ℤ_[p] (AdicSeries 𝒪[K]) :=by
  refine Algebra.ofModule ?_ ?_
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul', Algebra.smul_mul_assoc]
  refine Subtype.ext_iff.mp ?_
  exact Summable.tsum_const_smul a (Summable_of_addAntidiagonal _ n b.2 c.2)
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul', Algebra.mul_smul_comm]
  refine Subtype.ext_iff.mp ?_
  exact Summable.tsum_const_smul a (Summable_of_addAntidiagonal _ n b.2 c.2)

@[simp]
theorem Algebra_map_equiv_Z_p {e : ℤ_[p]}: single 0 (algebraMap _ 𝒪[K] e) =algebraMap _ _ e :=by
  rw [Algebra.algebraMap_eq_smul_one (R := ℤ_[p]) (A := AdicSeries 𝒪[K]) e]
  ext n
  simp only [coeff_single, coeff_smul', coeff_one]
  by_cases hn : n = 0 <;> simp [hn, Algebra.smul_def]


@[simp]
theorem single_pow {r  : 𝒪[K]} {a} {b : ℕ} :
    (single a r) ^ b = single (a * b) (r ^ b) := by
  induction b with
  | zero =>
      simp
  | succ b ih =>
      simp [pow_succ, ih]
      ring_nf


@[simp]
theorem single_smul {r t: 𝒪[K]} {a}  :
    t • (single a r) = single a (t • r) := by
  ext n
  simp[coeff_single]

end Mul


section PowerSeriesEmbadding

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*)
variable [NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]
variable [IsUltrametricDist K]


@[simp]
theorem norm_mul_le (a b : AdicSeries 𝒪[K]): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun s => ?_
  simp only [AdicSeries_norm_mk,AdicSeries.coeff_mul]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by
  simpa using  mul_le_mul_of_nonneg (α :=ℝ)  (norm_nonneg _) (norm_nonneg _) (
    Preorder.le_refl 0) (norm_nonneg _)) fun i => ?_
  simp only [Set.top_eq_univ, norm_mul]
  refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa[← AdicSeries_norm_mk] using
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk _ a) i.1.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← AdicSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk _ b) i.1.2


@[simp]
theorem norm_le_one (a : AdicSeries 𝒪[K]): ‖a‖ ≤ 1 :=by
  simp only [AdicSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun s => PadicField.val_int_le_one K ((norm_mk K a) s)


theorem ISPWO : {x : ℤ| x ≥ 0}.IsPWO :=by
 refine Set.IsWF.isPWO  (BddBelow.isWF (bddBelow_def.mpr ?_))
 use 0
 intro y sy
 exact (by simpa only [ge_iff_le, Set.mem_setOf_eq] using sy)

variable [CompleteSpace K]

def PowerSeriesEmbadding : 𝒪[K]⟦X⟧ →ₐ[𝒪[K]] AdicSeries 𝒪[K] where
  toFun f:= {
    coeff n:= if n < 0 then 0 else PowerSeries.coeff n.natAbs f
    Zero_AtBot' := by
     rw[NormedAddCommGroup.tendsto_atBot]
     intro s hs
     use (-1)
     intro x sx
     have: x<0 :=by exact Int.lt_of_le_sub_one sx
     simp only [sub_zero,this,↓reduceIte, norm_zero, gt_iff_lt]
     exact hs
  }
  map_one' :=by
   ext n
   simp
   intro x y
   exact False.elim ((Int.ne_of_lt x) y)
  map_mul' f g:=by
    ext n
    rcases (Decidable.em (n < 0)) with h1|h2
    simp only [h1, ↓reduceIte, coeff_mul, mul_ite, mul_zero, ite_mul, zero_mul]
    refine Subtype.ext_iff.mp ?_
    rw[← tsum_zero (α := 𝒪[K]) (β:=(Set.antidiagonal ⊤ ⊤ n))]
    refine tsum_congr fun s => ?_
    have: s.1.1+s.1.2<0 := by
     rw[s.2.2.2]
     exact h1
    have:s.1.1<0 ∨ s.1.2<0 :=by exact lt_or_lt_of_add_lt_add this
    rcases this with j1|j2
    simp only [Set.top_eq_univ, tsum_zero, j1, ↓reduceIte, ite_self]
    simp only [Set.top_eq_univ, j2, ↓reduceIte, tsum_zero]
    refine Subtype.ext_iff.mp ?_
    simp[h2,PowerSeries.coeff_mul]
    have(a : ℤ × ℤ): Decidable  (a ∈ (Set.antidiagonal ⊤ ⊤ n)) :=Classical.propDecidable
     (a ∈ (Set.antidiagonal ⊤ ⊤ n))
    have l1 :  ∑' ( a : (Set.antidiagonal ⊤ ⊤ n) ),(if a.1.2 < 0 then 0
       else if a.1.1 < 0 then (0 : 𝒪[K]) else ((PowerSeries.coeff a.1.1.natAbs) f
        *(PowerSeries.coeff a.1.2.natAbs) ↑g)) =∑' (a : ℤ× ℤ),( if a.1 < 0 then 0 else if a.2 < 0 then 0 else
        if a ∈ (Set.antidiagonal ⊤ ⊤ n) then ((PowerSeries.coeff a.1.natAbs) f
        *(PowerSeries.coeff a.2.natAbs) g) else (0 : 𝒪[K])) :=by
        refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
        refine Set.BijOn.equiv (fun x => x.1) ?_
        · constructor
          · intro a fa
            simp only [Set.top_eq_univ, mem_support, ne_eq, ite_eq_left_iff, not_lt, mul_eq_zero,
              Classical.not_imp, not_or] at fa
            simp only [Set.top_eq_univ, Set.mem_antidiagonal, Set.mem_univ, true_and,
              mem_support, ne_eq, ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero,
              Classical.not_imp, not_or]
            exact ⟨fa.2.1,⟨fa.1,⟨a.2.2.2,fa.2.2⟩⟩⟩
          · constructor
            · exact Set.injOn_subtype_val
            · intro a ha
              simp only [Set.top_eq_univ, Set.mem_image, mem_support, ne_eq, ite_eq_left_iff,
                not_lt, mul_eq_zero, Classical.not_imp, not_or, Subtype.exists,
                Set.mem_antidiagonal, Set.mem_univ, true_and, exists_and_left, exists_prop,
                exists_eq_right_right]
              simp only [Set.top_eq_univ, Set.mem_antidiagonal, Set.mem_univ, true_and,
                mem_support, ne_eq, ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero,
                Classical.not_imp, not_or] at ha
              exact ⟨⟨ha.2.1,⟨ha.1,ha.2.2.2⟩⟩,ha.2.2.1⟩
        · unfold Set.BijOn.equiv
          rcases x with ⟨⟨x,j1⟩,j2⟩
          simp only [Set.top_eq_univ, Set.mem_antidiagonal, Set.mem_univ, true_and] at j1
          simp only [Set.top_eq_univ, mem_support, ne_eq, ite_eq_left_iff, mul_eq_zero,
            Classical.not_imp, not_or] at j2
          simp only [Set.top_eq_univ, Set.mem_antidiagonal, Set.mem_univ,
            Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, j2.2.1, ↓reduceIte, j2.1, j1,
            and_self]
    simp only [Set.top_eq_univ] at l1
    rw[l1]
    have:  ∑ p ∈ antidiagonal n.natAbs, (PowerSeries.coeff p.1) f * (PowerSeries.coeff p.2) g
     = ∑ a ∈ antidiagonal ISPWO ISPWO (n.natAbs:ℤ), ( if a.1 < 0 then 0 else if a.2<0 then 0 else
        if a ∈ (Set.antidiagonal ⊤ ⊤ n) then ((PowerSeries.coeff a.1.natAbs) f *(PowerSeries.coeff a.2.natAbs) g) else (0 : 𝒪[K]))  :=by
          refine sum_bij' (fun a ha ↦ ⟨a.1,a.2⟩ ) (fun a ha ↦ ⟨a.1.natAbs,a.2.natAbs⟩ )
           (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
          simp only [ge_iff_le, Finset.mem_antidiagonal, Set.mem_setOf_eq, Nat.cast_nonneg, true_and]
          simp only [HasAntidiagonal.mem_antidiagonal] at ha
          rw[← ha,Nat.cast_add]
          simp only [ge_iff_le, Int.natCast_natAbs, Finset.mem_antidiagonal, Set.mem_setOf_eq] at ha
          simp only [HasAntidiagonal.mem_antidiagonal]
          refine Int.ofNat_inj.mp ?_
          simp only [Nat.cast_add,Int.natAbs_of_nonneg ha.1,Int.natAbs_of_nonneg ha.2.1,ha.2.2,Int.natCast_natAbs]
          refine Prod.ext_iff.mpr ?_
          constructor
          simp
          simp
          simp only
          simp only [ge_iff_le, Finset.mem_antidiagonal, Set.mem_setOf_eq] at ha
          refine Prod.ext_iff.mpr ⟨?_,?_⟩
          simp only
          refine Int.natAbs_of_nonneg ha.1
          simp only
          refine Int.natAbs_of_nonneg ha.2.1
          simp at ha
          simp[Int.not_ofNat_neg, ↓reduceIte, ← Nat.cast_add, ha, Nat.cast_natAbs,
            Int.cast_abs, Int.cast_eq, abs_eq_self, (Int.not_lt.mp h2)]
    rw[this]
    refine Eq.symm (tsum_eq_sum' fun s sg => ?_)
    simp only [Set.mem_antidiagonal, Set.mem_univ, true_and, mem_support, ne_eq,
      ite_eq_left_iff, not_lt, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or] at sg
    simp only [ge_iff_le, Int.natCast_natAbs, mem_coe, Finset.mem_antidiagonal, Set.mem_setOf_eq]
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
    refine Subtype.ext_iff.mp ?_
    simp only [map_add, coeff_add]
    rcases (Decidable.em (n < 0)) with h1|h2
    simp [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]
  commutes' t1 :=by
    simp only [PowerSeries.algebraMap_eq,← Algebra_map_equiv, single]
    ext n
    refine Subtype.ext_iff.mp ?_
    simp[Pi.single, Function.update]
    sorry

@[simp]
theorem PowerSeriesEmbadding_mul (f g : 𝒪[K]⟦X⟧): PowerSeriesEmbadding _ (f * g) =
PowerSeriesEmbadding _ f * PowerSeriesEmbadding _ g := MulHomClass.map_mul (PowerSeriesEmbadding K) f g

@[simp]
theorem PowerSeriesEmbadding_smul (r : 𝒪[K]) (g : 𝒪[K]⟦X⟧): PowerSeriesEmbadding _ (r • g) =
r • PowerSeriesEmbadding _ g := AlgHom.map_smul_of_tower (PowerSeriesEmbadding K) r g

theorem Injective_Embadding :Function.Injective (PowerSeriesEmbadding K) :=by
  intro a1 a2 hab
  ext n
  simpa[PowerSeriesEmbadding, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.not_ofNat_neg n, ↓reduceIte,
  ] using (congrFun (congrArg coeff hab) n)

instance :Algebra 𝒪[K]⟦X⟧ (AdicSeries 𝒪[K]) :=RingHom.toAlgebra (PowerSeriesEmbadding K)

instance : Coe 𝒪[K]⟦X⟧ (AdicSeries 𝒪[K]) := ⟨PowerSeriesEmbadding K⟩

theorem  PowerSeries_Coe (f : 𝒪[K]⟦X⟧)  : (f : AdicSeries 𝒪[K])=
PowerSeriesEmbadding _ f  :=  rfl

theorem  PowerSeries_Smul (f : 𝒪[K]⟦X⟧) (g : AdicSeries 𝒪[K]) : f • g =
PowerSeriesEmbadding _ f * g :=  rfl

set_option backward.isDefEq.respectTransparency false
instance :IsScalarTower 𝒪[K] 𝒪[K]⟦X⟧ (AdicSeries 𝒪[K]) where
  smul_assoc a b c:=by
   ext n
   refine Subtype.ext_iff.mp ?_
   simp only [smul_assoc, coeff_smul, smul_eq_mul]

instance : IsScalarTower ℤ_[p] 𝒪[K] (AdicSeries 𝒪[K]) where
  smul_assoc a b c:=by
   ext n
   refine Subtype.ext_iff.mp ?_
   simp only [coeff_smul, coeff_smul', smul_assoc]

end PowerSeriesEmbadding


section Polymap

variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*)
variable [NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]
variable [IsUltrametricDist K] [CompleteSpace K]

instance : Algebra 𝒪[K][X] (AdicSeries 𝒪[K]) :=RingHom.toAlgebra ((PowerSeriesEmbadding K).toRingHom.comp
  Polynomial.coeToPowerSeries.ringHom)

instance : Coe 𝒪[K][X] (AdicSeries 𝒪[K]) := ⟨(PowerSeriesEmbadding K).toRingHom.comp Polynomial.coeToPowerSeries.ringHom⟩

lemma Poly_Power_equiv (f : 𝒪[K][X]) : ((f : 𝒪[K]⟦X⟧) : (AdicSeries 𝒪[K])) =  f := by
  simp

lemma Poly_smul_equiv (f : 𝒪[K][X]) (g : AdicSeries 𝒪[K]) : f • g = (f : (AdicSeries 𝒪[K])) * g := by
  rfl

end Polymap

end AdicSeries
