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
import PadicFunctionalAnalysis.NormedRing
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


namespace AdicSeries

section Zero

variable {E : Type*}[NormedCommRing E]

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
      Zero_AtBot' :=tendsto_const_nhds}⟩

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


/-

@[simps]
def map {R: Type*}[NormedCommRing R] [IsUltrametricDist R](x : AdicSeries Γ R)
{F : Type*} [FunLike F R E] [ZeroHomClass F R E] (f : F)(hf :Continuous f) :
    AdicSeries Γ E where
  coeff g := f (x.coeff g)
  Zero_AtBot' :=by sorry

@[simp]
protected lemma map_zero  {R: Type*}[NormedCommRing R] [IsUltrametricDist R] (f : ZeroHom R E)
(hf :Continuous f) :
    (0 : AdicSeries Γ R).map f hf = 0 := by
  ext; simp-/

/-- Change a HahnSeries with coefficients in HahnSeries to a HahnSeries on the Lex product. -/


@[simp]
lemma mk_eq_zero (f : ℤ → E) (h) : AdicSeries.mk f h = 0 ↔ f = 0 := by
  simp_rw [AdicSeries.ext_iff, funext_iff, coeff_zero, Pi.zero_apply]



open Classical in
/-- `single a r` is the Hahn series which has coefficient `r` at `a` and zero otherwise. -/
def single (a : ℤ) : ZeroHom E (AdicSeries E) where
  toFun r :=
    { coeff := Pi.single a r
      Zero_AtBot' :=isPWO_to_ZeroAtBot _ ((Set.isPWO_singleton a).mono Pi.support_single_subset)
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
      Zero_AtBot' := by simpa only [add_zero] using (Zero_AtBot' x).add (Zero_AtBot' _) }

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

variable{R E :Type*}[Zero R] [NormedCommRing E][SMulWithZero R E] [ContinuousConstSMul R E]

instance : SMul R (AdicSeries E) :=
  ⟨fun r x =>
    { coeff := r • x.coeff
      Zero_AtBot' :=by simpa [smul_zero] using (Zero_AtBot' x).const_smul r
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




end SMulZeroClass


section DistribMulAction
variable{E :Type*}[NormedCommRing E]

instance instIsCentralScalar {R : Type*} [Zero R] [SMulWithZero R E] [SMulWithZero Rᵐᵒᵖ E]
    [ContinuousConstSMul R E] [IsCentralScalar R E] : IsCentralScalar R (AdicSeries E) :=
  ⟨fun a b =>by ext n ;simp⟩

instance instSMulWithZero {R : Type*} [Zero R] [SMulWithZero R E]
    [ContinuousConstSMul R E] : SMulWithZero R (AdicSeries E) :=
    { toSMulZeroClass := instSMulZeroClass, zero_smul r:= by ext n ;simp }

instance instMulActionWithZero  {R : Type*} [MonoidWithZero R] [MulActionWithZero R E]
    [ContinuousConstSMul R E] : MulActionWithZero R (AdicSeries E) where
      __ :=instSMulWithZero
      one_smul r:= by ext n ;simp
      mul_smul r j d:= by
        ext n
        simp only [coeff_smul,mul_smul]

instance instModule  {R : Type*} [Semiring R] [Module R E]
    [ContinuousConstSMul R E] : Module R (AdicSeries E)where
      __ :=instMulActionWithZero
      smul_add _ _ _ :=by ext _;simp only [coeff_smul, coeff_add, smul_add]
      add_smul _ _ _ :=by ext _; simp only [coeff_smul, coeff_add,add_smul]
      zero_smul _:=by ext _;simp only [zero_smul, coeff_zero]

variable {R : Type*} [Semiring R] [Module R E] [ContinuousConstSMul R E]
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


variable {E:Type*}[NormedleOneCommRing E]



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
    Zero_AtBot' := by
     rw[NormedAddCommGroup.tendsto_atBot]
     intro s es
     choose w1 hw1 using  (by simpa [NormedAddCommGroup.tendsto_atBot] using x.2)
     choose w2 hw2 using  (by simpa [NormedAddCommGroup.tendsto_atBot] using y.2)
     use (w1 (s/2) (half_pos es) +w2 (s/2) (half_pos es))
     intro t wt
     simp only [sub_zero]
     refine lt_of_le_of_lt ?_ (div_two_lt_of_pos es)
     refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (C:=(s/2)) (le_of_lt (half_pos es)) ?_
     intro ⟨⟨a,b⟩,⟨c1,⟨c2,c3⟩⟩⟩
     simp at c3
     simp_all
     simp only[←c3] at wt
     rcases (le_or_le_of_add_le_add wt) with d1|d2
     ·  rw[← (mul_one (s/2))]
        refine mul_le_mul_of_nonneg (α :=ℝ)  ((le_of_lt (hw1 (s/2) (half_pos es) a d1)))
          (NormleOneCommRing.norm_le_one  (E:=E) (y.coeff b) ) (norm_nonneg _) (le_of_lt Real.zero_lt_one)
     rw[← (one_mul (s/2))]
     refine mul_le_mul_of_nonneg (α :=ℝ)  (NormleOneCommRing.norm_le_one  (E:=E) _ )
        ((le_of_lt (hw2 (s/2) (half_pos es) b d2))) (norm_nonneg _) (le_of_lt (half_pos es))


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
    simp only [Set.top_eq_univ, id_eq, eq_mp_eq_cast, eq_mpr_eq_cast, Equiv.ofBijective_apply,
      Set.MapsTo.val_restrict_apply,mul_comm]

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




variable [CompleteSpace E]
lemma Summable_of_addAntidiagonal (n : ℤ) (f g : ℤ → E)
    (hf : Tendsto f atBot (nhds 0)) (hg : Tendsto g atBot (nhds 0)) :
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
  choose  N1 hN1 using (hf ε hs)
  choose  N2 hN2 using (hg ε hs)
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
  simp at this
  rcases le_or_lt k N1 with c1|c2
  · simp only [norm_mul, gt_iff_lt]
    rw[← (mul_one ε)]
    refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos  (hN1 k c1)
     ( NormleOneCommRing.norm_le_one  (E:=E) _ ) (norm_nonneg _) (Real.zero_lt_one)
  simp only [norm_mul, gt_iff_lt]
  rw[← (one_mul ε)]
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (NormleOneCommRing.norm_le_one _)  (hN2 (n-k)
  (Int.sub_left_le_of_le_add (this c2))) (norm_nonneg _) (Real.zero_lt_one)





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
      exact Summable_of_addAntidiagonal  n x.1 y.1 x.2 y.2
      exact Summable_of_addAntidiagonal  n x.1 z.1 x.2 z.2
    right_distrib  x y z:=by
      ext n
      simp only[coeff_add,coeff_mul]
      rw[← Summable.tsum_add]
      refine tsum_congr ?_
      intro b
      ring
      exact Summable_of_addAntidiagonal  n x.1 z.1 x.2 z.2
      exact Summable_of_addAntidiagonal  n y.1 z.1 y.2 z.2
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
  rw[tsum_congr (fun b => by refine Eq.symm (Summable.tsum_mul_right (z.coeff b.1.2) (Summable_of_addAntidiagonal _ x.1 y.1 x.2 y.2))),
   ]
  have: ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   x.coeff (a.1).1 * (∑' (a_1 : (Set.addAntidiagonal ⊤ ⊤ a.1.2)), y.coeff (a_1.1).1 * z.coeff (a_1.1).2)
    =∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
    ∑' (a_1 : (Set.addAntidiagonal ⊤ ⊤ a.1.2)), x.coeff (a.1).1 * y.coeff (a_1.1).1 * z.coeff (a_1.1).2 :=by
       refine tsum_congr (fun b => by simpa [mul_assoc] using (Eq.symm
         (Summable.tsum_mul_left (x.coeff b.1.1) (Summable_of_addAntidiagonal _ y.1 z.1 y.2 z.2))))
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


section HahnSeriesEmbadding

variable{ E :Type*}[NormedleOneCommRing E]
def norm_mk_1 : (HahnSeries ℤ E)→+ (BoundedContinuousFunction ℤ E)where
  toFun a:= {
    toFun := a.1
    map_bounded' :=by
        use 1
        intro a b
        simp only[NormedAddGroup.dist_eq,NormedleOneCommRing.norm_one]
  }
  map_zero' :=rfl
  map_add' a b:=rfl



def norm_mk_2 : (AdicSeries E)→ (BoundedContinuousFunction ℤ E):=fun
  | .mk coeff isPWO_support' => {
    toFun := coeff
    map_bounded' :=by
        use 1
        intro a b
        simp only[NormedAddGroup.dist_eq,NormedleOneCommRing.norm_one]
  }

instance :Norm (HahnSeries ℤ E)  where
  norm s:= ‖norm_mk_1 s‖
instance :Norm (AdicSeries E)  where
  norm s:= ‖norm_mk_2 s‖


@[simp]
theorem HahnSeries_norm_mk {n:ℤ}{s :(HahnSeries ℤ E)}: norm_mk_1 s n  =s.coeff n :=by rfl

@[simp]
theorem HahnSeries_zero : norm_mk_1 (0:(HahnSeries ℤ E))  =0 :=by rfl

@[simp]
theorem HahnSeries_mk_zero {n}: norm_mk_1 (0:(HahnSeries ℤ E)) n =0 :=by rfl

@[simp]
theorem HahnSeries_eq_zero_iff {s}: norm_mk_1 (s)  =(0 :(BoundedContinuousFunction ℤ E))
 ↔ s=0 :=by
  constructor
  intro h1
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
  ext n
  simp only [HahnSeries.coeff_zero,←HahnSeries_norm_mk,h1,BoundedContinuousFunction.coe_zero,
   Pi.zero_apply, HahnSeries_zero]
  intro hs
  rw[hs]
  simp only [HahnSeries_zero]



@[simp]
theorem HahnSeries_map_add {s t:(HahnSeries ℤ E)} :norm_mk_1 (s+t)  =norm_mk_1 s+ norm_mk_1 t:=by rfl

@[simp]
theorem HahnSeries_map_sub {s t:(HahnSeries ℤ E)} :norm_mk_1 (s-t)  =norm_mk_1 s- norm_mk_1 t:=by
 exact AddMonoidHom.map_sub norm_mk_1 s t

@[simp]
theorem HahnSeries_norm_eq {s:(HahnSeries ℤ E)} : ‖s‖  =‖norm_mk_1 s‖:=by rfl

@[simp]
theorem HahnSeries_norm_zero : ‖(0:(HahnSeries ℤ E))‖  =0 :=by
  simp only [HahnSeries_norm_eq, HahnSeries_zero, norm_zero]



@[simp]
theorem AdicSeries_norm_mk {n:ℤ}{s :(AdicSeries E)}: norm_mk_2 s n  =s.coeff n :=by rfl

@[simp]
theorem AdicSeries_zero : norm_mk_2 (0:(AdicSeries E))  =0 :=by rfl

@[simp]
theorem AdicSeries_mk_zero {n}: norm_mk_2 (0:(AdicSeries E)) n =0 :=by rfl

@[simp]
theorem AdicSeries_eq_zero_iff {s}: norm_mk_2 (s)  =(0 :(BoundedContinuousFunction ℤ E))
 ↔ s=0 :=by
  constructor
  intro h1
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
  ext n
  simp only [AdicSeries.coeff_zero,←AdicSeries_norm_mk,h1,BoundedContinuousFunction.coe_zero,
   Pi.zero_apply, AdicSeries_zero]
  intro hs
  rw[hs]
  simp only [AdicSeries_zero]



@[simp]
theorem AdicSeries_map_add {s t:(AdicSeries E)} :norm_mk_2 (s+t)  =norm_mk_2 s+ norm_mk_2 t:=by rfl

@[simp]
theorem AdicSeries_map_sub {s t:(AdicSeries E)} :norm_mk_2 (s-t)  =norm_mk_2 s- norm_mk_2 t:=by
 exact Eq.symm (Mathlib.Tactic.Ring.sub_pf rfl rfl)

@[simp]
theorem AdicSeries_norm_eq {s:(AdicSeries E)} : ‖s‖  =‖norm_mk_2 s‖:=by rfl

@[simp]
theorem AdicSeries_norm_zero : ‖(0:(AdicSeries E))‖  =0 :=by
  simp only [AdicSeries_norm_eq, AdicSeries_zero, norm_zero]



variable[IsUltrametricDist E][NormMulClass E]


@[simp]
theorem norm_mul_le_2 (a b : AdicSeries E): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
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
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk_2 a) i.1.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← AdicSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk_2 b) i.1.2


@[simp]
theorem norm_mul_le_1 (a b : HahnSeries ℤ E): ‖a * b‖ ≤ ‖a‖ * ‖b‖:=by
  simp only [HahnSeries_norm_eq]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
  intro s
  simp only [HahnSeries_norm_mk,HahnSeries.coeff_mul]
  rcases (Decidable.em
   (addAntidiagonal (HahnSeries.isPWO_support a) (HahnSeries.isPWO_support b) s).Nonempty)
  with j1|j2
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty j1 ?_
  intro i si
  simp only [norm_mul]
  have :‖ a.coeff i.1‖ ≤ ‖norm_mk_1 a‖ :=by
   simpa[← HahnSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk_1 a) i.1
  refine mul_le_mul_of_nonneg (α :=ℝ)  (by simpa[← HahnSeries_norm_mk] using
  BoundedContinuousFunction.norm_coe_le_norm (norm_mk_1 a) i.1) (?_) (norm_nonneg _) (norm_nonneg _)
  simpa[← HahnSeries_norm_mk] using BoundedContinuousFunction.norm_coe_le_norm (norm_mk_1 b) i.2
  simp at j2
  simp only [j2,sum_empty, norm_zero]
  simpa using  mul_le_mul_of_nonneg (α :=ℝ)  (norm_nonneg _) (norm_nonneg _) (
    Preorder.le_refl 0) (norm_nonneg _)


variable [CompleteSpace E]
def HahnSeriesEmbadding :HahnSeries ℤ E →+* AdicSeries E where
  toFun f:= ⟨f.1,isPWO_to_ZeroAtBot (E:=E) f.1 f.2⟩
  map_one' :=by
   ext n
   simp only [HahnSeries.coeff_one, coeff_one, ite_eq_ite]
  map_mul' f g:=by
    ext n
    simp only [coeff_mul, HahnSeries.coeff_mul]
    have(a :ℤ× ℤ ): Decidable  (a∈ (Set.addAntidiagonal ⊤ ⊤ n)) :=Classical.propDecidable (a ∈ (Set.addAntidiagonal ⊤ ⊤ n))
    have l1 :   ∑' ( a : (Set.addAntidiagonal ⊤ ⊤ n) ),  f.coeff a.1.1 * g.coeff a.1.2 =
     ∑' ( a : ℤ× ℤ ), if a∈ (Set.addAntidiagonal ⊤ ⊤ n)  then
      f.coeff a.1 * g.coeff a.2  else 0 :=by
        refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
        refine Set.BijOn.equiv (fun x => x.1) ?_
        · constructor
          · intro a fa
            simp only [Set.top_eq_univ, Function.support_mul, Set.mem_inter_iff, Function.mem_support,
             ne_eq] at fa
            simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
              Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or]
            constructor
            · exact a.2.2.2
            · exact fa
          · constructor
            · exact Set.injOn_subtype_val
            · intro a ha
              simp only [Set.top_eq_univ, Function.support_mul, Set.image_val_inter,
                Set.mem_inter_iff, Set.mem_image, Function.mem_support, ne_eq, Subtype.exists,
                Set.mem_addAntidiagonal, Set.mem_univ, true_and, exists_and_left, exists_prop,
                exists_eq_right_right]
              simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
                Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp,
                not_or] at ha
              rcases ha with ⟨l1,l2,l3⟩
              constructor
              · constructor
                · exact l2
                · exact l1
              · constructor
                · exact l3
                · exact l1
        · unfold Set.BijOn.equiv
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
            Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Subtype.coe_prop, ↓reduceIte]
    rw[l1]
    have: ∑ ij ∈ addAntidiagonal f.isPWO_support  g.isPWO_support n, f.coeff ij.1 * g.coeff ij.2
     =∑ ij ∈ addAntidiagonal f.isPWO_support g.isPWO_support n, (if ij∈ (Set.addAntidiagonal ⊤ ⊤ n)  then
       f.coeff ij.1 * g.coeff ij.2 else 0 ) :=by
         refine sum_congr rfl ?_
         intro x hx
         simp at hx
         simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,hx.2,↓reduceIte]
    rw[this,eq_comm]
    refine tsum_eq_sum' ?_
    intro s sg
    simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and,
      Function.mem_support, ne_eq, ite_eq_right_iff, mul_eq_zero, Classical.not_imp, not_or] at sg
    simp only [mem_coe, mem_addAntidiagonal, HahnSeries.mem_support, ne_eq]
    exact and_assoc.mp (id (And.symm sg))

  map_zero' :=by
    ext n
    simp only [HahnSeries.coeff_zero, coeff_zero]
  map_add' a b:=by
    ext n
    simp only [HahnSeries.coeff_add', Pi.add_apply, coeff_add]


@[simp]
theorem HahnSeriesEmbadding_mul (f g:HahnSeries ℤ E): HahnSeriesEmbadding (f*g)=
HahnSeriesEmbadding (f)*HahnSeriesEmbadding (g):=by
  exact RingHom.map_mul HahnSeriesEmbadding f g

instance :Algebra (HahnSeries ℤ E)  (AdicSeries E) :=RingHom.toAlgebra HahnSeriesEmbadding




instance :NormedleOneCommRing  (HahnSeries ℤ E) where
  norm a:=‖a‖
  dist a b :=‖a-b‖
  dist_self :=by simp only [sub_self, HahnSeries_norm_eq, HahnSeries_zero, norm_zero, implies_true]
  dist_comm _ _:=by
   simp only [HahnSeries_norm_eq, HahnSeries_map_sub,norm_sub_rev]
  dist_triangle a b c:=by
    simp only [HahnSeries_norm_eq, HahnSeries_map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  edist_dist a b:=by
    simp only [HahnSeries_norm_eq, HahnSeries_map_sub, ofReal_norm]
    exact rfl
  uniformity_dist :=by
    simp only [HahnSeries_norm_eq, HahnSeries_map_sub, gt_iff_lt]
    exact rfl
  cobounded_sets :=by
    simp only [HahnSeries_norm_eq, HahnSeries_map_sub, Bornology.ofBounded_cobounded,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    exact rfl
  eq_of_dist_eq_zero :=by
    simp only [HahnSeries_norm_eq,norm_eq_zero]
    intro a b hab
    rw[ HahnSeries_eq_zero_iff] at hab
    calc
     _=(a-b)+b :=by ring
     _=0+b:=by rw[hab]
     _=_:=by simp only [zero_add]
  dist_eq a b:=by simp only [HahnSeries_norm_eq, HahnSeries_map_sub]
  norm_mul_le a b:=by
    exact norm_mul_le_1 a b
  norm_one a :=by
    simp only [HahnSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
    intro x
    exact NormedleOneCommRing.norm_one _



instance :NormedleOneCommRing  (AdicSeries E) where
  norm a:=‖a‖
  dist a b :=‖a-b‖
  dist_self :=by simp only [sub_self, AdicSeries_norm_eq, AdicSeries_zero, norm_zero, implies_true]
  dist_comm _ _:=by
   simp only [AdicSeries_norm_eq, AdicSeries_map_sub,norm_sub_rev]
  dist_triangle a b c:=by
    simp only [AdicSeries_norm_eq, AdicSeries_map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  edist_dist a b:=by
    simp only [AdicSeries_norm_eq, AdicSeries_map_sub, ofReal_norm]
    exact rfl
  uniformity_dist :=by
    simp only [AdicSeries_norm_eq, AdicSeries_map_sub, gt_iff_lt]
    exact rfl
  cobounded_sets :=by
    simp only [AdicSeries_norm_eq, AdicSeries_map_sub, Bornology.ofBounded_cobounded,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    exact rfl
  eq_of_dist_eq_zero :=by
    simp only [AdicSeries_norm_eq,norm_eq_zero]
    intro a b hab
    rw[ AdicSeries_eq_zero_iff] at hab
    calc
     _=(a-b)+b :=by ring
     _=0+b:=by rw[hab]
     _=_:=by simp only [zero_add]
  dist_eq a b:=by simp only [AdicSeries_norm_eq, AdicSeries_map_sub]
  norm_mul_le a b:=by
    exact norm_mul_le_2 a b
  norm_one a :=by
    simp only [AdicSeries_norm_eq]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_
    intro x
    exact NormedleOneCommRing.norm_one _


end HahnSeriesEmbadding


section  Algebra
variable{ E :Type*}[NormedleOneCommRing E][IsUltrametricDist E][CompleteSpace E][NormMulClass E]
{R : Type*} [CommRing R] [Algebra R E]



instance :IsScalarTower E (AdicSeries E) (AdicSeries E) where
  smul_assoc a b c:=by
   ext n
   simp only [smul_eq_mul, coeff_mul, coeff_smul,mul_assoc]
   refine Summable.tsum_mul_left a (Summable_of_addAntidiagonal n b.1 c.1 b.2 c.2)




instance :Algebra R  (AdicSeries E) :=by
  refine Algebra.ofModule ?_ ?_
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.smul_mul_assoc]
  refine Summable.tsum_const_smul a (Summable_of_addAntidiagonal n b.1 c.1 b.2 c.2)
  intro a b c
  ext n
  simp only [coeff_mul, Set.top_eq_univ, coeff_smul, Algebra.mul_smul_comm]
  refine Summable.tsum_const_smul a (Summable_of_addAntidiagonal n b.1 c.1 b.2 c.2)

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
