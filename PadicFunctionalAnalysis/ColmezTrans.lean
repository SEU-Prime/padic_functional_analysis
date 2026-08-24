/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang, Hanliu  Jiang
-/
import PadicFunctionalAnalysis.AdicSeries
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import PadicFunctionalAnalysis.AmiceTrans



open Finset IsUltrametricDist NNReal Filter PowerSeries ValuativeRel

open scoped fwdDiff ZeroAtInfty Topology  LaurentSeries PowerSeries
noncomputable section

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0


variable(p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
variable [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K]


namespace AdicSeries


lemma TendstoZero (f: (AdicSeries 𝒪[K])): Tendsto  (fun (n :ℕ) ↦ f.coeff (-(n + 1) :ℤ))  (atTop) (nhds 0):=by
  rw[NormedAddCommGroup.tendsto_atTop]
  choose usi sue using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
  intro j sj
  use (usi j sj).natAbs
  intro  k sl
  simp only [sub_zero]
  have:(-(k + 1) :ℤ) ≤ usi j sj :=by
    simp only [neg_add_rev, Int.reduceNeg, add_neg_le_iff_le_add]
    omega
    /-refine le_trans'  (add_le_add_left (Int.ofNat_le.mpr sl) (usi j sj))
      (le_trans'  (by simpa[Int.reduceNeg, Int.natCast_natAbs] using (add_abs_nonneg (usi j sj)))
     (Int.neg_ofNat_le_ofNat 1 0))-/
  exact (sue j sj (-(k + 1) :ℤ) this)


/-- The Hasse derivative of Laurent series, as a linear map. -/
def hasseDeriv (k : ℕ):  (AdicSeries 𝒪[K]) →ₗ[𝒪[K]] (AdicSeries 𝒪[K]) where
  toFun f := {
    coeff n := (Ring.choose (n + k) k) • f.coeff (n + k)
    Zero_AtBot' :=by
      rw[NormedAddCommGroup.tendsto_atBot]
      intro s hs
      choose sh hs1 using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
      use ((sh s hs)-k)
      intro w sw
      simp only [zsmul_eq_mul, sub_zero, norm_mul]
      have: ‖((Ring.choose (w + k) k : ℤ ) : 𝒪[K])‖≤ 1  :=by
        exact PadicField.val_int_le_one K _
      refine (by simpa [one_mul] using (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (this)
        (hs1 s hs _ (Int.add_le_of_le_sub_right sw)) (norm_nonneg _) (Real.zero_lt_one)))

  }
  map_add' f g := by ext n ; simp only [AdicSeries.coeff_add, smul_add, zsmul_eq_mul]
  map_smul' r f :=by
    ext n
    simp only [AdicSeries.coeff_smul, zsmul_eq_mul, RingHom.id_apply]
    refine Subtype.ext_iff.mp ?_
    refine mul_smul_comm _ _ _

@[simp]
theorem hasseDeriv_coeff (k : ℕ) (f : AdicSeries 𝒪[K]) (n : ℤ) :
    (hasseDeriv K k f).coeff n = Ring.choose (n + k) k • f.coeff (n + k) :=
  rfl

@[simp]
theorem hasseDeriv_zero : hasseDeriv K 0 = LinearMap.id (M := AdicSeries 𝒪[K]) := by
  ext f n
  simp

theorem hasseDeriv_single_add (k : ℕ) (n : ℤ) (x : 𝒪[K]) :
    hasseDeriv K k (single (n + k) x) = single n ((Ring.choose (n + k) k) • x) := by
  ext m
  dsimp only [hasseDeriv_coeff]
  by_cases h : m = n
  · simp [h]
  · simp [h, show m + k ≠ n + k by omega]

@[simp]
theorem hasseDeriv_single (k : ℕ) (n : ℤ) (x : 𝒪[K]) :
    hasseDeriv K k (single n x) = single (n - k) ((Ring.choose n k) • x) := by
  rw [← Int.sub_add_cancel n k, hasseDeriv_single_add, Int.sub_add_cancel n k]

theorem hasseDeriv_comp_coeff (k l : ℕ) (f : AdicSeries 𝒪[K]) (n : ℤ) :
    (hasseDeriv K k (hasseDeriv K l f)).coeff n =
      ((Nat.choose (k + l) k) • hasseDeriv K (k + l) f).coeff n := by
  rw [coeff_nsmul]
  simp only [hasseDeriv_coeff, Pi.smul_apply, Nat.cast_add]
  rw [smul_smul, mul_comm, ← Ring.choose_add_smul_choose (n + k), add_assoc, Nat.choose_symm_add,
    smul_assoc]

@[simp]
theorem hasseDeriv_comp (k l : ℕ) (f : AdicSeries 𝒪[K]) :
    hasseDeriv K k (hasseDeriv K l f) = (k + l).choose k • hasseDeriv K (k + l) f := by
  ext n
  exact Subtype.ext_iff.mp (hasseDeriv_comp_coeff K k l f n)


/-- The derivative of a Laurent series. -/
def derivative : AdicSeries 𝒪[K] →ₗ[𝒪[K]] AdicSeries 𝒪[K] := hasseDeriv K 1

@[simp]
theorem derivative_apply (f : AdicSeries 𝒪[K]) : derivative K f =
 hasseDeriv K 1 f := rfl

theorem derivative_iterate (k : ℕ) (f : AdicSeries 𝒪[K]) :
    (derivative K)^[k] f = k.factorial • (hasseDeriv K k f) := by
  ext n
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih, derivative_apply, hasseDeriv_comp,
      Nat.choose_symm_add, Nat.choose_one_right, Nat.factorial, mul_nsmul]


theorem derivative_iterate_coeff (k : ℕ) (f : AdicSeries 𝒪[K]) (n : ℤ) :
    ((derivative K)^[k] f).coeff n = (descPochhammer ℤ k).smeval (n + k) • f.coeff (n + k) := by
  rw [derivative_iterate, coeff_nsmul, Pi.smul_apply, hasseDeriv_coeff,
    Ring.descPochhammer_eq_factorial_smul_choose, smul_assoc]


theorem derivative_map_single_eq_one :derivative K (single 1 1)=1:=by
  ext n
  simp only [derivative_apply, hasseDeriv_single, Nat.cast_one, sub_self, Ring.choose_one_right',
    pow_one, one_smul, single_zero_one, coeff_one]


variable [CompleteSpace K]
theorem derivative_mul {f g : AdicSeries 𝒪[K]} :
    derivative K (f * g) = f • derivative K g + g • derivative K f := by
  sorry

theorem derivative_one : derivative K (1 : AdicSeries 𝒪[K]) = 0 := by
  ext n
  simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right', pow_one,
    coeff_one, smul_ite, zsmul_eq_mul, coeff_zero]
  split_ifs with h
  · simpa [← Int.cast_add, h]
  · simp


noncomputable def derivative' : Derivation 𝒪[K] (AdicSeries 𝒪[K]) (AdicSeries 𝒪[K]) where
  toFun := derivative K
  map_add' := (derivative K).map_add
  map_smul' r f := by simpa using (derivative K).map_smul r f
  map_one_eq_zero' := derivative_one K
  leibniz' f g := derivative_mul K

theorem derivative_map_one_eq_zero':derivative' K 1 = 0 :=by
  exact Derivation.map_one_eq_zero (derivative' K)

theorem derivative_map_single_eq_one' :derivative' K (single 1 1)=1:=by
  exact derivative_map_single_eq_one K

theorem derivative_unfold {f : AdicSeries 𝒪[K]}:derivative' K f
= derivative K f := rfl


-- i dont know how to solve it T T
theorem KaehlerDifferential_AS_D_apply {P : AdicSeries 𝒪[K]} :
(KaehlerDifferential.D 𝒪[K] _ P) =(derivative' _ P) • (KaehlerDifferential.D
 _ _ (single 1 (1 : 𝒪[K]))) :=by
  sorry


noncomputable def KaehlerDifferential_equiv :  Ω[(AdicSeries 𝒪[K]) ⁄𝒪[K]]
≃ₗ[(AdicSeries 𝒪[K])] (AdicSeries 𝒪[K])  where
   __ := (derivative' K).liftKaehlerDifferential
   invFun :=(Algebra.lsmul 𝒪[K] 𝒪[K] _).toLinearMap.flip
     (KaehlerDifferential.D 𝒪[K] (AdicSeries 𝒪[K]) (single 1 (1 : 𝒪[K])))
   left_inv :=by
    intro x
    sorry
   right_inv :=by
    intro x
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_coe,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    rw[derivative_unfold,derivative_map_single_eq_one]
    simp only [mul_one]

noncomputable def Residue : Ω[(AdicSeries 𝒪[K]) ⁄ 𝒪[K]] →ₗ[𝒪[K]] 𝒪[K] where
  toFun a :=(KaehlerDifferential_equiv K a).coeff (-1)
  map_add' a b:=by
   simp only [map_add, Int.reduceNeg, coeff_add]
  map_smul' r a:=by
    unfold KaehlerDifferential_equiv
    simp only [LinearEquiv.coe_mk, LinearMap.map_smul_of_tower, Int.reduceNeg, coeff_smul,
      smul_eq_mul, RingHom.id_apply]

lemma equiv_to_derivative :
    ((KaehlerDifferential_equiv K).compDer)
      (KaehlerDifferential.D 𝒪[K] (AdicSeries 𝒪[K])) = derivative' K := by
  unfold   KaehlerDifferential_equiv
  simp
  exact Derivation.liftKaehlerDifferential_comp _

noncomputable abbrev DerBasis := (PowerSeries.binomialSeries 𝒪[K] (-1 : ℤ)) •
(KaehlerDifferential.D 𝒪[K] (AdicSeries 𝒪[K]) (single 1 1))

theorem Differential_trans (x : ℤ_[p]) (f : AdicSeries 𝒪[K]) :
 (derivative' K).liftKaehlerDifferential ((PowerSeries.binomialSeries 𝒪[K] x) •
 f • (DerBasis K)) = (PowerSeries.binomialSeries 𝒪[K] x) • f  := by
  simp only [LinearMap.map_smul_of_tower, map_smul, Int.reduceNeg,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, Algebra.mul_smul_comm]
  sorry

theorem Continuous_of_Residue (f : AdicSeries 𝒪[K])
:(fun (x:ℤ_[p]) ↦ Residue K ( (PowerSeries.binomialSeries 𝒪[K] x) • f • (DerBasis K)))
=((PadicInt.mahlerEquiv (p:=p) 𝒪[K]).symm (⟨⟨(fun n : ℕ ↦  f.coeff (- (n + 1) : ℤ ) ), continuous_of_discreteTopology⟩,
cocompact_eq_atTop (α := ℕ) ▸ TendstoZero _ _  ⟩)).comp ⟨(fun x :ℤ_[p] => x - 1),continuous_sub_right 1⟩  :=by
  sorry
/-  ext x
  unfold PadicInt.mahlerEquiv PadicInt.mahlerSeries  Residue KaehlerDifferential_equiv DerBasis
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw[Differential_trans _ _]
  refine Subtype.ext_iff.mp ?_
  simp only [coeff_mul]
  unfold BoundedSeriesEmbadding  binomialSeries LinearIsometryEquiv.symm
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.binomialSeries_coeff, ite_mul, zero_mul, Algebra.smul_mul_assoc, one_mul]
  simp only [ LinearIsometryEquiv.coe_mk,
    LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,
     ← (ContinuousMap.tsum_apply (PadicInt.hasSum_mahlerSeries (p:=p) (E:=E) (TendstoZero f)).summable (x-1))]
  rw[eq_comm]
  refine Equiv.tsum_eq_tsum_of_support ?_ fun y ↦ ?_
  refine (Set.BijOn.equiv (fun n =>⟨⟨n,-1+-(n:ℤ)⟩,by simp only [Set.top_eq_univ,
     Int.reduceNeg, Set.mem_addAntidiagonal, Set.mem_univ, add_neg_cancel_comm_assoc, and_self]⟩) ?_)
  constructor
  · intro s hs
    simp only [Set.top_eq_univ, Int.reduceNeg, mem_support, Int.natAbs_cast, ne_eq, ite_eq_left_iff,
      not_lt, Nat.cast_nonneg, forall_const]
    simp only [neg_add_rev, Int.reduceNeg,Function.mem_support, ne_eq] at hs
    unfold PadicInt.mahlerTerm  mahler at hs
    simp only [Int.reduceNeg, ContinuousMap.coe_smul', ContinuousMap.coe_mk,
      ContinuousMap.coe_const, Pi.smul_apply', const_apply] at hs
    exact hs
  constructor
  · refine Injective.injOn ?_
    intro x y sx
    simp only [Set.top_eq_univ, Int.reduceNeg, Subtype.mk.injEq, Prod.mk.injEq, Nat.cast_inj,
      add_right_inj, neg_inj, and_self] at sx
    exact sx
  intro g hg
  simp only [Set.top_eq_univ, Int.reduceNeg, neg_add_rev, Set.mem_image, mem_support, ne_eq]
  simp only [Set.top_eq_univ, Int.reduceNeg, mem_support, ne_eq, ite_eq_left_iff, not_lt,
    Classical.not_imp] at hg
  rcases hg with ⟨s1,s2⟩
  use (g.1.1).natAbs
  constructor
  unfold PadicInt.mahlerTerm  mahler
  simp only [Set.top_eq_univ, Int.reduceNeg, Int.natCast_natAbs, ContinuousMap.coe_smul',
    ContinuousMap.coe_mk, ContinuousMap.coe_const, Pi.smul_apply', const_apply]
  have :-1+ -|(g.1.1)|=g.1.2 :=by
    simp only [← g.2.2.2, Set.top_eq_univ, Int.reduceNeg]
    calc
     _=(g.1).2+((g.1).1 + -|(g.1).1|) :=by rw[add_comm (g.1).1 (g.1).2 ,add_assoc (g.1).2 (g.1).1 (-|(g.1).1|)]
     _=_:=by
      simp only [Set.top_eq_univ, Int.reduceNeg, add_eq_left]
      refine add_neg_eq_zero.mpr (Eq.symm (abs_of_nonneg s1))
  rw[this]
  exact s2
  refine Set.AddAntidiagonal.eq_of_fst_eq_fst ?_
  simp only [Set.top_eq_univ, Int.reduceNeg, Int.natCast_natAbs, abs_eq_self]
  exact s1
  unfold Set.BijOn.equiv Set.MapsTo.restrict Equiv.ofBijective Subtype.map
  simp only [Set.top_eq_univ, Int.reduceNeg, Equiv.coe_fn_mk, Int.natAbs_cast, neg_add_rev]
  rcases y with ⟨y1,sy1⟩
  unfold PadicInt.mahlerTerm  mahler
  simp only [Int.reduceNeg, ContinuousMap.coe_smul', ContinuousMap.coe_mk, ContinuousMap.coe_const,
    Pi.smul_apply', const_apply, ite_eq_right_iff, isEmpty_Prop, not_lt, Nat.cast_nonneg,
    IsEmpty.forall_iff]

-/

noncomputable def Colmez_Transform : (AdicSeries 𝒪[K]) →ₗ[ℤ_[p]] C(ℤ_[p] , 𝒪[K])where
  toFun f:= {
    toFun x:=Residue K ((PowerSeries.binomialSeries 𝒪[K] x) • f • (DerBasis K))
    continuous_toFun := by
     rw[Continuous_of_Residue]
     simp only [neg_add_rev, Int.reduceNeg, ContinuousMap.coe_comp, ContinuousMap.coe_mk]
     refine Continuous.comp ((PadicInt.mahlerEquiv 𝒪[K]).symm _).2 (continuous_sub_right _)
  }
  map_add' a b:=by
    ext x
    simp only [add_smul,smul_add, ContinuousMap.coe_mk, ContinuousMap.add_apply,map_add]

  map_smul' a b:=by
    sorry
   /- simp only[Continuous_of_Residue]
    ext n
    unfold PadicInt.mahlerEquiv  LinearIsometryEquiv.symm PadicInt.mahlerSeries
    simp only [coeff_smul, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
      RingHom.id_apply, ContinuousMap.coe_comp, ContinuousMap.coe_smul, Pi.smul_apply, comp_apply
      ,← (ContinuousMap.tsum_apply (PadicInt.hasSum_mahlerSeries (p:=p) (E:=E) (TendstoZero b)).summable (n-1)),
     ← (ContinuousMap.tsum_apply (PadicInt.hasSum_mahlerSeries (p:=p) (E:=E)
      (hassum_smul (TendstoZero b) a)).summable (n-1)),← Summable.tsum_const_smul a  ((ContinuousMap.hasSum_apply
    (PadicInt.hasSum_mahlerSeries (p:=p) (E:=E) (TendstoZero b) ) (n-1)).summable ) ]
    refine tsum_congr (fun l =>?_)
    unfold PadicInt.mahlerTerm
    simp only [neg_add_rev, Int.reduceNeg, ContinuousMap.coe_smul', ContinuousMap.coe_const,
      Pi.smul_apply', const_apply]
    exact smul_comm ((mahler l) (n - 1)) a (b.coeff _)-/

lemma Colmez_Transform_equiv (f: AdicSeries 𝒪[K]): Colmez_Transform p K f = ((PadicInt.mahlerEquiv 𝒪[K]).symm (⟨⟨(fun n:ℕ ↦  f.coeff (-(n+1):ℤ )),continuous_of_discreteTopology⟩,
cocompact_eq_atTop (α := ℕ) ▸ TendstoZero _ _ ⟩)).comp ⟨(fun x:ℤ_[p]=> x-1),continuous_sub_right 1⟩ :=by
  unfold Colmez_Transform
  ext g
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, neg_add_rev, Int.reduceNeg,
   Continuous_of_Residue]


theorem Colmez_Transform_surjective :Function.Surjective (Colmez_Transform p K) :=by
  intro f
  simp only[Colmez_Transform_equiv]
  have sm1:((⟨(fun x:ℤ_[p]=> x - 1),continuous_sub_right 1⟩:C(ℤ_[p],ℤ_[p]))).comp
    ⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩=ContinuousMap.id ℤ_[p] :=by
      refine ContinuousMap.ext (by simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        add_sub_cancel_right, ContinuousMap.id_apply, implies_true])
  refine ⟨⟨fun n => if n ≥ 0 then 0 else ((PadicInt.mahlerEquiv 𝒪[K] (f.comp ⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩)) (n+1).natAbs) ,
    NormedAddCommGroup.tendsto_atBot.mpr fun s hs => ?_⟩ ,?_⟩
  have:=(PadicInt.mahlerEquiv 𝒪[K] (f.comp ⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩)).2
  simp only [ContinuousMap.toFun_eq_coe, ZeroAtInftyContinuousMap.coe_toContinuousMap,
    cocompact_eq_atTop, NormedAddCommGroup.tendsto_atTop, sub_zero] at this
  choose u sw using (this s hs)
  use (-u-1)
  intro g hs1
  rcases (Decidable.em (g ≥ 0)) with l1|l21
  simp only [ge_iff_le, l1, ↓reduceIte, sub_self, norm_zero]
  exact hs
  simp only [ge_iff_le, l21, ↓reduceIte, sub_zero]
  have: (g+1).natAbs≥ u :=by
   refine Int.ofNat_le.mp ?_
   have sl:((g+1).natAbs)≥ -(g+1) :=by
    rcases ( Decidable.em (g + 1 ≥ 0)) with l1|l2
    refine Int.add_nonneg_iff_neg_le.mp (le_trans l1 (Int.le.intro (g + 1).natAbs (by ring)))
    simp only [Int.ofNat_natAbs_of_nonpos (Int.add_one_le_of_not_le l21), neg_add_rev,
      Int.reduceNeg, ge_iff_le, le_refl]
   have:u≤ -(g+1) :=by linarith[hs1]
   refine le_trans  this sl
  simpa only [gt_iff_lt] using (sw _ this)

  rw[← ContinuousMap.cancel_right (g:=⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩),
  ContinuousMap.comp_assoc,sm1,ContinuousMap.comp_id]
  simp only [neg_add_rev, Int.reduceNeg, neg_add_cancel_comm, Int.natAbs_neg,
   ← EmbeddingLike.apply_eq_iff_eq (PadicInt.mahlerEquiv 𝒪[K]), LinearIsometryEquiv.apply_symm_apply]
  ext n
  simp [Int.reduceNeg, ZeroAtInftyContinuousMap.coe_mk]
  intro hs
  have:¬ (n:ℤ)≤ -1 :=by
    refine Int.not_le.mpr  (Int.compare_eq_lt.mp rfl)
  exact False.elim (this hs)
  intro s
  use s-1
  simp only [ContinuousMap.coe_mk, sub_add_cancel]


variable[CharZero K]

theorem Colmez_exact_sequence : Function.Exact ((PowerSeriesEmbadding K) ∘
(PadicInt.Amice_Transform p K))  (Colmez_Transform p K) :=by
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  ext n h
  simp [Colmez_Transform_equiv]
  unfold LinearIsometryEquiv.symm PadicInt.mahlerEquiv PadicInt.mahlerSeries
  simp only [ LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,
  ZeroAtInftyContinuousMap.coe_mk,← (ContinuousMap.tsum_apply (PadicInt.hasSum_mahlerSeries (p:=p) (E:=E)
  (TendstoZero _ ((PowerSeriesEmbadding _ (PadicInt.Amice_Transform p K n))))).summable (h-1))]
  unfold PadicInt.mahlerTerm PowerSeriesEmbadding
  simp[show ∀ n :ℕ ,(n: ℤ) >-1 by exact fun n ↦ (fun {a b} ↦ Int.compare_eq_lt.mp) rfl]
  change ((PadicInt.mahlerEquiv (p := p) 𝒪[K]).symm 0) (h - 1) = 0
  rw [map_zero]
  rfl
  intro s gs
  have: (Colmez_Transform p K s).comp ⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩  =0 :=by
    ext n
    simp only [gs, ContinuousMap.zero_comp, ContinuousMap.zero_apply]
  have:= (LinearIsometryEquiv.map_eq_zero_iff (PadicInt.mahlerEquiv 𝒪[K])).mpr this
  have sm1:((⟨(fun x:ℤ_[p]=> x-1),continuous_sub_right 1⟩:C(ℤ_[p],ℤ_[p]))).comp
    ⟨(fun x:ℤ_[p]=> x+1),continuous_add_right 1⟩=ContinuousMap.id ℤ_[p] :=by
    refine ContinuousMap.ext (by simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
       add_sub_cancel_right, ContinuousMap.id_apply, implies_true])
  rw[Colmez_Transform_equiv,ContinuousMap.comp_assoc,sm1,ContinuousMap.comp_id] at this
  simp only [neg_add_rev, Int.reduceNeg, LinearIsometryEquiv.apply_symm_apply] at this
  simp [Set.mem_range]
  use (PowerSeries.mk (fun n => s.coeff n))
  simp only [PowerSeriesEmbadding, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    coeff_mk]
  ext n
  rcases (Int.lt_or_le n 0) with l1|l2
  simp only [l1, ↓reduceIte, ZeroMemClass.coe_zero]
  have sm2 {a :C₀(ℕ, 𝒪[K])}(sa : a=0 )(n : ℕ): a.1.1 n=0 :=by
    simp only [sa, ContinuousMap.toFun_eq_coe, ZeroAtInftyContinuousMap.coe_toContinuousMap,
      ZeroAtInftyContinuousMap.coe_zero, Pi.zero_apply]
  have sm2:=sm2 this (n+1).natAbs
  simp only [Int.reduceNeg] at sm2
  have:-1+-(n+1).natAbs=n :=by
    refine neg_add_eq_of_eq_add ?_
    rw[add_comm 1 n]
    exact Eq.symm (Int.eq_neg_natAbs_of_nonpos l1)
  rw[← this, sm2]
  simp
  simp [Int.not_lt_of_ge l2, ↓reduceIte,abs_of_nonneg l2]
