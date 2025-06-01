import PadicFunctionalAnalysis.AdicSeries2


open Finset Function Filter Metric KaehlerDifferential
noncomputable section
namespace AdicSeries

variable {R : Type*}{E : Type*}[NormedleOneCommRing E][IsUltrametricDist E]
[CompleteSpace E][NormMulClass E][CommRing R] [Algebra R E]


noncomputable def derivative' (R : Type*){E : Type*}[NormedleOneCommRing E][IsUltrametricDist E]
[CompleteSpace E][NormMulClass E][CommRing R] [Algebra R E]
 : Derivation R (AdicSeries E) (AdicSeries E) where
   toFun :=derivative R
   map_add' _ _ :=by simp only [derivative_apply, map_add]
   map_smul' _ _ :=by simp only [map_smul, derivative_apply, RingHom.id_apply]
   map_one_eq_zero' :=by
     ext n
     simp only [LinearMap.coe_mk, AddHom.coe_mk, derivative_apply, hasseDeriv_coeff, Nat.cast_one,
       Ring.choose_one_right', pow_one, coeff_one, smul_ite, zsmul_eq_mul, Int.cast_add,
       Int.cast_one, mul_one, smul_zero, coeff_zero, ite_eq_right_iff]
     intro s
     have: n=-1 :=by exact (Int.add_left_inj 1).mp s
     rw[this]
     simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_add_cancel]
   leibniz' _ _:=by
     simp only [LinearMap.coe_mk, AddHom.coe_mk,derivative_mul]


@[simp]
theorem derivative_map_one_eq_zero':derivative' R (1:(AdicSeries E))=0 :=by
exact Derivation.map_one_eq_zero (derivative' R)

@[simp]
theorem derivative_unfold {f :(AdicSeries E)}:derivative' R f=derivative R f :=rfl


theorem KaehlerDifferential_AS_D_apply {P : (AdicSeries E)} :
(D E _ P) =(derivative' E P) • (D E _ (single 1 1)) :=by
  sorry

noncomputable def KaehlerDifferential_equiv :  Ω[(AdicSeries E) ⁄E]
≃ₗ[(AdicSeries E)] (AdicSeries E)  where
   __ := (derivative' E).liftKaehlerDifferential
   invFun :=(Algebra.lsmul E E _).toLinearMap.flip (D E (AdicSeries E) (single 1 1))
   left_inv :=by
    intro x
    obtain ⟨x, rfl⟩ := linearCombination_surjective _ _ x
    induction' x using Finsupp.induction_linear with x y hx hy x y
    · simp only [map_zero, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
      AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    · simp only [map_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, Algebra.lsmul_coe] at *; simp only [*]
    ·  rw[KaehlerDifferential_AS_D_apply]
       simp only [Finsupp.linearCombination_single, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
         map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, LinearMap.flip_apply,
         AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply, Algebra.lsmul_coe,derivative_unfold]
       rw[derivative_map_single_eq_one,KaehlerDifferential_AS_D_apply ,KaehlerDifferential_AS_D_apply (P:=x),
        derivative_unfold,derivative_unfold,derivative_map_single_eq_one]
       simp only [derivative_apply, one_smul]
   right_inv :=by
    intro x
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_coe,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    rw[derivative_unfold,derivative_map_single_eq_one]
    simp only [mul_one]


noncomputable def Residue :
Ω[(AdicSeries E) ⁄E] →ₗ[E] E where
  toFun a :=(KaehlerDifferential_equiv a).coeff (-1)
  map_add' a b:=by simp only [map_add, Int.reduceNeg, coeff_add]
  map_smul' r a:=by
    unfold KaehlerDifferential_equiv
    simp only [LinearEquiv.coe_mk, LinearMap.map_smul_of_tower, Int.reduceNeg, coeff_smul,
      smul_eq_mul, RingHom.id_apply]


lemma equiv_to_derivative :
 (KaehlerDifferential_equiv).compDer (D E (AdicSeries E)) = derivative (p:=p) :=by
  unfold   KaehlerDifferential_equiv
  simp
  exact Derivation.liftKaehlerDifferential_comp _


noncomputable def DerBasis :=((PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p])):ℤ_[p]⸨X⸩)•
(D ℤ_[p] ℤ_[p]⦃X⦄_[p]  (single (p:=p) 1 1))
lemma Coeff_equiv(f:ℤ_[p]⸨X⸩)(n:ℤ):coeff n (algebraMap _ ℤ_[p]⦃X⦄_[p] f)= f.coeff n :=by
  have: (AdicCompletion.mk (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩) (algebraMap _  _ f)
    =(algebraMap _ ℤ_[p]⦃X⦄_[p] f):=rfl
  rw[adic_lift _ _ _ this]
  simp only [cauchy_equiv,LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply]
  have(n_1:ℕ ):((algebraMap (HahnSeries ℤ ℤ_[p]) (AdicCompletion.AdicCauchySequence (Ideal.span {(p:ℤ_[p]⸨X⸩)}) ℤ_[p]⸨X⸩))
                  f)  n_1 = f:=by rfl
  simp only [this]
  calc
   _= CauSeq.lim (const  norm (f.coeff n)) :=by rfl
   _=f.coeff n :=by exact lim_const _

lemma Continuous_of_Residue (f:ℤ_[p]⦃X⦄_[p])
:(fun (x:ℤ_[p]) ↦ Residue (p:=p) (((HahnSeries.ofPowerSeries ℤ ℤ_[p])
(PowerSeries.binomialSeries ℤ_[p] x) • f) • (DerBasis (p:=p))))=
(mahlerEquiv ℤ_[p]).symm (⟨⟨(fun n:ℕ ↦  (coeff (-(n+1):ℤ ) f)),
continuous_of_discreteTopology⟩, cocompact_eq_atTop (α := ℕ) ▸ Tends_to_Zero_1 _ ⟩)∘
  (fun x:ℤ_[p]=> (x-1)) :=by
   ext x
   unfold mahlerEquiv mahlerSeries  Residue KaehlerDifferential_equiv DerBasis
   simp only [ Function.comp_apply,smul_assoc, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
   simp only [ LinearEquiv.coe_mk, LinearMap.map_smul_of_tower, map_smul, smul_eq_mul,
      LinearEquiv.coe_coe, Function.comp_apply]
   have: (derivative (p:=p)).liftKaehlerDifferential (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
   (ℤ_[p]⸨X⸩)) (single (p:=p) 1 1))   =1 :=by
    calc
     _=(KaehlerDifferential_equiv (p:=p)).compDer (D ℤ_[p] (AdicCompletion (Ideal.span {(p:ℤ_[p]⸨X⸩)})
       (ℤ_[p]⸨X⸩)) )  (single (p:=p) 1 1) :=rfl
     _= derivative (p:=p) (single (p:=p) 1 1) :=by rw[equiv_to_derivative]
     _=_:=by  rw[derivative_single]
   rw[this]

   have l1(a :ℤ_[p]⸨X⸩)(b:ℤ_[p]⦃X⦄_[p]):
    a•b=  algebraMap _ ℤ_[p]⦃X⦄_[p] a *b :=rfl
   have:((HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] x) •
      (f * (HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p])) • 1))=
   (HahnSeries.ofPowerSeries ℤ ℤ_[p]) (PowerSeries.binomialSeries ℤ_[p] (x-1))•f :=by
     simp only[l1]
     have:(PowerSeries.binomialSeries ℤ_[p] (x-1))=(PowerSeries.binomialSeries ℤ_[p] (x))*(PowerSeries.binomialSeries ℤ_[p] (-1:ℤ_[p]))
      :=by
        rw[← PowerSeries.binomialSeries_add]
        ring_nf
     rw[this]
     simp only [Int.reduceNeg, mul_one, map_mul]
     ring_nf
   rw[this,l1,coeff_mul]
   simp only[Coeff_equiv,PowerSeries.coeff_coe]
   unfold LinearIsometryEquiv.symm
   simp only [ ite_mul, zero_mul,
     LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,PowerSeries.binomialSeries_coeff,
     Eq.symm (ContinuousMap.tsum_apply (hasSum_mahlerSeries (Tends_to_Zero_1 f)).summable (x-1))]
   rw[eq_comm]
   refine Equiv.tsum_eq_tsum_of_support ?_ fun y ↦ ?_
   refine (Set.BijOn.equiv (fun n =>⟨⟨n,-1+-(n:ℤ)⟩,by simp only [Set.top_eq_univ,
     Int.reduceNeg, Set.mem_addAntidiagonal, Set.mem_univ, add_neg_cancel_comm_assoc, and_self]⟩) ?_)
   constructor
   · intro s hs
     simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul, mul_one, Function.mem_support, Int.natAbs_natCast, ne_eq,
       ite_eq_left_iff, not_lt, Nat.cast_nonneg, mul_eq_zero, forall_const, not_or]
     simp only [neg_add_rev, Int.reduceNeg,Function.mem_support, ne_eq] at hs
     unfold mahlerTerm  mahler at hs
     simp only [Int.reduceNeg,smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
       mul_eq_zero, not_or] at hs
     exact hs
   constructor
   · intro x hx s sx
     simp only [Set.top_eq_univ, Int.reduceNeg, Subtype.mk.injEq, Prod.mk.injEq, Nat.cast_inj,
       add_right_inj, neg_inj, and_self, imp_self]
   intro r hs
   simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul, mul_one,
    Function.mem_support, ne_eq, ite_eq_left_iff, not_lt,
     mul_eq_zero, Classical.not_imp, not_or] at hs
   simp only [Set.top_eq_univ, Int.reduceNeg, neg_add_rev, Set.mem_image, Function.mem_support, ne_eq]
   unfold mahlerTerm  mahler
   simp only [Int.reduceNeg, smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
     mul_eq_zero, not_or]
   use (r.1.1).natAbs
   have:(r.1.1).natAbs =r.1.1:=by
    simp only [Set.top_eq_univ, Int.reduceNeg, Int.natCast_natAbs,
     abs_eq_self]
    exact hs.1
   simp only[this]
   have:r.1.2=-1+-r.1.1 :=by
    have:=r.2.2.2
    simp only [Set.top_eq_univ, Int.reduceNeg] at this
    simp only[←this]
    ring
   refine ⟨⟨hs.2.1,?_⟩,?_⟩
   rw[← this]
   exact hs.2.2
   exact Set.AddAntidiagonal.eq_of_snd_eq_snd (id (Eq.symm this))
   rcases y with ⟨y1,y2⟩
   unfold Set.BijOn.equiv Equiv.ofBijective Set.MapsTo.restrict
   simp only [Set.top_eq_univ, Int.reduceNeg, smul_eq_mul,Int.natAbs_natCast, ne_eq, id_eq, ContinuousMap.mul_apply,
     ContinuousMap.coe_mk, ContinuousMap.const_apply, eq_mp_eq_cast, eq_mpr_eq_cast,
     Nat.rawCast.eq_1, Nat.cast_id, Int.cast_ofNat_Int, Int.rawCast.eq_1, Int.cast_eq,
     Int.ofNat_eq_coe, Equiv.coe_fn_mk, Subtype.map_coe, mul_one, neg_add_rev,
     ( Int.not_ofNat_neg y1),↓reduceIte]
   unfold mahlerTerm  mahler
   simp only [Int.reduceNeg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
     smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]











noncomputable def AdicCompletion_to_Continuousfun :
ℤ_[p]⦃X⦄_[p] →ₗ[ℤ_[p]] C(ℤ_[p] ,ℤ_[p])where
  toFun f:= {
    toFun x:= Residue (( (((PowerSeries.binomialSeries ℤ_[p] x):ℤ_[p]⸨X⸩)•f)• (DerBasis (p:=p))))
    continuous_toFun := by
     rw[Continuous_of_Residue]
     refine Continuous.comp ((mahlerEquiv ℤ_[p]).symm _).2 (continuous_sub_right _)
  }
  map_add' a b:=by
    ext x
    simp only [smul_add, ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw[Module.add_smul _ _ DerBasis,map_add Residue _ _ ]
  map_smul' a b:=by
    ext x
    unfold Residue KaehlerDifferential_equiv
    have l1(a :ℤ_[p]⸨X⸩)(b:ℤ_[p]⦃X⦄_[p]):
    a•b=  algebraMap _ ℤ_[p]⦃X⦄_[p] a *b :=rfl
    simp only [Int.reduceNeg, LinearEquiv.coe_mk, smul_assoc, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.map_smul_of_tower,
      map_smul, smul_eq_mul, ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.coe_smul,
      Pi.smul_apply,l1,mul_comm _ (a • b),Int.reduceNeg, Algebra.smul_mul_assoc, map_smul]
    ring_nf


theorem Colmez_exact_sequence : Function.Exact ((Amice_Trans_PowerSeries (p:=p)) ∘
(Amice_iso_2 (p:=p)).toLinearMap)
  (AdicCompletion_to_Continuousfun (p:=p)) :=by
   have gs (n:(C(ℤ_[p], ℤ_[p]) →L[ℤ_[p]] ℤ_[p]) ):(Amice_Trans_PowerSeries (Amice_iso_2 n)) =(algebraMap ℤ_[p]⸨X⸩ (AdicCompletion
     (Ideal.span {(p:ℤ_[p]⸨X⸩)}) (ℤ_[p]⸨X⸩)) (Amice_iso_2 n)) :=by
      rfl
   refine Function.Exact.of_comp_of_mem_range ?_ ?_
   ext n h
   simp only [Function.comp_apply, AlgEquiv.toLinearMap_apply, Pi.zero_apply,
     ContinuousMap.zero_apply]
   unfold AdicCompletion_to_Continuousfun
   simp only [ LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
   have:=Continuous_of_Residue (p:=p) (Amice_Trans_PowerSeries (Amice_iso_2 n))
   rw[congrFun (Continuous_of_Residue (p:=p) (Amice_Trans_PowerSeries (Amice_iso_2 n)) ) h]
   unfold mahlerEquiv mahlerSeries LinearIsometryEquiv.symm
   simp only [ Int.reduceNeg,Function.comp_apply,Int.reduceNeg,Int.reduceNeg,
     LinearIsometryEquiv.coe_mk, LinearEquiv.coe_symm_mk, ZeroAtInftyContinuousMap.coe_mk,
     Eq.symm (ContinuousMap.tsum_apply (hasSum_mahlerSeries (Tends_to_Zero_1 _)).summable (h-1)),
   ]
   rw[gs]
   simp only[Coeff_equiv,PowerSeries.coeff_coe]
   have(i:ℕ): -((i:ℤ )+1)<0 :=by exact Int.sign_eq_neg_one_iff_neg.mp rfl
   simp only[this,↓reduceIte]
   unfold mahlerTerm mahler
   simp only [smul_eq_mul, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
     mul_zero, tsum_zero]
   intro x hx
   unfold AdicCompletion_to_Continuousfun at hx
   simp only [smul_assoc, LinearMap.coe_mk, AddHom.coe_mk] at hx
   have g2(a:C(ℤ_[p],ℤ_[p]))( ha:a=0) :  a.1=0 :=by
    exact
     (AddSemiconjBy.eq_zero_iff (ContinuousMap.toFun 0)
           (congrFun (congrArg HAdd.hAdd (congrArg ContinuousMap.toFun (id (Eq.symm ha))))
             (ContinuousMap.toFun 0))).mp
       rfl
   have:=g2 _ hx
   simp at this
   have l2:=Continuous_of_Residue (p:=p) x
   simp only [smul_assoc] at l2
   simp only[l2] at this
   simp only [Set.mem_range, Function.comp_apply, AlgEquiv.toLinearMap_apply]
   use Amice_iso_2.symm (PowerSeries.mk (fun (n:ℕ)=> coeff n x))
   have:(mahlerEquiv (p:=p) ℤ_[p]).symm (⟨⟨(fun n:ℕ ↦  (coeff (-(n+1):ℤ ) x)),
continuous_of_discreteTopology⟩, cocompact_eq_atTop (α := ℕ) ▸ Tends_to_Zero_1 _ ⟩) =0 :=by
     ext r
     simp only [ContinuousMap.zero_apply]
     have:=congrFun this (r+1)
     simp only [Int.reduceNeg,add_sub_cancel_right,
      Pi.zero_apply,Function.comp_apply] at this
     exact this
   rw[LinearIsometryEquiv.map_eq_zero_iff] at this
   have g1(a:C₀(ℕ,ℤ_[p]))( ha:a=0) :  a.1.1=0 :=by
     exact
       (AddSemiconjBy.eq_zero_iff a.toFun
             (congrArg (HAdd.hAdd a.toFun)
               (congrArg ContinuousMap.toFun
                 (congrArg ZeroAtInftyContinuousMap.toContinuousMap (id (Eq.symm ha)))))).mp
         rfl
   have sd:=(g1 _ this)
   simp only  at sd
   rw[gs _,help17]
   simp only [AlgEquiv.apply_symm_apply]
   ext n
   unfold Adic_Complection_equiv
   simp only [ help13, AlgEquiv.coe_mk,
     Equiv.coe_fn_mk, Coeff_equiv,PowerSeries.coeff_coe]
   rcases (Decidable.em (n < 0)) with l1|l2
   simp only[l1,↓reduceIte]
   have f1:=congrFun sd (n+1).natAbs
   have:(-(((n + 1).natAbs:ℤ) + 1))= n :=by
    simp only [neg_add_rev, Int.reduceNeg]
    calc
     _=-1 +((n+1)) :=by
       simp only [add_right_inj]
       exact Eq.symm (Int.eq_neg_natAbs_of_nonpos l1)
     _=_:=by ring
   simp only [this, Pi.zero_apply] at f1
   exact id (Eq.symm f1)
   simp only[l2,↓reduceIte]
   simp only [PowerSeries.coeff_mk]
   rw[Int.natAbs_of_nonneg (Int.not_lt.mp l2)]


end AdicSeries
