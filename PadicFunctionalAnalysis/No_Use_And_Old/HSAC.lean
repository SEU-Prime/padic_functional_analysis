import PadicFunctionalAnalysis.AmiceTrans
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Exact
import PadicFunctionalAnalysis.Lemmas2
import PadicFunctionalAnalysis.Lemma
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Kaehler.Basic


set_option maxHeartbeats 10000000000000
set_option synthInstance.maxHeartbeats 10000000000000

open Finset IsUltrametricDist NNReal Filter  CauSeq


open scoped fwdDiff ZeroAtInfty Topology  LaurentSeries PowerSeries

namespace AdicSeries


section HasseDeriv
/-- The Hasse derivative of Laurent series, as a linear map. -/
def hasseDeriv(R : Type*){E :Type*}[NormedleOneCommRing E][NormMulClass E]
[CommRing R] [Algebra R E](k:ℕ ):
   (AdicSeries E) →ₗ[R] (AdicSeries E) where
  toFun f :={
    coeff n:=(Ring.choose (n + k) k) • f.coeff (n + k)
    Zero_AtBot' :=by
      rw[NormedAddCommGroup.tendsto_atBot]
      intro s hs
      choose l1 l2 using (by simpa[NormedAddCommGroup.tendsto_atBot] using f.2)
      use (l1 s hs)-k
      intro ds ls
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, sub_zero, norm_mul]
      rw[← (one_mul s)]
      refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (NormedleOneCommRing.norm_one _)
        (l2 s hs (ds+k) ( Int.add_le_of_le_sub_right ls)) ( norm_nonneg _) (Real.zero_lt_one)
  }
  map_add' f g := by
    ext
    simp only [coeff_add, smul_add, zsmul_eq_mul, Int.cast_add, Int.cast_one]
  map_smul' r f := by
    ext n
    simp only [coeff_smul, zsmul_eq_mul, Algebra.mul_smul_comm, RingHom.id_apply]

variable {R : Type*}{E :Type*}[NormedleOneCommRing E][NormMulClass E]
[CommRing R] [Algebra R E]
@[simp]
theorem hasseDeriv_coeff (k : ℕ) (f : (AdicSeries E)) (n : ℤ) :
    (hasseDeriv R k f).coeff n = Ring.choose (n + k) k • f.coeff (n + k) :=
  rfl

@[simp]
theorem hasseDeriv_zero : hasseDeriv R 0 = LinearMap.id (M := (AdicSeries E)) := by
  ext f n
  simp

theorem hasseDeriv_single_add (k : ℕ) (n : ℤ) (x : E) :
    hasseDeriv R k (single (n + k) x) = single n ((Ring.choose (n + k) k) • x) := by
  ext m
  dsimp only [hasseDeriv_coeff]
  by_cases h : m = n
  · simp [h]
  · simp [h, show m + k ≠ n + k by omega]

@[simp]
theorem hasseDeriv_single (k : ℕ) (n : ℤ) (x : E) :
    hasseDeriv R k (single n x) = single (n - k) ((Ring.choose n k) • x) := by
  rw [← Int.sub_add_cancel n k, hasseDeriv_single_add, Int.sub_add_cancel n k]

theorem hasseDeriv_comp_coeff (k l : ℕ) (f : (AdicSeries E)) (n : ℤ) :
    (hasseDeriv R k (hasseDeriv E l f)).coeff n =
      ((Nat.choose (k + l) k) • hasseDeriv E (k + l) f).coeff n := by
  rw [coeff_nsmul]
  simp only [hasseDeriv_coeff, Pi.smul_apply, Nat.cast_add]
  rw [smul_smul, mul_comm, ← Ring.choose_add_smul_choose (n + k), add_assoc, Nat.choose_symm_add,
    smul_assoc]

@[simp]
theorem hasseDeriv_comp (k l : ℕ) (f : AdicSeries E) :
    hasseDeriv R k (hasseDeriv E l f) = (k + l).choose k • hasseDeriv R (k + l) f := by
  ext n
  simp [hasseDeriv_comp_coeff k l f n]

/-- The derivative of a Laurent series. -/
def derivative (R : Type*){E :Type*}[NormedleOneCommRing E][NormMulClass E]
[CommRing R] [Algebra R E] :
    AdicSeries E →ₗ[R] AdicSeries E :=
  hasseDeriv R 1

@[simp]
theorem derivative_apply (f : AdicSeries E) :
  derivative R  f  = hasseDeriv R 1 f := by
  exact rfl

theorem derivative_iterate (k : ℕ) (f : AdicSeries E) :
    (derivative R)^[k] f = k.factorial • (hasseDeriv R k f) := by
  ext n
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    sorry

@[simp]
theorem derivative_iterate_coeff (k : ℕ) (f : AdicSeries E) (n : ℤ) :
    ((derivative R)^[k] f).coeff n = (descPochhammer ℤ k).smeval (n + k) • f.coeff (n + k) := by
  rw [derivative_iterate, coeff_nsmul, Pi.smul_apply, hasseDeriv_coeff,
    Ring.descPochhammer_eq_factorial_smul_choose, smul_assoc]

lemma derivativefun_one : derivative R  (1 : AdicSeries E) = 0 :=by
 simp only [derivative_apply]
 ext n
 simp only [hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right', pow_one, coeff_one, smul_ite,
   zsmul_eq_mul, Int.cast_add, Int.cast_one, mul_one, smul_zero, coeff_zero, ite_eq_right_iff]
 intro sl
 have :n=-1 :=by
  refine Eq.symm (Int.neg_eq_of_add_eq_zero (by simpa[add_comm] ))
 rw[this]
 simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_add_cancel]


variable [IsUltrametricDist E][CompleteSpace E]
@[simp]
theorem derivative_mul (f g : AdicSeries E) :
    derivative R  (f * g) = f •(derivative R g) + g • (derivative R f)  :=by
    simp only [smul_eq_mul,mul_comm f _]
    have l1(g : AdicSeries E):Tendsto (fun n ↦ n*g.coeff n) atBot (𝓝 0) :=by
      rw[NormedAddCommGroup.tendsto_atBot]
      intro s hs
      choose l1 l2 using (by simpa[NormedAddCommGroup.tendsto_atBot] using g.2)
      use (l1 s hs)
      intro ds ls
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, sub_zero, norm_mul]
      rw[← (one_mul s)]
      refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (NormedleOneCommRing.norm_one _)
        (l2 s hs ds ls) ( norm_nonneg _) (Real.zero_lt_one)
    ext n
    simp only [hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right', pow_one, coeff_mul,
      coeff_add]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   (a.1.1 + 1) • (g.coeff (a.1.1 + 1))  * (f.coeff a.1.2)
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.1•
    (g.coeff a.1.1)  * (f.coeff a.1.2)  :=by
     refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
     refine Set.BijOn.equiv (fun x => (⟨(x.1.1+1, x.1.2),by
      simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
      calc
       _=(x.1.1+x.1.2)+1:=by ring
       _= _ :=by rw[x.2.2.2]
       ⟩
      :(Set.univ.addAntidiagonal Set.univ (n+1)) )) ?_
     constructor
     · intro s hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq] at hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq]
       exact hs
     · constructor
       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         intro x hx hxy
         simp at hxy
         refine Set.AddAntidiagonal.eq_of_snd_eq_snd hxy.2

       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         simp only [
           zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists,
           Set.mem_univ, true_and, Prod.exists]
         use (s.1.1-1)
         use s.1.2
         have :((s.1.1-1),s.1.2) ∈ (Set.addAntidiagonal ⊤ ⊤ n) :=by
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
          calc
           _=(s.1.1+s.1.2)-1:=by ring_nf
           _=_:=by
            rw[s.2.2.2]
            simp
         use this
         simp at this
         constructor
         · constructor
           · constructor
             · simp
               have:=hs.1.1
               simp at this
               exact this
             simp only [ sub_add_cancel]
             exact hs.1.2
           exact hs.2
         simp
     simp only [
       zsmul_eq_mul, Int.cast_add, Int.cast_one]
     unfold Set.BijOn.equiv
     simp only [ id_eq, Nat.rawCast.eq_1, Int.cast_ofNat_Int, Nat.cast_id, Int.reduceAdd, eq_mpr_eq_cast,
       Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Int.cast_add, Int.cast_one]
    simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right', pow_one,
      coeff_mul,this]
    have:  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
    (g.coeff (a.1.1))  * (a.1.2 + 1) •(f.coeff (a.1.2+1))
    = ∑' (a : (Set.addAntidiagonal ⊤ ⊤ (n+1))), a.1.2•
    (g.coeff a.1.1)  * (f.coeff a.1.2)  :=by
     refine Equiv.tsum_eq_tsum_of_support ?_ fun x ↦ ?_
     refine Set.BijOn.equiv (fun x => (⟨(x.1.1, x.1.2+1),by
      simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
      calc
       _=(x.1.1+x.1.2)+1:=by ring
       _= _ :=by rw[x.2.2.2]
       ⟩
      :(Set.univ.addAntidiagonal Set.univ (n+1)) )) ?_
     constructor
     · intro s hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq] at hs
       simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
         Function.mem_support, ne_eq]
       exact and_right_comm.mp (id (And.symm hs))
     · constructor
       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         intro x hx hxy
         simp at hxy
         refine Set.AddAntidiagonal.eq_of_snd_eq_snd hxy.2

       · intro s hs
         simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_inter_iff,
          Function.mem_support, ne_eq] at hs
         simp only [
           zsmul_eq_mul, Int.cast_add, Int.cast_one, Function.support_mul, Set.mem_image,
           Set.mem_inter_iff, Function.mem_support, ne_eq, Subtype.exists,
           Set.mem_univ, true_and, Prod.exists]
         use (s.1.1)
         use (s.1.2-1)
         have :((s.1.1),(s.1.2-1)) ∈ (Set.addAntidiagonal ⊤ ⊤ n) :=by
          simp only [Set.top_eq_univ, Set.mem_addAntidiagonal, Set.mem_univ, true_and]
          calc
           _=(s.1.1+s.1.2)-1:=by ring_nf
           _=_:=by
            rw[s.2.2.2]
            simp
         use this
         simp at this
         constructor
         · constructor
           · exact hs.1.2
           constructor
           · simp only [Set.top_eq_univ, Int.cast_sub, Int.cast_one, sub_add_cancel,
             Int.cast_eq_zero]
             have:= hs.1.1
             simp at this
             exact this
           · simp only [sub_add_cancel]
             exact hs.2
         simp only [Set.top_eq_univ, sub_add_cancel, Prod.mk.eta, Subtype.coe_eta]
     simp only [
       zsmul_eq_mul, Int.cast_add, Int.cast_one]
     unfold Set.BijOn.equiv
     simp only [Set.top_eq_univ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
       id_eq, Nat.rawCast.eq_1, Int.cast_ofNat_Int, Nat.cast_id, Int.reduceAdd, eq_mpr_eq_cast,
       Equiv.ofBijective_apply, Set.MapsTo.val_restrict_apply, Int.cast_add, Int.cast_one]
     ring


    rw[this,← Summable.tsum_add,zsmul_eq_mul,← Summable.tsum_mul_left]
    refine tsum_congr  ?_
    intro b
    have:= b.2.2.2
    simp only[← b.2.2.2, ← zsmul_eq_mul,add_zsmul,← smul_mul_assoc]
    ring
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (g.2) (f.2)
    exact (this)
    simp only[zsmul_eq_mul]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (l1 g) (f.2)
    exact this
    have(a b c :E) : a *b* c= b* (a* c) :=by group
    simp only[zsmul_eq_mul,this]
    have:=AdicSeries.Summable_of_addAntidiagonal (n+1) _ _
      (g.2) (l1 f)
    exact this



noncomputable def derivative' : Derivation R (AdicSeries E)  (AdicSeries E)where
  toFun a := (derivative R a)
  map_add' _ _:=map_add _ _ _
  map_smul' a b:= by
   simp only [map_smul, derivative_apply, RingHom.id_apply]
  map_one_eq_zero' :=derivativefun_one (R:=R)
  leibniz' a b :=by
   simp only [LinearMap.coe_mk, AddHom.coe_mk,derivative_mul]


@[simp]
theorem derivative_equiv (P : (AdicSeries E)): derivative' (R:=R) P  =(derivative R P) :=rfl



open KaehlerDifferential

lemma KaehlerDifferential_AS_D_apply (P : (AdicSeries E)) :
(D E _ P) =(derivative E P) • (D E _ (single 1 1)) :=by



  sorry

noncomputable def KaehlerDifferential_equiv :
 Ω[(AdicSeries E) ⁄E]
≃ₗ[(AdicSeries E)] (AdicSeries E) where
  __ := (derivative').liftKaehlerDifferential
  invFun :=(Algebra.lsmul E E _).toLinearMap.flip (D
  E (AdicSeries E)  (single 1 1))
  left_inv :=by
    intro x
    obtain ⟨x, rfl⟩ := linearCombination_surjective _ _ x
    induction' x using Finsupp.induction_linear with x y hx hy x y
    · simp
    · simp only [map_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply, Algebra.lsmul_coe] at *; simp only [*]
    ·  rw[KaehlerDifferential_AS_D_apply]
       simp only [Finsupp.linearCombination_single, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
         map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, LinearMap.flip_apply,
         AlgHom.toLinearMap_apply, map_mul, Module.End.mul_apply, Algebra.lsmul_coe]
       rw[← KaehlerDifferential_AS_D_apply (single 1 1),KaehlerDifferential_AS_D_apply x]
       simp only [derivative_equiv, derivative_apply]
  right_inv :=by
    intro x
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, Algebra.lsmul_coe,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    simp only [derivative_equiv, derivative_apply, hasseDeriv_single, Nat.cast_one, sub_self,
      Ring.choose_one_right', pow_one, one_smul, Algbra_map_equiv, map_one, mul_one]



end HasseDeriv

section Residue
variable { E :Type*}
[NormedleOneCommRing E] [IsUltrametricDist E] [CompleteSpace E][NormMulClass E](f g : E⸨X⸩)
instance : Coe E⸨X⸩ (AdicSeries E) := ⟨ HahnSeriesEmbadding  ⟩

noncomputable instance :
  Coe E⟦X⟧ (AdicSeries E) :=⟨ HahnSeriesEmbadding.comp (HahnSeries.ofPowerSeries ℤ E) ⟩


@[norm_cast]
theorem coe_zero : ((0 : E⸨X⸩) : (AdicSeries E)) = 0 :=
  HahnSeriesEmbadding.map_zero

@[norm_cast]
theorem coe_one : ((1 : E⸨X⸩) : (AdicSeries E)) = 1 :=
  HahnSeriesEmbadding.map_one

@[norm_cast]
theorem coe_add : ((f + g : E⸨X⸩) : (AdicSeries E)) = f + g :=
  HahnSeriesEmbadding.map_add _ _

@[norm_cast]
theorem coe_sub : (( f - g : E⸨X⸩) : (AdicSeries E)) = f - g :=by exact rfl

@[norm_cast]
theorem coe_neg :  ((  -g : E⸨X⸩) : (AdicSeries E)) =  -g  :=by exact rfl

@[norm_cast]
theorem coe_mul : ((f * g : E⸨X⸩) : (AdicSeries E)) = f * g :=
  HahnSeriesEmbadding.map_mul _ _

theorem coeff_coe (i : ℤ) :
    ((f : E⸨X⸩) : (AdicSeries E)).coeff i =f.coeff i := by
  exact rfl

theorem coe_C (r : E) : ((HahnSeries.C r : E⸨X⸩) : (AdicSeries E)) = single 0 r :=sorry

theorem coe_X : ((HahnSeries.single 1 1 : E⸨X⸩) : (AdicSeries E)) = single 1 1 :=by
  ext n
  sorry

@[simp, norm_cast]
theorem coe_smul {R : Type*} [CommRing R] [Algebra R E]
(x : E⸨X⸩) (r:R):
    ((r • x :E⸨X⸩): (AdicSeries E)) = r • ((x :E⸨X⸩): (AdicSeries E)) := by
  ext
  simp [coeff_coe, coeff_smul, smul_ite]

@[norm_cast]
theorem coe_pow (n : ℕ) : ((f ^ n : E⸨X⸩) : (AdicSeries E)) = ((f :E⸨X⸩): (AdicSeries E)) ^ n :=by
 exact RingHom.map_pow HahnSeriesEmbadding f n

 
end Residue

end AdicSeries
