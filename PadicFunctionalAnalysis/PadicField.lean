import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.Topology.Algebra.Valued.ValuedField

class NormEqRing (L K : Type*) [NormedCommRing L] [NormedCommRing K] [Algebra L K]  where
  Norm_equiv : ∀ x : L , ‖x‖ = ‖algebraMap L K x‖

lemma Nat_equiv (L K : Type*) (x : ℕ) [NormedCommRing L]
[NormedCommRing K] [Algebra L K] [NormEqRing L K]:  ‖(x : L)‖  =  ‖(x : K)‖ :=by
  rw[show (x : K) = algebraMap L K x by exact Eq.symm (algebraMap.coe_natCast x)]
  exact NormEqRing.Norm_equiv _

namespace PadicField

open ValuativeRel

open scoped WithZero


variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*)
variable [NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]

lemma norm_eq (x : ℚ_[p])(y : K) : ‖x • y‖ = ‖x‖ * ‖y‖ :=by
  simp[Algebra.smul_def]
  refine Or.symm (Or.inr (?_))
  exact Eq.symm (NormEqRing.Norm_equiv x)


variable [IsUltrametricDist K]

instance IsUltrametricDist_val : ValuativeRel K where
  vle a b := ‖a‖ ≤ ‖b‖
  vle_total _ _ := Std.IsLinearPreorder.le_total _ _
  vle_trans h1 h2:=  Std.IsPreorder.le_trans _ _ _ h1 h2
  vle_add {x y z} h1 h2 := Std.IsPreorder.le_trans _ _ _
    (IsUltrametricDist.norm_add_le_max x y) (max_le h1 h2)
  mul_vle_mul_left {x y} z h1 := by
    simp only [norm_mul]
    refine mul_le_mul_of_nonneg z (by simp) (norm_nonneg _) (norm_nonneg _)
  vle_mul_cancel {x y z} h1 h2 := by
    simp only [norm_zero, norm_le_zero_iff] at h1
    by_contra hs
    simp at hs
    have : ¬ ‖x * z‖ ≤ ‖y * z‖ :=by
      simp
      refine MulPosStrictMono.mul_lt_mul_of_pos_right (norm_pos_iff.mpr h1) hs
    exact this h2
  not_vle_one_zero := by simp
  vle_mul_comm := by simp [mul_comm]


lemma val_int_mk {k} (rk : k ∈ 𝒪[K]): k =(⟨k,rk⟩ : 𝒪[K]).1 :=by rfl

lemma val_int_le_one (x : 𝒪[K]) : ‖x‖ ≤ 1 := by
  simpa [ValuativeRel.vle] using (Valuation.vle_one_iff (ValuativeRel.valuation K)).mpr
    ((Valuation.mem_integer_iff _ _).mp x.2)

lemma le_one_val_int {x : K} (hx : ‖x‖ ≤ 1) : x ∈ 𝒪[K] :=by
  have : x ≤ᵥ 1 :=by simpa[ValuativeRel.vle] using hx
  exact (Valuation.mem_integer_iff _ _).mpr
    ((Valuation.vle_one_iff (ValuativeRel.valuation K)).mp this)

lemma Int_equiv_le_one_set : (𝒪[K] : Set K) = {x | ‖x‖ ≤ 1} := by
  refine Set.ext fun x => ⟨fun hx => Set.mem_setOf.mpr (by simpa [ValuativeRel.vle] using (Valuation.vle_one_iff (ValuativeRel.valuation K)).mpr ((Valuation.mem_integer_iff _ _).mp hx)
),fun sx => SetLike.mem_coe.mpr (le_one_val_int K (by simpa))⟩

@[simp]
theorem norm_def {z : 𝒪[K]} : ‖z‖ = ‖(z : K)‖ := rfl

instance : IsUltrametricDist 𝒪[K] := IsUltrametricDist.subtype _

instance : NormOneClass 𝒪[K] where
  norm_one := by
    simp[norm_def]

instance : NormMulClass 𝒪[K] := ⟨fun x y ↦ by exact NormedField.norm_mul _ _ ⟩

instance : IsDomain 𝒪[K] := NoZeroDivisors.to_isDomain _

noncomputable def invs : 𝒪[K] → 𝒪[K]
  | ⟨k, _⟩ => if h : ‖k‖ = 1 then ⟨k⁻¹, le_one_val_int K (by simp[h])⟩ else 0

instance [CharZero K]: CharZero 𝒪[K] where
  cast_injective m n h :=
    Nat.cast_injective (R := K) (by rw [Subtype.ext_iff] at h; norm_cast at h ; rw[h])

theorem mul_inv : ∀ {z : 𝒪[K]}, ‖z‖ = 1 → z * (invs K z) = 1
  | ⟨k, _⟩, h => by
    have hk : k ≠ 0 := fun h' => zero_ne_one' K (by simp [h'] at h)
    simp at h
    simp[PadicField.invs, h]
    apply Subtype.ext_iff.2
    simp [mul_inv_cancel₀ hk]

theorem inv_mul {z : 𝒪[K]} (hz : ‖z‖ = 1) : (invs K z) * z = 1 := by
  rw [mul_comm, mul_inv K hz]

theorem isUnit_iff {z : 𝒪[K]} : IsUnit z ↔ ‖z‖ = 1 := by
  refine ⟨fun x => ?_,fun t => ⟨⟨z, (invs K z), mul_inv _ t, inv_mul _ t⟩, rfl⟩⟩
  rcases isUnit_iff_dvd_one.1 x with ⟨w, eq⟩
  refine le_antisymm (val_int_le_one K _) ?_
  have := mul_le_mul_of_nonneg_left (val_int_le_one K w) (norm_nonneg z)
  rwa [mul_one, ← norm_mul, ← eq, norm_one] at this

theorem mem_nonunits {z : 𝒪[K]} : z ∈ nonunits 𝒪[K] ↔ ‖z‖ < 1 := by
  simp [nonunits, isUnit_iff]
  simpa using val_int_le_one K z

theorem not_isUnit_iff {z : 𝒪[K]} : ¬IsUnit z ↔ ‖z‖ < 1 := by
  rw [← mem_nonunits_iff]
  exact mem_nonunits K


noncomputable instance : Algebra ℤ_[p] 𝒪[K] :=by
  refine RingHom.toAlgebra {
    toFun x:= {
      val := algebraMap ℚ_[p] K x.1
      property := by
        refine (Valuation.mem_integer_iff _ _).mpr
          ((Valuation.vle_one_iff (ValuativeRel.valuation K)).mp ?_)
        simp[ValuativeRel.vle, ← NormEqRing.Norm_equiv, PadicInt.norm_le_one x]
    }
    map_one' := by
      refine Subtype.ext ?_
      simp
    map_mul' x y := by
      refine Subtype.ext ?_
      simp
    map_zero' := by
      refine Subtype.ext ?_
      simp
    map_add' x y := by
      refine Subtype.ext ?_
      simp
  }

theorem Algebra_map_def (x : ℤ_[p]) : (algebraMap ℤ_[p] 𝒪[K]) x = algebraMap ℚ_[p] K x.1 :=by
 rfl

instance : NormEqRing ℤ_[p] 𝒪[K] where
  Norm_equiv x := by
    simp
    simp only [PadicInt.norm_def, Algebra_map_def, ← NormEqRing.Norm_equiv]

lemma norm_eq_int  (x : ℤ_[p])(y : 𝒪[K]) : ‖x • y‖ = ‖x‖ * ‖y‖ :=by
  simp only [Algebra.smul_def, norm_mul, mul_eq_mul_right_iff,
    norm_eq_zero]
  refine Or.symm (Or.inr (?_))
  exact Eq.symm (NormEqRing.Norm_equiv _)

instance :  Module.IsTorsionFree ℤ_[p] 𝒪[K] := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r k hrk => ?_
  simpa[hrk] using (norm_eq_int _ _ r k)

set_option backward.isDefEq.respectTransparency false

instance : IsBoundedSMul ℤ_[p] 𝒪[K] where
  dist_smul_pair' l1 l2 l3 := by
    simp only [dist_eq_norm_sub, ← smul_sub]
    simp[norm_eq_int p K l1 (l2 - l3)]
  dist_pair_smul' l1 l2 l3 := by
    simp only [dist_eq_norm_sub, ← sub_smul, norm_eq_int]
    simp

theorem p_nonunit : (p : 𝒪[K]) ∈ nonunits 𝒪[K] := by
  have l1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ <| mod_cast hp.out.one_lt
  have l2 : ‖(p : 𝒪[K])‖  = (p : ℝ)⁻¹ :=by simp[← Nat_equiv ℤ_[p] 𝒪[K] _]
  rwa [← l2, ← mem_nonunits] at l1

instance : Nontrivial 𝒪[K] := Subring.instNontrivialSubtypeMem 𝒪[K]

variable [CompleteSpace K]

instance completeSpace : CompleteSpace 𝒪[K] :=
  have : IsClosed (𝒪[K] : Set K) :=by simpa[Int_equiv_le_one_set] using isClosed_le continuous_norm continuous_const
  this.completeSpace_coe
