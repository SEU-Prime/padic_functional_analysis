import Mathlib

class NormEqField (L K : Type*) [NontriviallyNormedField L]
[NontriviallyNormedField K] [Algebra L K]  where
  Norm_equiv : ∀ x : L , ‖x‖ = ‖algebraMap L K x‖

namespace PadicField

open ValuativeRel Valued.integer

open scoped WithZero


variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*)
[NontriviallyNormedField K] [Algebra ℚ_[p] K] [NormEqField ℚ_[p] K]

lemma Nat_equiv (x : ℕ):  ‖(x : ℚ_[p])‖  =  ‖(x : K)‖ :=by
  rw[show (x : K) = algebraMap ℚ_[p] K x by exact Eq.symm (algebraMap.coe_natCast x)]
  exact NormEqField.Norm_equiv _

variable [IsUltrametricDist K]

instance IsUltrametricDist_val : ValuativeRel K where
  Rel a b := ‖a‖ ≤ ‖b‖
  rel_total _ _ := Std.IsLinearPreorder.le_total _ _
  rel_trans h1 h2:=  Std.IsPreorder.le_trans _ _ _ h1 h2
  rel_add {x y z} h1 h2 := Std.IsPreorder.le_trans _ _ _
    (IsUltrametricDist.norm_add_le_max x y) (max_le h1 h2)
  rel_mul_right {x y} z h1 := by
    simp only [norm_mul]
    refine mul_le_mul_of_nonneg h1 (Std.IsPreorder.le_refl ‖z‖) (norm_nonneg _) (norm_nonneg _)
  rel_mul_cancel {x y z} h1 h2 := by
    simp only [norm_zero, norm_le_zero_iff] at h1
    by_contra hs
    simp at hs
    have : ¬ ‖x * z‖ ≤ ‖y * z‖ :=by
      simp
      refine MulPosStrictMono.mul_lt_mul_of_pos_right (norm_pos_iff.mpr h1) hs
    exact this h2
  not_rel_one_zero := by simp

lemma val_int_le_one (x : 𝒪[K]) : ‖x‖ ≤ 1 := by
  simpa [ValuativeRel.Rel] using (Valuation.rel_one_iff (valuation K)).mpr ((Valuation.mem_integer_iff _ _).mp x.2)

instance : Algebra ℤ_[p] 𝒪[K] :=by
  refine RingHom.toAlgebra {
    toFun x:= {
      val := algebraMap ℚ_[p] K x.1
      property := by
        refine (Valuation.mem_integer_iff _ _).mpr ((Valuation.rel_one_iff (valuation K)).mp ?_)
        simp[ValuativeRel.Rel, ← NormEqField.Norm_equiv, PadicInt.norm_le_one x]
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


#check NormedCommRing
