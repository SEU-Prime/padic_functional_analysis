import PadicFunctionalAnalysis.AmiceTrans


open Finset Filter Polynomial ValuativeRel Valued.integer
open scoped PowerSeries LaurentSeries


variable (p : ℕ) [hp : Fact (Nat.Prime p)] {K : Type*} [NontriviallyNormedField K]
[Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
[IsDiscreteValuationRing 𝒪[K]]

noncomputable def LA_Ring (x : ℕ) : Subring (𝒪[K]⟦X⟧) where
  carrier := { f | ∀ n : ℕ , ‖f.coeff n‖  ≤ ‖(Nat.factorial (n / p ^ x) : 𝒪[K])‖}
  mul_mem' := sorry
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    intro x
    rcases (ne_or_eq x 0) with j1 | j2
    simp[j1]
    simp[j2]
  add_mem' := sorry
  zero_mem' := sorry
  neg_mem' := sorry

#check AnalyticOn
#check (PadicInt.PadicBasis p 1 1)

noncomputable def LA_Fun (x : ℕ) : Subalgebra 𝒪[K] C(ℤ_[p] , 𝒪[K]) where
  carrier := {f | ∀ (u : Fin (p ^ x)) , ∃ t : ℕ → 𝒪[K] , ∀ y ∈ (PadicInt.PadicBasis p x u) ,
    HasSum (fun i : ℕ =>  (y - (u : ℤ_[p])) ^ i • t i ) (f (y - (u : ℤ_[p])))}
  mul_mem' := sorry
  one_mem' := sorry
  add_mem' := sorry
  zero_mem' := sorry
  algebraMap_mem' := sorry


#check D(ℤ_[p] , ℤ_[p])
noncomputable def LA_emb (x : ℕ) : (LA_Fun p (K := K) x →L[𝒪[K]] 𝒪[K]) →ₗ[𝒪[K]]
 D(ℤ_[p] , 𝒪[K]) where
   toFun μ := {
     toFun f :=
      let I : Decidable (f ∈ LA_Fun p (K := K) x) := Classical.propDecidable (f ∈ LA_Fun p x)
      if h : f ∈ LA_Fun p (K := K) x  then μ ⟨f , h⟩ else 0
     map_add' := sorry
     map_smul' := sorry
     cont := sorry
   }
   map_add' := sorry
   map_smul' := sorry
