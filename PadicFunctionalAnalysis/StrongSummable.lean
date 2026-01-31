import PadicFunctionalAnalysis.AdicSeries



open Finset Function Filter Metric AdicSeries Polynomial
open ValuativeRel Valued.integer
open Pointwise

noncomputable section

namespace AdicSeries

section
#check   Summable.hasSum
structure StrongSummableFamily (K) [NontriviallyNormedField K] [IsUltrametricDist K] where
  toFun : ℕ  → AdicSeries 𝒪[K]
  StrongSummable :  Tendsto (fun g  =>  ‖toFun g‖) (atTop) (nhds 0)
  Zero_AtBot' : Tendsto (fun g  =>  ∑' a , (toFun a).coeff g) (atBot) (nhds 0)

end

namespace SummableFamily



variable (K : Type*)[NontriviallyNormedField K] [IsUltrametricDist K]


variable (p : ℕ) [hp : Fact (Nat.Prime p)]
  [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K]

lemma AdicSeries_norm_le_one (s : AdicSeries 𝒪[K]) : ‖s‖ ≤ 1 := by
  have h :
      ‖norm_mk _ s‖ ≤ (1 : ℝ) := by
    refine
      (BoundedContinuousFunction.norm_le_of_nonempty
            (f := norm_mk _ s) (M := (1 : ℝ))).2 ?_
    intro n
    simpa [AdicSeries_norm_mk] using (PadicField.val_int_le_one K (s.coeff n))
  simpa [AdicSeries_norm_eq] using h

instance : FunLike (StrongSummableFamily K) ℕ (AdicSeries 𝒪[K]) where
  coe := StrongSummableFamily.toFun
  coe_injective'
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl


@[simp]
theorem coe_mk (toFun : ℕ → AdicSeries 𝒪[K]) (h1) (h2) :
    (⟨toFun, h1, h2⟩ : StrongSummableFamily K) = toFun :=
  rfl


@[simp]
theorem Summable {f : StrongSummableFamily K} (g) :
    Summable  (fun  a =>  (f.1 a).coeff g) :=
 sorry


theorem coe_injective : @Function.Injective (StrongSummableFamily K) (ℕ  → AdicSeries 𝒪[K]) (⇑) :=
  DFunLike.coe_injective

@[ext]
theorem ext {s t : StrongSummableFamily K} (h : ∀ a , s a = t a) : s = t :=
  DFunLike.ext s t h


instance : Add (StrongSummableFamily K) :=
  ⟨fun x y =>
     { toFun := x + y
       StrongSummable := sorry
       Zero_AtBot' := by
        have hsum {g}: (∑' a , ((x a).coeff g + (y a).coeff g)) = (∑' a, (x a).coeff g) + (∑' a, (y a).coeff g) := by
          simpa using (Summable.tsum_add (Summable _ g) (Summable _ g))
        simpa [Pi.add_apply, coeff_add ,hsum] using x.Zero_AtBot'.add y.Zero_AtBot'
          } ⟩


instance : Zero (StrongSummableFamily K) :=
  ⟨0,fun g => by sorry  , by simp⟩

instance : Inhabited (StrongSummableFamily K) :=
  ⟨0⟩

@[simp]
theorem coe_add (s t : StrongSummableFamily K) : ⇑(s + t) = s + t :=
  rfl

theorem add_apply {s t : StrongSummableFamily K} {a} : (s + t) a = s a + t a :=
  rfl

@[simp]
theorem coe_zero : ((0 : StrongSummableFamily K) : ℕ → AdicSeries 𝒪[K]) = 0 :=
  rfl

theorem zero_apply {a} : (0 : StrongSummableFamily K) a = 0 :=
  rfl



/-- The infinite sum of a `SummableFamily` of Hahn series. -/
def hsum (s : StrongSummableFamily K) : AdicSeries 𝒪[K] := AdicSeries.mk (fun g =>  ∑' i, (s i).coeff g) (s.3)


@[simp]
theorem coeff_hsum {s : StrongSummableFamily K} {g : ℤ} : (hsum K s).coeff g = ∑' i, (s i).coeff g := by
  simp[hsum]



@[simp]
theorem hsum_zero : hsum _ (0 : StrongSummableFamily K) = 0 := by
  ext
  simp[hsum]


@[simp]
theorem hsum_add {s t : StrongSummableFamily K} : hsum _ (s + t) = hsum _ s + hsum _ t := by
  refine Eq.symm (AdicSeries.ext ?_)
  refine _root_.funext fun x => ?_
  simp [hsum]
  sorry


instance : AddCommMonoid (StrongSummableFamily K) where
  add_assoc _ _ _ := by ext _ _ ; simp [add_assoc]
  zero_add _ := by ext _ _ ; simp
  add_zero _ := by ext _ _ ; simp
  nsmul n g:= {
    toFun i := n • (g i)
    StrongSummable := by
      sorry
    Zero_AtBot' := by
      sorry
  }
  nsmul_zero _ := by ext _ _ ; simp
  nsmul_succ _ _ := by ext _ _ ; simp[add_mul]
  add_comm _ _ := by ext _ _ ; simp[add_comm]

theorem hsum_sum {n : ℕ}{s : Fin n → StrongSummableFamily K} : hsum _ (∑ i : Fin n , s i) =
∑ i : Fin n , hsum _ (s i) := by
  classical
  refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?base ?step
  · simp [hsum_zero]
  · intro a t ha ht
    simp [ha, ht, hsum_add]


@[simp]
theorem hsum_equiv  {s j : StrongSummableFamily K} (e : s = j) : hsum _ s = hsum _ j := by
  rw[e]

@[simp]
theorem hsum_equiv_zero  {s : StrongSummableFamily K} (e : s = 0) : hsum _ s = 0 := by
  rw[e]
  simp

instance : Mul (StrongSummableFamily K) :=
  ⟨fun x y =>
     { toFun n := ∑ p ∈ antidiagonal n, x p.1 * y p.2
       StrongSummable := sorry
       Zero_AtBot' := by sorry
        } ⟩

lemma mul_tofun {s t : StrongSummableFamily K} {n}:  (s * t) n = ∑ p ∈ antidiagonal n, s p.1 * t p.2 := rfl

lemma hsum_mul {s t : StrongSummableFamily K} : hsum _ (s * t) =  hsum _ s * hsum _ t := by
  ext n
  refine Subtype.ext_iff.mp ?_
  simp only [coeff_hsum, mul_tofun, coeff_sum ,coeff_mul]
  have  :
 ∑' (i : ℕ), ∑ x ∈ antidiagonal i, ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)),
   (s x.1).coeff a.1.1 * (t x.2).coeff a.1.2 =  ∑' (a : (Set.addAntidiagonal ⊤ ⊤ n)) , (∑' (i : ℕ), ∑ x ∈ antidiagonal i,
   (s x.1).coeff a.1.1 * (t x.2).coeff a.1.2) := by
    sorry
  sorry
