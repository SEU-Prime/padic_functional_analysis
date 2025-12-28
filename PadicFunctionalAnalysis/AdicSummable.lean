import PadicFunctionalAnalysis.AdicSeries


open Finset Function Filter Metric AdicSeries
open ValuativeRel Valued.integer
open Pointwise

noncomputable section


namespace AdicSeries

section
#check   Summable.hasSum
structure SummableFamily (K) [NormedCommRing K] (α : Type*) where
  toFun : α → AdicSeries K
  Summable : ∀ g : ℤ , Summable  (fun a  => (toFun a).coeff g)
  Zero_AtBot' := Tendsto (fun g  =>  ∑' a , (toFun a).coeff g) (atBot) (nhds 0)

end

namespace SummableFamily

section CommRing

variable (R : Type*)[NormedCommRing R] (α : Type*)

instance : FunLike (SummableFamily R α) α (AdicSeries R) where
  coe := toFun
  coe_injective':= sorry

@[simp]
theorem coe_mk (toFun : α → AdicSeries R) (h1) (h2) :
    (⟨toFun, h1, h2⟩ : SummableFamily R α) = toFun :=
  rfl


theorem coe_injective : @Function.Injective (SummableFamily R α) (α → AdicSeries R) (⇑) :=
  DFunLike.coe_injective

@[ext]
theorem ext {s t : SummableFamily R α} (h : ∀ a : α, s a = t a) : s = t :=
  DFunLike.ext s t h

instance : Add (SummableFamily R α) :=
  ⟨fun x y =>
     { toFun := x + y
       Summable := sorry
       Zero_AtBot' := sorry } ⟩

instance : Zero (SummableFamily R α) :=
  ⟨⟨0,by sorry , by sorry⟩⟩

instance : Inhabited (SummableFamily R α) :=
  ⟨0⟩

@[simp]
theorem coe_add (s t : SummableFamily R α) : ⇑(s + t) = s + t :=
  rfl

theorem add_apply {s t : SummableFamily R α} {a : α} : (s + t) a = s a + t a :=
  rfl

@[simp]
theorem coe_zero : ((0 : SummableFamily R α) : α → AdicSeries R) = 0 :=
  rfl

theorem zero_apply {a : α} : (0 : SummableFamily R α) a = 0 :=
  rfl

section SMul


variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
  [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] (β)

instance : SMul ℤ_[p] (SummableFamily 𝒪[K] β) :=
  ⟨fun r t =>
    { toFun := r • t
      Summable := sorry
      Zero_AtBot' := sorry } ⟩

end SMul



/-- The infinite sum of a `SummableFamily` of Hahn series. -/
def hsum (s : SummableFamily R α) : AdicSeries R := AdicSeries.mk (fun g =>  ∑' i, (s i).coeff g) (sorry)


@[simp]
theorem coeff_hsum {s : SummableFamily R α} {g : ℕ} : s.hsum.coeff g = ∑' i, (s i).coeff g := by
  simp[hsum]

@[simp]
theorem hsum_zero : (0 : SummableFamily R α).hsum = 0 := by
  ext
  simp[hsum]


@[simp]
theorem hsum_add {s t : SummableFamily R α} : (s + t).hsum = s.hsum + t.hsum := by
  ext g
  simp [hsum]
  refine Summable.tsum_add ?_ ?_
  exact s.Summable g
  exact t.Summable g

theorem coeff_hsum_eq_sum_of_subset {s : SummableFamily R α} {g : ℕ}
 : s.hsum.coeff g = ∑' i, (s i).coeff g := by
  simp

@[simp]
theorem hsum_equiv  {s j : SummableFamily R α} (e : s = j) : s.hsum = j.hsum := by
  rw[e]
