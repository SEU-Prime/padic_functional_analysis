import PadicFunctionalAnalysis.AdicSeries


open Finset Function Filter Metric AdicSeries Polynomial
open ValuativeRel
open Pointwise

noncomputable section

set_option maxHeartbeats 100000000000
namespace AdicSeries

section
structure SummableFamily (K) [NormedCommRing K] (α : Type*) where
  toFun : α → AdicSeries K
  Summable : ∀ g : ℤ , Summable  (fun a  => (toFun a).coeff g)
  Zero_AtBot' : Tendsto (fun g  =>  ∑' a , (toFun a).coeff g) (atBot) (nhds 0)

end

namespace SummableFamily

section CommRing

variable (R : Type*)[NormedCommRing R] (α : Type*)

instance : FunLike (SummableFamily R α) α (AdicSeries R) where
  coe := toFun
  coe_injective
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl


@[simp]
theorem coe_mk (toFun : α → AdicSeries R) (h1) (h2) :
    (⟨toFun, h1, h2⟩ : SummableFamily R α) = toFun :=
  rfl

@[simp]
theorem toFun_apply (s : SummableFamily R α) (a : α) : s.toFun a = s a :=
  rfl


theorem coe_injective : @Function.Injective (SummableFamily R α) (α → AdicSeries R) (⇑) :=
  DFunLike.coe_injective

@[ext]
theorem ext {s t : SummableFamily R α} (h : ∀ a : α, s a = t a) : s = t :=
  DFunLike.ext s t h

instance : Add (SummableFamily R α) :=
  ⟨fun x y =>
     { toFun := fun a => x a + y a
       Summable := by
        intro g
        simpa using (x.Summable g).add (y.Summable g)
       Zero_AtBot' := by
        have hsum {g}: (∑' a , ((x a).coeff g + (y a).coeff g)) = (∑' a, (x a).coeff g) + (∑' a, (y a).coeff g) := by
          simpa using (Summable.tsum_add (x.Summable g) (y.Summable g))
        simpa [Pi.add_apply, coeff_add ,hsum] using x.Zero_AtBot'.add y.Zero_AtBot'
          } ⟩

instance : Zero (SummableFamily R α) :=
  ⟨fun _ => 0, fun g => by simpa using summable_zero, by simp⟩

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



/-- The infinite sum of a `SummableFamily` of Hahn series. -/
def hsum (s : SummableFamily R α) : AdicSeries R := AdicSeries.mk (fun g =>  ∑' i, (s i).coeff g) (s.3)


@[simp]
theorem coeff_hsum {s : SummableFamily R α} {g : ℤ} : s.hsum.coeff g = ∑' i, (s i).coeff g := by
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

instance : AddCommMonoid (SummableFamily R α) where
  add_assoc _ _ _ := by ext _ _ ; simp [add_assoc]
  zero_add _ := by ext _ _ ; simp
  add_zero _ := by ext _ _ ; simp
  nsmul n g := {
    toFun := fun i => n • g i
    Summable := by
      intro z
      simpa [coeff_nsmul] using (Summable.const_smul n (g.Summable z))
    Zero_AtBot' := by
      have hg := g.Zero_AtBot'
      have hsum {z}: ∑' i, (n • g i).coeff z = n • ∑' i, (g i).coeff z := by
        simpa [coeff_nsmul] using (Summable.tsum_const_smul (b := n) (g.Summable z))
      simpa only [toFun_apply, hsum, nsmul_zero] using hg.const_smul n
  }
  nsmul_zero _ := by ext _ _; rfl
  nsmul_succ _ _ := by ext _ _; rfl
  add_comm _ _ := by ext _ _ ; simp[add_comm]

theorem hsum_sum {n : ℕ}{s : Fin n → SummableFamily R α} : (∑ i : Fin n , s i).hsum = ∑ i : Fin n , (s i).hsum := by
  classical
  refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?base ?step
  · simp [hsum_zero]
  · intro a t ha ht
    simp [ha, ht, hsum_add]

theorem coeff_hsum_eq_sum_of_subset {s : SummableFamily R α} {g : ℕ}
 : s.hsum.coeff g = ∑' i, (s i).coeff g := by
  simp

@[simp]
theorem hsum_equiv  {s j : SummableFamily R α} (e : s = j) : s.hsum = j.hsum := by
  rw[e]

@[simp]
theorem hsum_equiv_zero  {s : SummableFamily R α} (e : s = 0) : s.hsum = 0 := by
  rw[e]
  simp

section SMul


variable (p : ℕ) [hp : Fact (Nat.Prime p)] (K : Type*) [NontriviallyNormedField K]
 [Algebra ℚ_[p] K] [NormEqRing ℚ_[p] K] [IsUltrametricDist K] (β)

instance : SMul ℤ_[p] (SummableFamily 𝒪[K] β) :=
  ⟨fun r t =>
    { toFun := fun i => r • t i
      Summable := by
        intro g
        simpa [coeff_smul'] using (Summable.const_smul r (t.Summable g))
      Zero_AtBot' := by
        have hg := t.Zero_AtBot'
        have hsum {z}: ∑' i, r • (t i).coeff z = r • ∑' i, (t i).coeff z := by
          simpa [coeff_nsmul] using (Summable.tsum_const_smul (b := r) (t.Summable z))
        simpa only [toFun_apply, Pi.smul_apply, coeff_smul', hsum, smul_zero] using
          hg.const_smul r } ⟩


variable [CompleteSpace K]


lemma coeff_smul_poly (r : 𝒪[K][X]) (x : AdicSeries 𝒪[K]) (g : ℤ) :
    (r • x).coeff g =
      ∑ i ∈ Polynomial.support r, ((PowerSeriesEmbadding K) r).coeff i * x.coeff (g - i) := by
  classical
  have hx : r • x = (r : AdicSeries 𝒪[K]) * x := by rfl
  let mkPair : ℕ → Set.antidiagonal ⊤ ⊤ g := fun i =>
    ⟨⟨(i : ℤ), g - i⟩, by simp⟩
  let f : (Set.antidiagonal ⊤ ⊤ g) → 𝒪[K] :=
    fun a_1 => ((PowerSeriesEmbadding K) r).coeff a_1.1.1 * x.coeff a_1.1.2
  have hsupp : Function.support f ⊆ (Polynomial.support r).image mkPair := by
    intro a_1 ha
    have hcoeff : ((PowerSeriesEmbadding K) r).coeff a_1.1.1 ≠ 0 := by
      by_contra hzero
      exact ha (by simp [f, hzero])
    have hnonneg : 0 ≤ a_1.1.1 := by
      by_contra hneg
      have hlt : a_1.1.1 < 0 := lt_of_not_ge hneg
      have : ((PowerSeriesEmbadding K) r).coeff a_1.1.1 = 0 := by
        simp [PowerSeriesEmbadding, hlt]
      exact hcoeff this
    have hmem : (Int.toNat a_1.1.1) ∈ Polynomial.support r := by
      refine Polynomial.mem_support_iff.mpr ?_
      simp[f] at ha
      have hnat : (a_1.1.1).natAbs = Int.toNat a_1.1.1 := by
        apply Int.ofNat.inj
        calc
          ((a_1.1.1).natAbs : ℤ) = a_1.1.1 := Int.natAbs_of_nonneg hnonneg
          _ = (Int.toNat a_1.1.1 : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
      have : ((PowerSeriesEmbadding K) (↑r)).coeff a_1.1.1 = r.coeff (Int.toNat a_1.1.1) := by
        have : ((PowerSeriesEmbadding K) (↑r)).coeff a_1.1.1 = r.coeff (a_1.1.1).natAbs := by
          simp [PowerSeriesEmbadding, hnonneg, Polynomial.coeff_coe]
        simpa [hnat] using this
      simpa [this] using ha.1
    refine Finset.mem_image.mpr ?_
    refine ⟨Int.toNat a_1.1.1, hmem, ?_⟩
    apply Set.AddAntidiagonal.eq_of_fst_eq_fst
    simp [mkPair, Int.toNat_of_nonneg hnonneg]
  have hsum' :
      ∑' a_1, f a_1 = ∑ a_1 ∈ (Polynomial.support r).image mkPair, f a_1 := by
    simp only [f]
    exact tsum_eq_sum' hsupp
  have hsum'' :
      ∑ a_1  ∈ (Polynomial.support r).image mkPair, f a_1 =
        ∑ i ∈ Polynomial.support r, f (mkPair i) := by
    refine sum_image (Injective.injOn fun s t ts => by simpa[mkPair] using ts)
  calc
    (r • x).coeff g = ∑' a_1, f a_1 := by
      simp [hx, coeff_mul, f]
    _ = ∑ i ∈ Polynomial.support r, ((PowerSeriesEmbadding K) r).coeff i * x.coeff (g - i) := by
      simpa [f, mkPair] using hsum'.trans hsum''

instance : SMul 𝒪[K][X] (SummableFamily 𝒪[K] β) :=
  ⟨fun r t =>
    { toFun := fun i => r • t i
      Summable g := by
        simp only [Pi.smul_apply, coeff_smul_poly]
        refine summable_sum fun i hi => ((t.2 (g - i)).mul_left _)
      Zero_AtBot' := by
        have hcoeff : (fun g => ∑' a, (r • t a).coeff g) =
            fun g => ∑ i ∈ Polynomial.support r,
              ((PowerSeriesEmbadding K) r).coeff i * ∑' a, (t a).coeff (g - i) := by
          funext g
          have hcoeff' : ∀ a, (r • t a).coeff g =
              ∑ i ∈ Polynomial.support r, ((PowerSeriesEmbadding K) r).coeff i * (t a).coeff (g - i) := by
            intro a
            simpa using coeff_smul_poly (K := K) r (t a) g
          calc
            ∑' a, (r • t a).coeff g
                = ∑' a, ∑ i ∈ Polynomial.support r,
                    ((PowerSeriesEmbadding K) r).coeff i * (t a).coeff (g - i) := by
                  simp [hcoeff']
            _ = ∑ i ∈ Polynomial.support r, ∑' a,
                    ((PowerSeriesEmbadding K) r).coeff i * (t a).coeff (g - i) := by
                  refine Summable.tsum_finsetSum fun i hi => (((t.2 (g - i)).mul_left _))
            _ = ∑ i ∈ Polynomial.support r,
                    ((PowerSeriesEmbadding K) r).coeff i * ∑' a, (t a).coeff (g - i) := by
                  refine Eq.symm (sum_congr rfl fun i hi => (Eq.symm (Summable.tsum_mul_left _ (t.2 (g - i)))))
        have hsum :
            Tendsto
              (fun g => ∑ i ∈ Polynomial.support r,
                ((PowerSeriesEmbadding K) r).coeff i * ∑' a, (t a).coeff (g - i))
              atBot (nhds (∑ i ∈ Polynomial.support r, (0 : 𝒪[K]))) := by
          refine tendsto_finset_sum (s := Polynomial.support r) ?_
          intro i hi
          have hshift :
              Tendsto (fun g => ∑' a, (t a).coeff (g - i)) atBot (nhds 0) := by
            have := t.Zero_AtBot'
            exact this.comp (by
              simpa [sub_eq_add_neg] using
                (tendsto_atBot_add_const_right (l := atBot) (-i : ℤ) tendsto_id))
          simpa [smul_eq_mul] using hshift.const_smul (((PowerSeriesEmbadding K) r).coeff i)
        simpa [hcoeff] using hsum } ⟩

lemma smul_to_hi (f : 𝒪[K][X]) (h : (SummableFamily 𝒪[K] β)) {i} : (f • h) i =f • h i := by rfl

lemma smul_to_hsum (f : 𝒪[K][X]) (h : (SummableFamily 𝒪[K] β)) : f • h.hsum = (f • h).hsum := by
  ext g
  rw [coeff_smul_poly (K := K) f h.hsum g]
  refine Subtype.ext_iff.mp ?_
  simp only [hsum, smul_to_hi ,coeff_smul_poly]
  rw[Summable.tsum_finsetSum]
  refine Eq.symm (sum_congr rfl fun x ix => (Summable.tsum_mul_left _ (h.2 _)))
  refine fun i hi => ((h.2 _)).mul_left _

end SMul
