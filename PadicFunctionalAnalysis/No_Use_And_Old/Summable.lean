
import Mathlib



open Finset Function

open Pointwise

noncomputable section

variable {R V α β : Type*}

namespace PowerSeries

section

structure SummableFamily (R) [CommRing R] (α : Type*) where
  toFun : α → PowerSeries R
  finite_co_support' : ∀ g : ℕ , { a | (toFun a).coeff g ≠ 0 }.Finite

end

namespace SummableFamily

section CommRing

variable [CommRing R]

instance : FunLike (SummableFamily R α) α (PowerSeries R) where
  coe := toFun
  coe_injective' | ⟨_,  _⟩, ⟨_, _⟩, rfl => rfl

@[simp]
theorem coe_mk (toFun : α → PowerSeries R) (h2) :
    (⟨toFun, h2⟩ : SummableFamily R α) = toFun :=
  rfl

theorem finite_co_support (s : SummableFamily R α) (g : ℕ) :
    (Function.support fun a => (s a).coeff g).Finite :=
  s.finite_co_support' g

theorem coe_injective : @Function.Injective (SummableFamily R α) (α → PowerSeries R) (⇑) :=
  DFunLike.coe_injective

@[ext]
theorem ext {s t : SummableFamily R α} (h : ∀ a : α, s a = t a) : s = t :=
  DFunLike.ext s t h

instance : Add (SummableFamily R α) :=
  ⟨fun x y =>
    { toFun := x + y
      finite_co_support' := fun g =>
        ((x.finite_co_support g).union (y.finite_co_support g)).subset
          (by
            intro a ha
            change (x a).coeff g + (y a).coeff g ≠ 0 at ha
            rw [Set.mem_union, Function.mem_support, Function.mem_support]
            contrapose! ha
            rw [ha.1, ha.2, add_zero]) }⟩

instance : Zero (SummableFamily R α) :=
  ⟨⟨0, by simp⟩⟩

instance : Inhabited (SummableFamily R α) :=
  ⟨0⟩

@[simp]
theorem coe_add (s t : SummableFamily R α) : ⇑(s + t) = s + t :=
  rfl

theorem add_apply {s t : SummableFamily R α} {a : α} : (s + t) a = s a + t a :=
  rfl

@[simp]
theorem coe_zero : ((0 : SummableFamily R α) : α → PowerSeries R) = 0 :=
  rfl

theorem zero_apply {a : α} : (0 : SummableFamily R α) a = 0 :=
  rfl

section SMul

variable {M R : Type*} [CommSemiring M] [CommRing R] [Algebra M R]

instance : SMul M R⟦X⟧ :=PowerSeries.instAlgebra.toSMul

lemma PS_Smul (a : M) (m : R⟦X⟧) : a • m = C (a • 1) * m := sorry

instance :  SMul M (β →  R⟦X⟧) :=  hasSMul

instance : SMul M (SummableFamily R β) :=
  ⟨fun r t =>
    { toFun := r • t.1
      finite_co_support' := by
        intro g
        refine (t.finite_co_support g).subset ?_
        intro i hi
        simp only [Pi.smul_apply, coeff_smul, ne_eq, Set.mem_setOf_eq] at hi
        simp only [Function.mem_support, ne_eq]
        sorry } ⟩

end SMul

instance : CommRing (SummableFamily R α) := sorry

/-- The coefficient function of a summable family, as a finsupp on the parameter type. -/
@[simps]
def coeff (s : SummableFamily R α) (g : ℕ) : α →₀ R where
  support := (s.finite_co_support g).toFinset
  toFun a := (s a).coeff g
  mem_support_toFun a := by simp

@[simp]
theorem coeff_def (s : SummableFamily R α) (a : α) (g : ℕ) : s.coeff g a = (s a).coeff g :=
  rfl

/-- The infinite sum of a `SummableFamily` of Hahn series. -/
def hsum (s : SummableFamily R α) : PowerSeries R :=PowerSeries.mk
  fun g =>  ∑ᶠ i, (s i).coeff g

@[simp]
theorem coeff_hsum {s : SummableFamily R α} {g : ℕ} : s.hsum.coeff g = ∑ᶠ i, (s i).coeff g := by
  simp[hsum]

@[simp]
theorem hsum_zero : (0 : SummableFamily R α).hsum = 0 := by
  ext
  simp

theorem support_hsum_subset {s : SummableFamily R α} : s.hsum.support ⊆ ⋃ a : α, (s a).support :=
  fun g hg => by sorry


@[simp]
theorem hsum_add {s t : SummableFamily R α} : (s + t).hsum = s.hsum + t.hsum := by
  ext g
  simp [coeff_hsum]
  exact finsum_add_distrib (s.finite_co_support _) (t.finite_co_support _)

theorem coeff_hsum_eq_sum_of_subset {s : SummableFamily R α} {g : ℕ} {t : Finset α}
    (h : { a | (s a).coeff g ≠ 0 } ⊆ t) : s.hsum.coeff g = ∑ i ∈ t, (s i).coeff g := by
  simp only [coeff_hsum, finsum_eq_sum _ (s.finite_co_support _)]
  exact sum_subset (Set.Finite.toFinset_subset.mpr h) (by simp)

theorem coeff_hsum_eq_sum {s : SummableFamily R α} {g : ℕ} :
    s.hsum.coeff g = ∑ i ∈ (s.coeff g).support, (s i).coeff g := by
  simp only [coeff_hsum, finsum_eq_sum _ (s.finite_co_support _), coeff_support]

/-- The summable family made of a single Hahn series. -/
@[simps]
def single {ι} [DecidableEq ι] (i : ι) (x : PowerSeries R) : SummableFamily R ι where
  toFun := Pi.single i x
  finite_co_support' g := (Set.finite_singleton i).subset fun j => by
    obtain rfl | ha := eq_or_ne j i <;> simp [*]

@[simp]
theorem hsum_single {ι} [DecidableEq ι] (i : ι) (x : PowerSeries R) : (single i x).hsum = x := by
  ext g
  rw [coeff_hsum, finsum_eq_single _ i, single_toFun, Pi.single_eq_same]
  simp +contextual

/-- The summable family made of a constant Hahn series. -/
@[simps]
def const (ι) [Finite ι] (x : PowerSeries R) : SummableFamily R ι where
  toFun _ := x
  finite_co_support' g := Set.toFinite {a | ((fun _ ↦ x) a).coeff g ≠ 0}

@[simp]
theorem hsum_unique {ι} [Unique ι] (x : SummableFamily R ι) : x.hsum = x default := by
  ext g
  simp only [coeff_hsum, finsum_unique]

@[simp]
theorem hsum_equiv  (s j : SummableFamily R α) (e : s = j) : s.hsum = j.hsum := by
  rw[e]



/- The summable family given by multiplying every series in a summable family by a scalar.
@[simps]
def smulFamily [CommRing V] [SMulWithZero R V] (f : α → R) (s : SummableFamily  V α) :
    SummableFamily V α where
  toFun a := (f a) • s a
  finite_co_support' g := by
    refine Set.Finite.subset (s.finite_co_support g) fun i hi => ?_
    simp_all only [coeff_smul, ne_eq, Set.mem_setOf_eq, Function.mem_support]
    sorry

theorem hsum_smulFamily [CommRing V] [SMulWithZero R V] (f : α → R)
    (s : SummableFamily V α) (g : ℕ) :
    (smulFamily f s).hsum.coeff g = ∑ᶠ i, (f i) • ((s i).coeff g) :=
  sorry

end CommRing

section AddCommGroup

variable [CommRing R] {s t : SummableFamily R α} {a : α}

instance : Neg (SummableFamily R α) where
  neg s :=
    { toFun := fun a => -s a
      finite_co_support' := fun g => by
        sorry}

@[simp]
theorem coe_neg (s : SummableFamily R α) : ⇑(-s) = -s :=
  rfl

theorem neg_apply : (-s) a = -s a :=
  rfl

instance : Sub (SummableFamily R α) where
  sub s s' :=
    { toFun := s - s'
      finite_co_support' g := by
        simp_rw [sub_eq_add_neg]
        exact (s + -s').finite_co_support' _ }

@[simp]
theorem coe_sub (s t : SummableFamily R α) : ⇑(s - t) = s - t :=
  rfl

theorem sub_apply : (s - t) a = s a - t a :=
  rfl


instance : AddCommGroup (SummableFamily R α) := sorry

end AddCommGroup

section SMul

variable [CommRing V]

variable [CommRing R] [SMulWithZero R V]

theorem smul_support_subset_prod (s : SummableFamily R α)
    (t : SummableFamily V β) (gh : ℕ × ℕ) :
    (Function.support fun (i : α × β) ↦ (s i.1).coeff gh.1 • (t i.2).coeff gh.2) ⊆
    ((s.finite_co_support' gh.1).prod (t.finite_co_support' gh.2)).toFinset := by
  intro _ hab
  simp_all only [Function.mem_support, ne_eq, Set.Finite.coe_toFinset, Set.mem_prod,
    Set.mem_setOf_eq]
  exact ⟨left_ne_zero_of_smul hab, right_ne_zero_of_smul hab⟩

theorem smul_support_finite (s : SummableFamily R α)
    (t : SummableFamily V β) (gh : ℕ × ℕ) :
    (Function.support fun (i : α × β) ↦ (s i.1).coeff gh.1 • (t i.2).coeff gh.2).Finite :=
  Set.Finite.subset (Set.toFinite ((s.finite_co_support' gh.1).prod
    (t.finite_co_support' gh.2)).toFinset) (smul_support_subset_prod s t gh)



open HahnModule


theorem finite_co_support_prod_smul (s : SummableFamily R α)
    (t : SummableFamily V β) (g : ℕ') :
    Finite {(ab : α × β) |
      ((fun (ab : α × β) ↦ (of R).symm (s ab.1 • (of R) (t ab.2))) ab).coeff g ≠ 0} := by
  apply ((VAddAntidiagonal s.isPWO_iUnion_support t.isPWO_iUnion_support g).finite_toSet.biUnion'
    (fun gh _ => smul_support_finite s t gh)).subset _
  exact fun ab hab => by
    simp only [ne_eq, Set.mem_setOf_eq] at hab
    obtain ⟨ij, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    simp only [mem_coe, mem_vaddAntidiagonal, Set.mem_iUnion, mem_support, ne_eq,
      Function.mem_support, exists_prop, Prod.exists]
    exact ⟨ij.1, ij.2, ⟨⟨ab.1, left_ne_zero_of_smul hij.2⟩, ⟨ab.2, right_ne_zero_of_smul hij.2⟩,
      ((mem_vaddAntidiagonal _ _ _).mp hij.1).2.2⟩, hij.2⟩

/-- An elementwise scalar multiplication of one summable family on another. -/
@[simps]
def smul (s : SummableFamily R α) (t : SummableFamily ℕ' V β) : SummableFamily ℕ' V (α × β) where
  toFun ab := (of R).symm (s (ab.1) • ((of R) (t (ab.2))))
  isPWO_iUnion_support' :=
    isPWO_iUnion_support_prod_smul s.isPWO_iUnion_support t.isPWO_iUnion_support
  finite_co_support' g := finite_co_support_prod_smul s t g

theorem sum_vAddAntidiagonal_eq (s : SummableFamily R α) (t : SummableFamily ℕ' V β) (g : ℕ')
    (a : α × β) :
    ∑ x ∈ VAddAntidiagonal (s a.1).isPWO_support' (t a.2).isPWO_support' g, (s a.1).coeff x.1 •
      (t a.2).coeff x.2 = ∑ x ∈ VAddAntidiagonal s.isPWO_iUnion_support' t.isPWO_iUnion_support' g,
      (s a.1).coeff x.1 • (t a.2).coeff x.2 := by
  refine sum_subset (fun gh hgh => ?_) fun gh hgh h => ?_
  · simp_all only [mem_vaddAntidiagonal, Function.mem_support, Set.mem_iUnion, mem_support]
    exact ⟨Exists.intro a.1 hgh.1, Exists.intro a.2 hgh.2.1, trivial⟩
  · by_cases hs : (s a.1).coeff gh.1 = 0
    · exact smul_eq_zero_of_left hs ((t a.2).coeff gh.2)
    · simp_all

theorem coeff_smul {R} {V} [Semiring R] [CommRing V] [Module R V]
    (s : SummableFamily R α) (t : SummableFamily ℕ' V β) (g : ℕ') :
    (smul s t).hsum.coeff g = ∑ gh ∈ VAddAntidiagonal s.isPWO_iUnion_support
      t.isPWO_iUnion_support g, (s.hsum.coeff gh.1) • (t.hsum.coeff gh.2) := by
  rw [coeff_hsum]
  simp only [coeff_hsum_eq_sum, smul_toFun, HahnModule.coeff_smul, Equiv.symm_apply_apply]
  simp_rw [sum_vAddAntidiagonal_eq, Finset.smul_sum, Finset.sum_smul]
  rw [← sum_finsum_comm _ _ <| fun gh _ => smul_support_finite s t gh]
  refine sum_congr rfl fun gh _ => ?_
  rw [finsum_eq_sum _ (smul_support_finite s t gh), ← sum_product_right']
  refine sum_subset (fun ab hab => ?_) (fun ab _ hab => by simp_all)
  have hsupp := smul_support_subset_prod s t gh
  simp_all only [mem_vaddAntidiagonal, Set.mem_iUnion, mem_support, ne_eq, Set.Finite.mem_toFinset,
    Function.mem_support, Set.Finite.coe_toFinset, support_subset_iff, Set.mem_prod,
    Set.mem_setOf_eq, Prod.forall, coeff_support, mem_product]
  exact hsupp ab.1 ab.2 hab

theorem smul_hsum {R} {V} [Semiring R] [CommRing V] [Module R V]
    (s : SummableFamily R α) (t : SummableFamily ℕ' V β) :
    (smul s t).hsum = (of R).symm (s.hsum • (of R) (t.hsum)) := by
  ext g
  rw [coeff_smul s t g, HahnModule.coeff_smul, Equiv.symm_apply_apply]
  refine Eq.symm (sum_of_injOn (fun a ↦ a) (fun _ _ _ _ h ↦ h) (fun _ hgh => ?_)
    (fun gh _ hgh => ?_) fun _ _ => by simp)
  · simp_all only [mem_coe, mem_vaddAntidiagonal, mem_support, ne_eq, Set.mem_iUnion, and_true]
    constructor
    · rw [coeff_hsum_eq_sum] at hgh
      have h' := Finset.exists_ne_zero_of_sum_ne_zero hgh.1
      simpa using h'
    · by_contra hi
      simp_all
  · simp only [Set.image_id', mem_coe, mem_vaddAntidiagonal, mem_support, ne_eq, not_and] at hgh
    by_cases h : s.hsum.coeff gh.1 = 0
    · exact smul_eq_zero_of_left h (t.hsum.coeff gh.2)
    · simp_all

instance [CommRing R] [SMulWithZero R V] : SMul (PowerSeries R) (SummableFamily ℕ' V β) where
  smul x t := Equiv (Equiv.punitProd β) <| smul (const Unit x) t

theorem smul_eq {x : PowerSeries R} {t : SummableFamily ℕ' V β} :
    x • t = Equiv (Equiv.punitProd β) (smul (const Unit x) t) :=
  rfl

@[simp]
theorem smul_apply {x : PowerSeries R} {s : SummableFamily ℕ' V α} {a : α} :
    (x • s) a = (of R).symm (x • of R (s a)) :=
  rfl

@[simp]
theorem hsum_smul_module {R} {V} [Semiring R] [CommRing V] [Module R V] {x : PowerSeries R}
    {s : SummableFamily ℕ' V α} :
    (x • s).hsum = (of R).symm (x • of R s.hsum) := by
  rw [smul_eq, hsum_equiv, smul_hsum, hsum_unique, const_toFun]

end SMul

section Semiring

variable [CommRing ℕ] [PartialOrder ℕ] [IsOrderedCancelAddMonoid ℕ]
  [PartialOrder ℕ'] [AddAction ℕ ℕ'] [IsOrderedCancelVAdd ℕ ℕ'] [Semiring R]

instance [CommRing V] [Module R V] : Module (PowerSeries R) (SummableFamily ℕ' V α) where
  smul_zero _ := ext fun _ => by simp
  zero_smul _ := ext fun _ => by simp
  one_smul _ := ext fun _ => by rw [smul_apply, HahnModule.one_smul', Equiv.symm_apply_apply]
  add_smul _ _ _  := ext fun _ => by simp [add_smul]
  smul_add _ _ _ := ext fun _ => by simp
  mul_smul _ _ _ := ext fun _ => by simp [HahnModule.instModule.mul_smul]

theorem hsum_smul {x : PowerSeries R} {s : SummableFamily R α} :
    (x • s).hsum = x * s.hsum := by
  rw [hsum_smul_module, of_symm_smul_of_eq_mul]

/-- The summation of a `summable_family` as a `LinearMap`. -/
@[simps]
def lsum : SummableFamily R α →ₗ[PowerSeries R] PowerSeries R where
  toFun := hsum
  map_add' _ _ := hsum_add
  map_smul' _ _ := hsum_smul

@[simp]
theorem hsum_sub {R : Type*} [Ring R] {s t : SummableFamily R α} :
    (s - t).hsum = s.hsum - t.hsum := by
  rw [← lsum_apply, LinearMap.map_sub, lsum_apply, lsum_apply]

theorem isPWO_iUnion_support_prod_mul {s : α → PowerSeries R} {t : β → PowerSeries R}
    (hs : (⋃ a, (s a).support).IsPWO) (ht : (⋃ b, (t b).support).IsPWO) :
    (⋃ (a : α × β), ((fun a ↦ ((s a.1) * (t a.2))) a).support).IsPWO :=
  isPWO_iUnion_support_prod_smul hs ht

theorem finite_co_support_prod_mul (s : SummableFamily R α)
    (t : SummableFamily ℕ R β) (g : ℕ) :
    Finite {(a : α × β) | ((fun (a : α × β) ↦ (s a.1 * t a.2)) a).coeff g ≠ 0} :=
  finite_co_support_prod_smul s t g

/-- A summable family given by pointwise multiplication of a pair of summable families. -/
@[simps]
def mul (s : SummableFamily R α) (t : SummableFamily ℕ R β) :
    (SummableFamily ℕ R (α × β)) where
  toFun a := s (a.1) * t (a.2)
  isPWO_iUnion_support' :=
    isPWO_iUnion_support_prod_mul s.isPWO_iUnion_support t.isPWO_iUnion_support
  finite_co_support' g := finite_co_support_prod_mul s t g

theorem mul_eq_smul (s : SummableFamily R α) (t : SummableFamily ℕ R β) :
    mul s t = smul s t :=
  rfl

theorem coeff_hsum_mul (s : SummableFamily R α) (t : SummableFamily ℕ R β) (g : ℕ) :
    (mul s t).hsum.coeff g = ∑ gh ∈ addAntidiagonal s.isPWO_iUnion_support
      t.isPWO_iUnion_support g, (s.hsum.coeff gh.1) * (t.hsum.coeff gh.2) := by
  simp_rw [← smul_eq_mul, mul_eq_smul]
  exact coeff_smul s t g

theorem hsum_mul (s : SummableFamily R α) (t : SummableFamily ℕ R β) :
    (mul s t).hsum = s.hsum * t.hsum := by
  rw [← smul_eq_mul, mul_eq_smul]
  exact smul_hsum s t

end Semiring

section OfFinsupp

variable [PartialOrder ℕ] [CommRing R]

/-- A family with only finitely many nonzero elements is summable. -/
def ofFinsupp (f : α →₀ PowerSeries R) : SummableFamily R α where
  toFun := f
  isPWO_iUnion_support' := by
    apply (f.support.isPWO_bUnion.2 fun a _ => (f a).isPWO_support).mono
    refine Set.iUnion_subset_iff.2 fun a g hg => ?_
    have haf : a ∈ f.support := by
      rw [Finsupp.mem_support_iff, ← support_nonempty_iff]
      exact ⟨g, hg⟩
    exact Set.mem_biUnion haf hg
  finite_co_support' g := by
    refine f.support.finite_toSet.subset fun a ha => ?_
    simp only [mem_coe, Finsupp.mem_support_iff, Ne]
    contrapose! ha
    simp [ha]

@[simp]
theorem coe_ofFinsupp {f : α →₀ PowerSeries R} : ⇑(SummableFamily.ofFinsupp f) = f :=
  rfl

@[simp]
theorem hsum_ofFinsupp {f : α →₀ PowerSeries R} : (ofFinsupp f).hsum = f.sum fun _ => id := by
  ext g
  simp only [coeff_hsum, coe_ofFinsupp, Finsupp.sum]
  simp_rw [← coeff.addMonoidHom_apply, id]
  rw [map_sum, finsum_eq_sum_of_support_subset]
  intro x h
  simp only [mem_coe, Finsupp.mem_support_iff, Ne]
  contrapose! h
  simp [h]

end OfFinsupp

section EmbDomain

variable [PartialOrder ℕ] [CommRing R]

open Classical in
/-- A summable family can be reindexed by an embedding without changing its sum. -/
def embDomain (s : SummableFamily R α) (f : α ↪ β) : SummableFamily ℕ R β where
  toFun b := if h : b ∈ Set.range f then s (Classical.choose h) else 0
  isPWO_iUnion_support' := by
    refine s.isPWO_iUnion_support.mono (Set.iUnion_subset fun b g h => ?_)
    by_cases hb : b ∈ Set.range f
    · rw [dif_pos hb] at h
      exact Set.mem_iUnion.2 ⟨Classical.choose hb, h⟩
    · simp [-Set.mem_range, dif_neg hb] at h
  finite_co_support' g :=
    ((s.finite_co_support g).image f).subset
      (by
        intro b h
        by_cases hb : b ∈ Set.range f
        · simp only [Ne, Set.mem_setOf_eq, dif_pos hb] at h
          exact ⟨Classical.choose hb, h, Classical.choose_spec hb⟩
        · simp only [Ne, Set.mem_setOf_eq, dif_neg hb, coeff_zero, not_true_eq_false] at h)

variable (s : SummableFamily R α) (f : α ↪ β) {a : α} {b : β}

open Classical in
theorem embDomain_apply :
    s.embDomain f b = if h : b ∈ Set.range f then s (Classical.choose h) else 0 :=
  rfl

@[simp]
theorem embDomain_image : s.embDomain f (f a) = s a := by
  rw [embDomain_apply, dif_pos (Set.mem_range_self a)]
  exact congr rfl (f.injective (Classical.choose_spec (Set.mem_range_self a)))

@[simp]
theorem embDomain_notin_range (h : b ∉ Set.range f) : s.embDomain f b = 0 := by
  rw [embDomain_apply, dif_neg h]

@[simp]
theorem hsum_embDomain : (s.embDomain f).hsum = s.hsum := by
  classical
  ext g
  simp only [coeff_hsum, embDomain_apply, apply_dite HahnSeries.coeff, dite_apply, coeff_zero]
  exact finsum_emb_domain f fun a => (s a).coeff g

end EmbDomain

section powers

theorem support_pow_subset_closure [CommRing ℕ] [PartialOrder ℕ] [IsOrderedCancelAddMonoid ℕ]
    [Semiring R] (x : PowerSeries R)
    (n : ℕ) : support (x ^ n) ⊆ AddSubmonoid.closure (support x) := by
  intro g hn
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, mem_support, coeff_one, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    simp only [hn, SetLike.mem_coe]
    exact AddSubmonoid.zero_mem _
  | succ n ih =>
    obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset_add_support hn
    exact SetLike.mem_coe.2 (AddSubmonoid.add_mem _ (ih hi) (AddSubmonoid.subset_closure hj))

theorem isPWO_iUnion_support_powers [CommRing ℕ] [LinearOrder ℕ] [IsOrderedCancelAddMonoid ℕ]
    [Semiring R]
    {x : PowerSeries R} (hx : 0 ≤ x.order) :
    (⋃ n : ℕ, (x ^ n).support).IsPWO :=
  (x.isPWO_support'.addSubmonoid_closure
    fun _ hg => le_trans hx (order_le_of_coeff_ne_zero (Function.mem_support.mp hg))).mono
    (Set.iUnion_subset fun n => support_pow_subset_closure x n)

theorem co_support_zero [CommRing ℕ] [PartialOrder ℕ] [IsOrderedCancelAddMonoid ℕ]
    [Semiring R] (g : ℕ) :
    {a | ¬((0 : PowerSeries R) ^ a).coeff g = 0} ⊆ {0} := by
  simp only [Set.subset_singleton_iff, Set.mem_setOf_eq]
  intro n hn
  by_contra h'
  simp_all only [ne_eq, not_false_eq_true, zero_pow, coeff_zero, not_true_eq_false]

variable [CommRing ℕ] [LinearOrder ℕ] [IsOrderedCancelAddMonoid ℕ] [CommRing R]

theorem pow_finite_co_support {x : PowerSeries R} (hx : 0 < x.orderTop) (g : ℕ) :
    Set.Finite {a | ((fun n ↦ x ^ n) a).coeff g ≠ 0} := by
  have hpwo : Set.IsPWO (⋃ n, support (x ^ n)) :=
    isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt hx)
  by_cases h0 : x = 0; · exact h0 ▸ Set.Finite.subset (Set.finite_singleton 0) (co_support_zero g)
  by_cases hg : g ∈ ⋃ n : ℕ, { g | (x ^ n).coeff g ≠ 0 }
  swap; · exact Set.finite_empty.subset fun n hn => hg (Set.mem_iUnion.2 ⟨n, hn⟩)
  apply hpwo.isWF.induction hg
  intro y ys hy
  refine ((((addAntidiagonal x.isPWO_support hpwo y).finite_toSet.biUnion
    fun ij hij => hy ij.snd (mem_addAntidiagonal.1 (mem_coe.1 hij)).2.1 ?_).image Nat.succ).union
      (Set.finite_singleton 0)).subset ?_
  · obtain ⟨hi, _, rfl⟩ := mem_addAntidiagonal.1 (mem_coe.1 hij)
    exact lt_add_of_pos_left ij.2 <| lt_of_lt_of_le ((zero_lt_orderTop_iff h0).mp hx) <|
      order_le_of_coeff_ne_zero <| Function.mem_support.mp hi
  · rintro (_ | n) hn
    · exact Set.mem_union_right _ (Set.mem_singleton 0)
    · obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset_add_support hn
      refine Set.mem_union_left _ ⟨n, Set.mem_iUnion.2 ⟨⟨j, i⟩, Set.mem_iUnion.2 ⟨?_, hi⟩⟩, rfl⟩
      simp only [mem_coe, mem_addAntidiagonal, mem_support, ne_eq, Set.mem_iUnion]
      exact ⟨hj, ⟨n, hi⟩, add_comm j i⟩

/-- A summable family of powers of a Hahn series `x`. If `x` has non-positive `orderTop`, then
return a junk value given by pretending `x = 0`. -/
@[simps]
def powers (x : PowerSeries R) : SummableFamily ℕ R ℕ where
  toFun n := (if 0 < x.orderTop then x else 0) ^ n
  isPWO_iUnion_support' := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt h)
    · simp only [h, ↓reduceIte]
      apply isPWO_iUnion_support_powers
      rw [order_zero]
  finite_co_support' g := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact pow_finite_co_support h g
    · simp only [h, ↓reduceIte]
      exact pow_finite_co_support (orderTop_zero (R := R) (ℕ := ℕ) ▸ WithTop.top_pos) g

theorem powers_of_orderTop_pos {x : PowerSeries R} (hx : 0 < x.orderTop) (n : ℕ) :
    powers x n = x ^ n := by
  simp [hx]

theorem powers_of_not_orderTop_pos {x : PowerSeries R} (hx : ¬ 0 < x.orderTop) :
    powers x = .single 0 1 := by
  ext a
  obtain rfl | ha := eq_or_ne a 0 <;> simp [powers, *]

@[simp]
theorem powers_zero : powers (0 : PowerSeries R) = .single 0 1 := by
  ext n
  rw [powers_of_orderTop_pos (by simp)]
  obtain rfl | ha := eq_or_ne n 0 <;> simp [*]

variable {x : PowerSeries R} (hx : 0 < x.orderTop)

include hx in
@[simp]
theorem coe_powers : ⇑(powers x) = HPow.hPow x := by
  ext1 n
  simp [hx]

include hx in
theorem embDomain_succ_smul_powers :
    (x • powers x).embDomain ⟨Nat.succ, Nat.succ_injective⟩ =
      powers x - ofFinsupp (Finsupp.single 0 1) := by
  apply SummableFamily.ext
  rintro (_ | n)
  · simp [hx]
  · -- FIXME: smul_eq_mul introduces type confusion between HahnModule and HahnSeries.
    simp [embDomain_apply, of_symm_smul_of_eq_mul, powers_of_orderTop_pos hx, pow_succ',
      -smul_eq_mul, -Algebra.id.smul_eq_mul]

include hx in
theorem one_sub_self_mul_hsum_powers : (1 - x) * (powers x).hsum = 1 := by
  rw [← hsum_smul, sub_smul 1 x (powers x), one_smul, hsum_sub, ←
    hsum_embDomain (x • powers x) ⟨Nat.succ, Nat.succ_injective⟩, embDomain_succ_smul_powers hx]
  simp

end powers

end SummableFamily

section Inversion

section CommRing

variable [CommRing ℕ] [LinearOrder ℕ] [IsOrderedCancelAddMonoid ℕ] [CommRing R]

theorem one_minus_single_neg_mul {x y : PowerSeries R} {r : R} (hr : r * x.leadingCoeff = 1)
    (hxy : x = y + single x.order x.leadingCoeff) (oinv : ℕ) (hxo : oinv + x.order = 0) :
    1 - single oinv r * x = -(single oinv r * y) := by
  nth_rw 1 [hxy]
  rw [mul_add, single_mul_single, hr, hxo,
    sub_add_eq_sub_sub_swap, sub_eq_neg_self, sub_eq_zero_of_eq single_zero_one.symm]

theorem unit_aux (x : PowerSeries R) {r : R} (hr : r * x.leadingCoeff = 1)
    (oinv : ℕ) (hxo : oinv + x.order = 0) :
    0 < (1 - single oinv r * x).orderTop := by
  let y := (x - single x.order x.leadingCoeff)
  by_cases hy : y = 0
  · have hrx : (single oinv) r * x = 1 := by
      rw [eq_of_sub_eq_zero hy, single_mul_single, hxo, hr, single_zero_one]
    simp only [hrx, sub_self, orderTop_zero, WithTop.top_pos]
  · have hr' : IsRegular r := IsUnit.isRegular <| .of_mul_eq_one x.leadingCoeff hr
    have hy' : 0 < (single oinv r * y).order := by
      rw [(order_single_mul_of_isRegular hr' hy)]
      refine pos_of_lt_add_right (a := x.order) ?_
      rw [← add_assoc, add_comm x.order, hxo, zero_add]
      exact order_lt_order_of_eq_add_single (sub_add_cancel x _).symm hy
    rw [one_minus_single_neg_mul hr (sub_add_cancel x _).symm _ hxo, orderTop_neg]
    exact zero_lt_orderTop_of_order hy'

theorem isUnit_of_isUnit_leadingCoeff_AddUnitOrder {x : PowerSeries R} (hx : IsUnit x.leadingCoeff)
    (hxo : IsAddUnit x.order) : IsUnit x := by
  let ⟨⟨u, i, ui, iu⟩, h⟩ := hx
  rw [Units.val_mk] at h
  rw [h] at iu
  have h' := SummableFamily.one_sub_self_mul_hsum_powers (unit_aux x iu _ hxo.addUnit.neg_add)
  rw [sub_sub_cancel] at h'
  exact isUnit_of_mul_isUnit_right (.of_mul_eq_one _ h')

end CommRing

section IsDomain

variable [AddCommGroup ℕ] [LinearOrder ℕ] [IsOrderedAddMonoid ℕ] [CommRing R] [IsDomain R]

theorem isUnit_iff {x : PowerSeries R} : IsUnit x ↔ IsUnit (x.leadingCoeff) := by
  constructor
  · rintro ⟨⟨u, i, ui, iu⟩, rfl⟩
    refine
      .of_mul_eq_one (i.leadingCoeff)
        ((coeff_mul_order_add_order u i).symm.trans ?_)
    rw [ui, coeff_one, if_pos]
    rw [← order_mul (left_ne_zero_of_mul_eq_one ui) (right_ne_zero_of_mul_eq_one ui), ui, order_one]
  · rintro ⟨⟨u, i, ui, iu⟩, hx⟩
    rw [Units.val_mk] at hx
    rw [hx] at iu
    have h :=
      SummableFamily.one_sub_self_mul_hsum_powers (unit_aux x iu _ (neg_add_cancel x.order))
    rw [sub_sub_cancel] at h
    exact isUnit_of_mul_isUnit_right (.of_mul_eq_one _ h)

end IsDomain

section Field

variable [AddCommGroup ℕ] [LinearOrder ℕ] [IsOrderedAddMonoid ℕ] [Field R]

@[simps -isSimp inv]
instance : DivInvMonoid (PowerSeries R) where
  inv x :=
    single (-x.order) (x.leadingCoeff)⁻¹ *
      (SummableFamily.powers <| 1 - single (-x.order) (x.leadingCoeff)⁻¹ * x).hsum

@[simp]
theorem inv_single (a : ℕ) (r : R) : (single a r)⁻¹ = single (-a) r⁻¹ := by
  obtain rfl | hr := eq_or_ne r 0
  · simp [inv_def]
  · simp [inv_def, hr]

@[simp]
theorem single_div_single (a b : ℕ) (r s : R) :
    single a r / single b s = single (a - b) (r / s) := by
  rw [div_eq_mul_inv, sub_eq_add_neg, div_eq_mul_inv, inv_single, single_mul_single]

instance instField : Field (PowerSeries R) where
  inv_zero := by simp [inv_def]
  mul_inv_cancel x x0 := by
    have h :=
      SummableFamily.one_sub_self_mul_hsum_powers
        (unit_aux x (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr x0)) _ (neg_add_cancel x.order))
    rw [sub_sub_cancel] at h
    rw [inv_def, ← mul_assoc, mul_comm x, h]
  nnqsmul := (· • ·)
  qsmul := (· • ·)
  nnqsmul_def q x := by ext; simp [← single_zero_nnratCast, NNRat.smul_def]
  qsmul_def q x := by ext; simp [← single_zero_ratCast, Rat.smul_def]
  nnratCast_def q := by
    simp [← single_zero_nnratCast, ← single_zero_natCast, NNRat.cast_def]
  ratCast_def q := by
    simp [← single_zero_ratCast, ← single_zero_intCast, ← single_zero_natCast, Rat.cast_def]

example : (instSMul : SMul NNRat (PowerSeries R)) = NNRat.smulDivisionSemiring := rfl
example : (instSMul : SMul ℚ (PowerSeries R)) = Rat.smulDivisionRing := rfl

theorem single_zero_ofScientific (m e s) :
    single (0 : ℕ) (OfScientific.ofScientific m e s : R) = OfScientific.ofScientific m e s := by
  simpa using single_zero_ratCast (ℕ := ℕ) (R := R) (OfScientific.ofScientific m e s)

end Field

end Inversion

end HahnSeries
-/
