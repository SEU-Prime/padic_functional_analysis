/-
Copyright (c) 2025 Hanliu Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shanwen Wang ,Hanliu Jiang
-/

import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Algebra.DirectSum.Basic

set_option maxHeartbeats 1000000000000000000000000000000000000000000
set_option synthInstance.maxHeartbeats 1000000000000000000000000000000

suppress_compilation

variable {R : Type*} [CommRing R](I:Ideal R)
variable {S : Type*} [CommRing S][Algebra R S](J:Ideal S)
variable {P : Type*} [CommRing P][Algebra R P](L:Ideal P)


namespace LinearMap



private def liftQ1 (f : S →ₗ[R] P) (hp:
J.1 ≤ (ker f).1):
    S ⧸J →ₗ[R] P :=
    { QuotientAddGroup.lift J.toAddSubgroup
    f.toAddMonoidHom hp with
    map_smul' := by rintro a ⟨x⟩; exact f.map_smulₛₗ a x }

private def mkQ1 {C : Type*} [CommRing C][Algebra R C](B:Ideal C):
C →ₗ[R] C⧸ B where
  toFun := B.mkQ
  map_add' _ _:=rfl
  map_smul' _ _ :=rfl
private def mapQ1 (f : S →ₗ[R] P) (hp:
J.1 ≤ L.toAddSubmonoid.comap f)
 :  S ⧸ J →ₗ[R] P⧸ L:=
liftQ1  J ((mkQ1 L).comp f) <|
 by
  intro a sa
  unfold LinearMap.mkQ1
  simp only [Submodule.mem_toAddSubmonoid, mem_ker, coe_comp, coe_mk, AddHom.coe_mk,
    Function.comp_apply, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp sa)




private def AlgebrareduceModIdealAux (f : S →ₗ[R] P)(hp:
(J • ⊤ : Submodule S S).1 ≤ (L • ⊤ : Submodule P P).toAddSubmonoid.comap f)
 :
   S ⧸ (J • ⊤ : Submodule S S) →ₗ[R] P ⧸ (L • ⊤ : Submodule P P) :=mapQ1 _ _ f hp



end LinearMap
namespace AdicCompletion
variable (f : S →ₗ[R] P)
open LinearMap
private def help1{C : Type*} [CommRing C][Algebra R C](B:Ideal C):R →+* (AdicCauchySequence B C) where
  toFun a:= (algebraMap C (AdicCauchySequence B C)) ((algebraMap R C) a)
  map_one' :=by simp
  map_mul' _ _ :=by simp
  map_zero' :=by simp
  map_add' :=by simp
instance : Algebra R (AdicCauchySequence J S) :=by
 refine RingHom.toAlgebra (help1 J)
#check AddSubmonoid.smul_le
@[simp]
lemma equiv (a:AdicCauchySequence J S)(r:R)(n:ℕ) : (r•a) n =r• (a n) :=by
  have: r• a =((algebraMap R S) r)•a :=by rfl
  rw[this]
  simp
  exact Eq.symm (Algebra.smul_def r (a n))


def mapAlg (hp:∀ n,
(J^n • ⊤ : Submodule S S).1 ≤ (L^n • ⊤ : Submodule P
 P).toAddSubmonoid.comap f) :
 AdicCauchySequence J S →ₗ[R] AdicCauchySequence L P where
   toFun a:=⟨fun n ↦ f (a n), fun {m n} hmn ↦ by
     rcases a with ⟨a1,a2⟩
     simp only [smul_eq_mul, Ideal.mul_top]
     unfold IsAdicCauchy at a2
     have :=a2 hmn
     rw [SModEq.sub_mem ,← Submodule.mem_toAddSubmonoid] at this
     rw [SModEq.sub_mem,← map_sub ,← Submodule.mem_toAddSubmonoid]
     have:=hp m this
     simp only [smul_eq_mul, Ideal.mul_top, AddSubmonoid.mem_comap,
     ] at this
     exact this
 ⟩
   map_add' a b:=by ext n; simp
   map_smul' r a :=by
    ext n
    simp only [smul_apply, map_smul, RingHom.id_apply]
    rw[equiv _ _ _,map_smul f _ _,equiv _ _ _]

private def ReduceModIdeal (n:ℕ)(hp:∀ n,
(J^n • ⊤ : Submodule S S).1 ≤
((L^n • ⊤ : Submodule P P)).toAddSubmonoid.comap f)
 :
   S ⧸ (J^n • ⊤ : Submodule S S) →ₗ[R] P ⧸ (L^n • ⊤ : Submodule P P) :=
 mapQ1 (J^n • ⊤ : Submodule S S) (L^n • ⊤ : Submodule P P) f (hp n)

@[simp]
theorem reduceModIdeal_apply (n:ℕ) (x : S)(hp:∀ n,
(J^n • ⊤ : Submodule S S).1 ≤ ((L^n • ⊤ : Submodule P P)).toAddSubmonoid.comap f):
    (ReduceModIdeal  J L f n hp) (Submodule.Quotient.mk (p := (J^n • ⊤ : Submodule S S)) x) =
      Submodule.Quotient.mk (p := (L^n • ⊤ : Submodule P P)) (f x) :=rfl

private def AlgebraAdicCompletion.eval (n:ℕ):
AdicCompletion J S →ₗ[R] S ⧸( J ^ n • ⊤: Submodule S S) where
  toFun := AdicCompletion.eval J S n
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

lemma adicequiv{m n :ℕ }(hmn :m≤ n)(hp:∀ n,
(J^n • ⊤ : Submodule S S).1 ≤ ((L^n • ⊤ : Submodule P P)).toAddSubmonoid.comap f):
 transitionMap L P hmn  ∘  AdicCompletion.ReduceModIdeal _ _ f n hp ∘
( AdicCompletion.AlgebraAdicCompletion.eval (R:=R) J n) =
    AdicCompletion.ReduceModIdeal _ _ f m hp  ∘
    AdicCompletion.AlgebraAdicCompletion.eval (R:=R) J m:=by
    ext s
    rcases s with ⟨s1,s2⟩
    unfold AdicCompletion.AlgebraAdicCompletion.eval  eval
    simp
    rw[←(s2 hmn)]
    have:=by
      exact Submodule.Quotient.mk_surjective (J^n • ⊤ : Submodule S S)
    unfold Function.Surjective at this
    rcases (this (s1 n)) with ⟨r,rs⟩
    rw[← rs]
    simp[reduceModIdeal_apply]
    rfl
example (A B : ℕ → ℕ) : A =B ↔  ∀  a, A a = B a  :=by
exact funext_iff

def adicCompletionAux (hp:∀ n,
(J^n • ⊤ : Submodule S S).1 ≤ ((L^n • ⊤ : Submodule P P)).toAddSubmonoid.comap f):
    AdicCompletion J S →ₗ[R] AdicCompletion L P where
      toFun a := {
        val n:= ((ReduceModIdeal  J L f n hp) (a.val n))

        property := by
         intro m n hmn
         simp only [smul_eq_mul]
         have:=(adicequiv (R:=R) J L f hmn hp)
         rw[funext_iff] at this
         have :=this a
         unfold AlgebraAdicCompletion.eval  AdicCompletion.eval at this
         simp at this
         exact this
      }
      map_add' a b :=by
        ext n
        simp
      map_smul' r a:=by
        ext n
        simp
        have: AlgebraAdicCompletion.eval (R:=R) J n (r•a)=
         r• (AlgebraAdicCompletion.eval (R:=R) J n a):=by
         simp only [smul_eq_mul, map_smul]
        unfold AlgebraAdicCompletion.eval  AdicCompletion.eval at this
        simp only [ coe_mk, AddHom.coe_mk] at this
        rw[this,map_smul]
        exact rfl



#check AlgebraAdicCompletion.eval (R:=R) J
end AdicCompletion
