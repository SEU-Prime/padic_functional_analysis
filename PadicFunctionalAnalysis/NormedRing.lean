import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Basic
import PadicFunctionalAnalysis.PadicMeasure
import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology



open Finset Function Filter Metric
noncomputable section



class  NormedleOneCommRing  (E: Type*) extends NormedCommRing E where
      norm_one : ∀ x:E  , ‖x‖ ≤ 1



namespace NormleOneCommRing

variable {E :Type*} [NormedleOneCommRing E]

lemma norm_le_one :∀ x:E  , ‖x‖ ≤ 1 :=by exact fun x ↦ NormedleOneCommRing.norm_one x

instance norm_one_padic{p:ℕ}[hp : Fact p.Prime] :NormedleOneCommRing ℤ_[p] :=by
 refine { toNormedCommRing := PadicInt.instNormedCommRing p,
          norm_one :=PadicInt.norm_le_one }
