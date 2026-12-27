-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Lemma
public import HubbardRegion.Pieces.Pauli

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Smooth
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]

def ClassicalField (D : Geometry d X) (F : Field d X j) : Prop :=
  ∀ i, ContDiff ℝ ∞ (F.value i ∘ D.cover) ∧ HasCompactSupport (F.value i) ∧
    ∀ a x, F.grad i a (D.cover x) = fderiv ℝ (F.value i ∘ D.cover) x (axis (d := d) a)

def StrongField (μ : Measure X) (S : ℕ → Field d X j) (F : Field d X j) : Prop :=
  ∀ i, StrongL2 μ (fun n => (S n).value i) (F.value i) ∧
    ∀ a, StrongL2 μ (fun n => (S n).grad i a) (F.grad i a)

/-- Ordinary density in H¹. No restriction on spin line or Gram matrix. -/
def SmoothDensity (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, SobolevTuple D F →
    ∃ S : ℕ → Field d X j, (∀ n, ClassicalField D (S n) ∧ SobolevTuple D (S n)) ∧
      StrongField D.vol S F

end Smooth

end HubbardRegion
