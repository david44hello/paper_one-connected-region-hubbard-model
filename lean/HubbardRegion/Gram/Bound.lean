-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Integral
public import HubbardRegion.Partitions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

variable [MeasurableSpace X]

/-- Lemma 2.1. Orthonormalization uses the inverse square root of the
Gram matrix. The kinetic estimate applies independently in each direction.
The new positive set lies in the old one. -/
theorem lemma_2_1 (D : Geometry d X) (j : ℕ) : GramBound D j := by
  intro F h hr hfin hnear
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat
    (by cases d <;> decide)).2
  have hkin : 0 ≤ kinetic D F := integral_nonneg (kineticDensity_nonneg F)
  by_cases hj : j = 0
  · subst j
    rw [cost_zero]
    positivity
  let : NeZero j := ⟨hj⟩
  obtain ⟨A, hA, _, hn⟩ := correction (gram_pos h) hnear
  have hs := corrected_h1 h A
  have hsubset : D.vol (phase (corrected A F)) ≤ D.vol (phase F) :=
    measure_mono (corrected_phase A F)
  have hf : Competitor D (corrected A F) :=
    ⟨⟨hs, (corrected_gram h A).trans hA, corrected_rank hr A⟩,
      ne_top_of_le_ne_top hfin hsubset, (integrable_cost hs).integrableOn⟩
  apply le_trans (cost_le hf)
  unfold energy
  exact add_le_add ((kinetic_mix A h hr).trans (mul_le_mul_of_nonneg_right hn hkin))
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hsubset) ha.le)

/-- For a Sobolev tuple the finite kinetic integral is automatic, so only
the finite phase volume needs to be checked beyond admissibility. -/
theorem competitor_iff {D : Geometry d X} {F : Field d X j} :
    Competitor D F ↔ Admissible D F ∧ D.vol (phase F) ≠ ⊤ :=
  ⟨fun h => ⟨h.1, h.2.1⟩,
   fun h => ⟨h.1, h.2, (integrable_cost (D := D) (F := F) h.1.1).integrableOn⟩⟩

end Ortho

end HubbardRegion
