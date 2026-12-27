-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.BoxAverage

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

lemma cost_nonnegative {X : Type} [MeasurableSpace X] (D : Geometry d X) (k : ℕ) : 0 ≤ cost D k := by
  unfold cost
  apply Real.sInf_nonneg
  rintro _ ⟨G, _, rfl⟩
  exact energy_nonneg D G

/-- Lemma 6.1 follows from uniform localization, strict binding and the
large-torus energy limit. -/
theorem clustering_of_boxes (hj : 1 ≤ j) (hs : StrictBinding d)
    (hl : EnergyLimit d j atTop (cost (whole d) j))
    (hb : LocalizationEstimate d j) : Clustering d j := by
  intro ζ hz
  obtain ⟨g, hg, ha⟩ := averaged_penalty hs hj (cost_nonnegative _ _)
  let K := 1 + cost (whole d) 1 + g
  have hK : 0 < K := by unfold K; linarith [cost_nonnegative (whole d) 1]
  let ε := g * ζ / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M, B, hm, hB, hbox⟩ := hb (ε / K) (by positivity)
  obtain ⟨R₀, hr, hR⟩ := uniform_large d
    (fun s => s.scaledY d j < cost (whole d) j + ε)
    (fun t ht => (hl t ht).2.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))
  refine ⟨2*M, max B R₀, ε, by positivity, by positivity, he, ?_⟩
  intro s hscale hside hN ρ hρ
  have hpos := s.R_pos d
  have hP : Projected d j s ρ := ⟨hN, hρ.1, hρ.2.1, hρ.2.2.1⟩
  have h₁ := hbox s ((le_max_left _ _).trans hscale)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le).trans hside) ρ hP
  have h₂ := hR s ((le_max_right _ _).trans hscale)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le).trans hside)
  have h₃ := ha _ _ _ _ hP h₁
  rw [show (1 + cost (whole d) 1 + g) * (ε / K) = ε from mul_div_cancel₀ _ hK.ne'] at h₃
  have hy : scaledState d j s ρ ≤ s.scaledY d j + ε := by
    have h' := mul_le_mul_of_nonneg_left hρ.2.2.2 (sq_nonneg (s.R d))
    rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at h'
    unfold scaledState HubbardSurface.stateDopingY Sample.scaledY torusY excessY
    linarith
  apply le_of_mul_le_mul_left _ hg
  have hid : 3 * ε = g * ζ := by unfold ε; ring
  linarith

end HubbardRegion
