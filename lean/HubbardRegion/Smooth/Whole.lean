-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Mollify
public import HubbardRegion.Smooth.Diagonal

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open scoped Convolution
open OAI.Bernoulli.SobolevDensity OAI.Bernoulli.Mollification
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

open Cutoff

lemma cut_compact (F : Field d (Space d) j) (n : ℕ) (i : Fin j) :
    HasCompactSupport ((approx F n).value i) ∧
      ∀ a, HasCompactSupport ((approx F n).grad i a) := by
  have hc := cutoff_compact d n
  exact ⟨hc.smul_right,fun a => hc.smul_right.add
    (hc.fderiv_apply ℝ (axis (d := d) a)).smul_right⟩

theorem density_whole (d : Dim) (j : ℕ) : SmoothDensity (whole d) j := by
  intro F hf
  let U := fun n => mollify (approx F n)
  have hu (n) : StrongField volume (U n) (approx F n) := by
    intro i
    have h := approx_h1 hf n i
    have hc := cut_compact F n i
    exact ⟨regularize_strong h.1 hc.1, fun a => regularize_strong (h.2 a).1 (hc.2 a)⟩
  obtain ⟨k,hk⟩ := strong_diag (cut_converges hf) hu
  refine ⟨fun n => U n (k n),fun n => ?_,hk⟩
  have hs := mollified (approx_h1 hf n) (fun i => (cut_compact F n i).1) (k n)
  let : IsLocallyFiniteMeasure (whole d).vol := by
    change IsLocallyFiniteMeasure (volume : Measure (Space d))
    infer_instance
  exact ⟨hs,classical_h1 (Growth.whole_atlas d) hs⟩

end Smooth

end HubbardRegion
