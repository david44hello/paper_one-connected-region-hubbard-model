-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Diameter

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

theorem continuum_of_density {c C δ A : ℝ}
    (hb : Bounds d c C) (hd : 0 < δ) (hc : Concentrated d δ A) :
    ∃ B, 0 < B ∧ ContinuumSize d B := by
  obtain ⟨B,hB⟩ := choose_radius d hd A
  refine ⟨max B (volumeFactor d C),lt_max_of_lt_left hB.pos,
    size_from_diameter hb hB.pos (fun j hj _ => small_whole hB hc hj) ?_⟩
  intro j hj l hl
  obtain ⟨F,hf⟩ := (theorem_1_1 d j hj).1.1
  obtain ⟨p,hp⟩ := small_whole hB hc hj hf
  have hle := torus_below hj hf hl hp
  have ht (T : Field d (Torus d l) j) (hT : Minimizes (periodic d l) T) :=
    small_torus hB hc hj hl hle hT
  obtain ⟨G,hg⟩ := ((theorem_1_1 d j hj).2 l).1
  obtain ⟨y,hy⟩ := ht G hg
  refine ⟨(unroll hj hl hg hy hle).1,fun T hT => ?_⟩
  obtain ⟨z,hz⟩ := ht T hT
  exact ⟨torus_cube hl hz,(unroll hj hl hT hz hle).2⟩

theorem continuum_of_geometry {c C : ℝ} (hb : Bounds d c C) (hg : GeometricEstimates d) :
    ∃ B, 0 < B ∧ ContinuumSize d B := by
  obtain ⟨δ,A,hd,_,hc⟩ := concentrate hg
  exact continuum_of_density hb hd hc

end Size

end HubbardRegion
