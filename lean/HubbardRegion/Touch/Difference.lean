-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Local

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

def fraction (F : Field d X j) := (phase F).indicator (fun _ => (1:ℝ))

lemma fraction_int {μ : Measure X} (hm : NullMeasurableSet (phase F) μ) (hf : μ (phase F) ≠ ⊤) :
    Integrable (fraction F) μ ∧ (∫ x, fraction F x ∂μ) = μ.real (phase F) :=
  ⟨(integrable_indicator_iff₀ hm).mpr (integrableOn_const hf),by simp [fraction,integral_indicator₀ hm]⟩

lemma fraction_blown (hr : 0 < r) (D : Geometry d X) (F : Field d X j) (x : Space d) :
    fraction F (D.cover (r • x)) = fraction (blown D F r) x := by
  by_cases hx : x ∈ phase (blown D F r)
  · simp [fraction,hx,(blow_phase hr F D x).mpr hx]
  simp [fraction,hx,mt (blow_phase hr F D x).mp hx]

variable [TopologicalSpace X]

lemma Change.volume_diff [OpensMeasurableSpace X] (hd : Atlas D R) (hr : 0 < r)
    (hr' : r ≤ R) (hf : Competitor D F) (h : Change D r F G) :
    D.vol.real (phase G) - D.vol.real (phase F) = r^d.toNat *
      ((ballVol d).real (phase (blown D G r)) - (ballVol d).real (phase (blown D F r))) := by
  have hG := fraction_int (phase_nullMeasurable h.sobolev) (h.finite hd hf)
  have hF := fraction_int (phase_nullMeasurable hf.1.1) hf.2.1
  have hg := fraction_int (square_scaled hd hr hr' h.sobolev).phase (measure_ne_top _ _)
  have hh := fraction_int (square_scaled hd hr hr' hf.1.1).phase (measure_ne_top _ _)
  have hz (x) (hx : x ∉ localBall D 0 r) : (fraction G - fraction F) x = 0 := by
    have he : x ∈ phase G ↔ x ∈ phase F := by simp [phase,density,(h.outside x hx).1]
    by_cases h' : x ∈ phase G
    · simp [fraction,h',he.mp h']
    simp [fraction,h',mt he.mpr h']
  rw [← hG.2,← hF.2,← hg.2,← hh.2,← integral_sub hG.1 hF.1,← integral_sub hg.1 hh.1]
  simpa only [Pi.sub_apply,fraction_blown hr,smul_eq_mul] using
    local_integral hd hr hr' (hG.1.sub hF.1).aestronglyMeasurable hz

open scoped Matrix.Norms.L2Operator

lemma Change.gram_diff (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R) (hf : Admissible D F)
    (h : Change D r F G) :
    gram D G - 1 = r^d.toNat • r^2 •
      (gram (localGeometry d) (blown D G r) - gram (localGeometry d) (blown D F r)) := by
  rw [← hf.2.1]
  ext i k
  have hG : Integrable (pair G i k) D.vol := pairing (h.sobolev i).1 (h.sobolev k).1
  have hF : Integrable (pair F i k) D.vol := pairing (hf.1 i).1 (hf.1 k).1
  have hg := square_scaled hd hr hr' h.sobolev
  have hh := square_scaled hd hr hr' hf.1
  have hz (x) (hx : x ∉ localBall D 0 r) : (pair G i k - pair F i k) x = 0 := by
    simp [pair,(h.outside x hx).1]
  have he := local_integral hd hr hr' (hG.sub hF).aestronglyMeasurable hz
  simp only [Pi.sub_apply,blow_pair hr,← smul_sub] at he
  rw [integral_sub hG hF,integral_smul,integral_sub
    (show Integrable (pair (blown D G r) i k) (ballVol d) from intInner (hg.val i) (hg.val k))
    (show Integrable (pair (blown D F r) i k) (ballVol d) from intInner (hh.val i) (hh.val k))] at he
  exact he

end Touch

end HubbardRegion
