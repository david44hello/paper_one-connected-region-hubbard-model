-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Virial
public import HubbardRegion.Size.Reduction

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

variable {c : ℝ}

lemma volumeFactor_pos (h : Bounds d c C) : 0 < volumeFactor d C := by
  have ha := exchangeDensity_pos d
  have hd := dim_toReal_pos d
  have hc := h.pos.trans h.large
  unfold volumeFactor
  positivity

theorem whole_volume (h : Bounds d c C) (hj : 1 ≤ j) (hf : Minimizes (whole d) F) :
    VolumeEstimate d (volumeFactor d C) j (volume (support (whole d) F)) := by
  obtain ⟨_,_,he⟩ := ((theorem_1_2 d).1 j hj).1 F hf
  rw [show volume (support (whole d) F) = volume (phase F) from measure_congr he]
  refine ⟨hf.1.2.1,(precise_volume h hj hf).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj : (1:ℝ) ≤ j) ?_)
      (volumeFactor_pos h).le)⟩
  have hd := dim_toReal_pos d
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le hd (by linarith)

theorem size_from_diameter (h : Bounds d c C) {B : ℝ} (hB : 0 < B)
    (hd : ∀ j : ℕ, 1 ≤ j → ∀ F : Field d (Space d) j, Minimizes (whole d) F →
      ∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a, |x a-y a| ≤ spanScale d B j / 8)
    (ht : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, spanScale d B j ≤ l.val →
      cost (periodic d l) j = cost (whole d) j ∧
      ∀ F : Field d (Torus d l) j, Minimizes (periodic d l) F →
        InCube (d := d) (l := l) (support (periodic d l) F) (spanScale d B j / 4) ∧
        ∃ G : Field d (Space d) j, Minimizes (whole d) G ∧
          (periodic d l).vol (support (periodic d l) F) = volume (support (whole d) G)) :
    ContinuumSize d (max B (volumeFactor d C)) := by
  intro j hj
  have hw : spanScale d B j ≤ spanScale d (max B (volumeFactor d C)) j :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hv {G : Field d (Space d) j} (hg : Minimizes (whole d) G) :
      VolumeEstimate d (max B (volumeFactor d C)) j (volume (support (whole d) G)) := by
    have hh := whole_volume h hj hg
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  constructor
  · intro G hg
    obtain ⟨y,hy⟩ := hd j hj G hg
    exact ⟨⟨y,fun x hx a => (hy x hx a).trans (by gcongr)⟩,hv hg⟩
  intro l hl
  obtain ⟨ha,hb⟩ := ht j hj l (hw.trans hl)
  refine ⟨ha,fun F hf => ?_⟩
  obtain ⟨⟨y,hy⟩,G,hg,he⟩ := hb F hf
  exact ⟨⟨y,fun x hx a => (hy x hx a).trans (by gcongr)⟩,he.symm ▸ hv hg⟩

end Size

end HubbardRegion
