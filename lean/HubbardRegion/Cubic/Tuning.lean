-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubic.Exact

@[expose] public section
noncomputable section
namespace HubbardTexture

lemma base_lt : 0.653 < limitA := by
  rw [limitA_eq,HubbardRegion.alpha,HubbardRegion.gamma_three,lt_div_iff₀ (by linarith [gam_floor])]
  linarith [gamma_lt]

class Tuning where
  coeff : ℝ
  lower : 0.653 ≤ coeff
  upper : coeff < limitA

theorem tuning_close {ε : ℝ} (he : 0 < ε) :
    ∃ c : Tuning, limitA - c.coeff ≤ ε := by
  refine ⟨⟨max 0.653 (limitA-ε),le_max_left _ _,max_lt base_lt (by linarith)⟩,?_⟩
  dsimp only
  linarith [le_max_right (0.653:ℝ) (limitA-ε)]

variable [Tuning]

def slopeA : ℝ := Tuning.coeff
def slopeT : ℝ := 1-slopeA
lemma slope_floor : 0.653 ≤ slopeA := Tuning.lower
lemma slope_lt : slopeA < limitA := Tuning.upper
lemma slope_pos : 0 < slopeA := by linarith [slope_floor]
lemma slope_one : slopeA ≤ 1 := slope_lt.le.trans limitA_le
lemma other_pos : 0 ≤ slopeT := sub_nonneg.mpr slope_one
lemma slope_gap : 0 < limitA - slopeA := sub_pos.mpr slope_lt
end HubbardTexture
