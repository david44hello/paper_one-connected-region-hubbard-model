-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Outside

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

open Size Ortho
variable {F : Field d (Space d) j} {y : Space d} {C δ : ℝ}

structure Cloud (d : Dim) (j : ℕ) (v : Space d → ℝ) (b : ℝ) : Prop where
  integ : Integrable v volume
  pos : ∀ x, 0 ≤ v x
  mass : (∫ x, v x) = (j:ℝ)
  grad : ∃ du, RealSobolev (whole d) (fun x => Real.sqrt (v x)) du ∧
    (∫ x, gradientSq d du x) ≤ b / alpha d
  finite : volume {x | 0 < v x} ≠ ⊤
  pick : ∃ F : Field d (Space d) j, Competitor (whole d) F ∧
    energy (whole d) F + exchangeDensity d.toNat * volume.real ({x | 0 < v x} \ phase F) ≤ b

variable {v : Space d → ℝ} {b : ℝ}

lemma Cloud.volume_bound (h : Cloud d j v b) :
    exchangeDensity d.toNat * Measure.real (volume : Measure (Space d)) {x | 0 < v x} ≤ b := by
  obtain ⟨F,hf,he⟩ := h.pick
  have ht : (volume : Measure (Space d)) (phase F) ≠ ⊤ := hf.2.1
  have hu := le_measureReal_sdiff (s₁ := {x | 0 < v x}) ht
  have hn : 0 ≤ kinetic (whole d) F := integral_nonneg (kineticDensity_nonneg _)
  dsimp only [energy,whole,measureReal_def] at he hu hn ⊢
  linarith only [he,hn,mul_le_mul_of_nonneg_left hu (exchangeDensity_pos d).le]

def upperPrice (d : Dim) (j : ℕ) :=
  5/(j:ℝ) * ((cost (whole d) j + 1) / alpha d) + (cost (whole d) j + 1)

lemma upperPrice_pos (d : Dim) (j : ℕ) : 0 < upperPrice d j := by
  have ha := alpha_pos d
  have hn := cost_nonnegative (whole d) j
  unfold upperPrice
  positivity

lemma Cloud.orbit (h : Cloud d j v b) (hj : 1 ≤ j) (he : b ≤ cost (whole d) j + 1) :
    ∃ H : Field d (Space d) 1, Competitor (whole d) H ∧ (∀ x, density H x = v x / j) ∧
      phase H = {x | 0 < v x} ∧ energy (whole d) H ≤ upperPrice d j := by
  obtain ⟨du,hu,hg⟩ := h.grad
  have h₁ : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨H,hh,hd,hk⟩ := Pieces.scalar_orbit h₁ h.pos h.mass hu
  have hp : phase H = {x | 0 < v x} := by
    ext x
    exact (show 0 < density H x ↔ 0 < v x by rw [hd,div_pos_iff_of_pos_right h₁])
  refine ⟨H,competitor_iff.mpr ⟨hh,by rw [hp]; exact h.finite⟩,hd,hp,?_⟩
  rw [energy,hp,upperPrice]
  exact add_le_add (hk.trans (mul_le_mul_of_nonneg_left
    (hg.trans (div_le_div_of_nonneg_right he (alpha_pos d).le)) (by positivity)))
    (h.volume_bound.trans he)

theorem cloud_cube (hj : 1 ≤ j) (hw : Fits d j W) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v : Space d → ℝ) (b : ℝ), Cloud d j v b →
      b < cost (whole d) j + η → ∃ p, j - (∫ x in innerCube p W, v x) < ε := by
  have h₁ : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨δ,hδ,ht⟩ := tail_test d 1 (upperPrice_pos d j).le (div_pos hε h₁)
  obtain ⟨η,hη,hη₁,he⟩ := small_excess hj hw hδ
  refine ⟨η,hη,fun v b h hb => ?_⟩
  obtain ⟨G,hG,hg⟩ := h.pick
  obtain ⟨p,hp⟩ := he _ _ hG h.finite (hg.trans_lt hb)
  obtain ⟨H,hh,hd,hA,hE⟩ := h.orbit hj (hb.le.trans (add_le_add le_rfl hη₁))
  have hs := shift_ok hh p
  refine ⟨p,negligible hj hw.1 h.integ h.pos h.mass H hd p
    (ht _ _ (by linarith [hw.1]) hs.1 (hs.2.trans_le hE) ?_)⟩
  rwa [shift_volume,hA]

end Large

end HubbardRegion
