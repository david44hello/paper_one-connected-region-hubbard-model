-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Threshold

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

def LargeCluster (d : Dim) (j : ℕ) (W : ℝ) : Prop :=
  ∀ (t : ℕ → Sample) (ρ : ∀ n, Operators d (t n)), Scaling d t atTop →
    (∀ n, Projected d j (t n) (ρ n)) →
    Tendsto (fun n => scaledState d j (t n) (ρ n)) atTop (𝓝 (cost (whole d) j)) →
    ∀ ζ > 0, ∃ n, 1-ζ ≤ clusterProbability d (t n) (2*W*(t n).R d) (ρ n)

lemma projected_from_large (hC : 0 < C) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hh : LargeCluster d j (spanScale d C j)) (ζ : ℝ) (hz : 0 < ζ) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ProjectedSize d (4*C) j ζ B ε := by
  by_contra! hbad
  have hn (n : ℕ) : ∃ (s : Sample) (ρ : Operators d s),
      (n:ℝ) ≤ s.R d ∧ spanScale d C j ≤ s.ratio d ∧ j ≤ torusSites d s.L ∧
      IsNearTJGround d s.L s.U j (Mixture.tol n / s.R d ^ 2) ρ ∧
      clusterProbability d s (2*spanScale d C j*s.R d) ρ < 1-ζ := by
    have hb := hbad ((n:ℝ)+1) (Mixture.tol n) (by positivity) (Mixture.tol_pos n)
    unfold ProjectedSize at hb
    push Not at hb
    obtain ⟨s,hr,hl,hN,ρ,hρ,hb⟩ := hb
    have hm : spanScale d (4*C) j = 4 * spanScale d C j := by unfold spanScale; ring
    rw [hm] at hl hb
    refine ⟨s,ρ,(lt_add_one _).le.trans hr,?_,hN,hρ,?_⟩
    · apply (le_div_iff₀ (s.R_pos d)).mpr
      exact (mul_le_mul_of_nonneg_right (by linarith [span_pos (d := d) hC hj] :
        spanScale d C j ≤ 4 * spanScale d C j) (s.R_pos d).le).trans hl
    rwa [show 2*spanScale d C j*s.R d = 4*spanScale d C j*s.R d/2 by ring]
  choose t σ hr hl hN hσ hb using hn
  have ht := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  have hp (n) : Projected d j (t n) (σ n) :=
    ⟨hN n,(hσ n).1,(hσ n).2.1,(hσ n).2.2.1⟩
  have he : Tendsto (fun n => scaledState d j (t n) (σ n) - (t n).scaledY d j) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr
      (near_energy_sandwich (s := t n) (hσ n)).1) (fun n => ?_) Mixture.tol_zero
    have hx := (near_energy_sandwich (s := t n) (hσ n)).2
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 ((t n).R_pos d).ne')] at hx
    exact sub_le_iff_le_add'.mpr hx
  have hs' : Scaling d t atTop := ⟨ht,escape hC hs hj hz ht hl hp he hb⟩
  obtain ⟨n,hn⟩ := hh t σ hs' hp (near_limit hj ((theorem_1_1 d j hj).1.2) hs' hσ) ζ hz
  exact (hb n).not_ge hn

theorem from_size_and_large (hC : 0 < C) (hs : ContinuumSize d C)
    (hh : ∀ j : ℕ, 1 ≤ j → LargeCluster d j (spanScale d C j)) : SizeTheorem d :=
  size_of_continuum_projected _ (by positivity) (enlarge hs (show C ≤ 4*C by linarith))
    fun j hj => projected_from_large hC hs hj (hh j hj)

end Size

end HubbardRegion
