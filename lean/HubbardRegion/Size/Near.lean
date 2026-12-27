-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.BallCover

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

lemma minimum_volume (hb : Bounds d c C) (hj : 1 ≤ j) (hM : 0 ≤ M) :
    ∃ v : ℝ, 0 < v ∧ ∀ F : Field d (Space d) j, Competitor (whole d) F →
      energy (whole d) F ≤ M → v ≤ exchangeDensity d.toNat * volume.real (phase F) := by
  letI : NeZero j := ⟨by omega⟩
  let μ := M+1
  have hp : 0 < μ := by unfold μ; positivity
  have ha := exchangeDensity_pos d
  have hl := pressure_pos d hp
  refine ⟨exchangeDensity d.toNat / pressureCost d μ,by positivity,fun F hf he => ?_⟩
  have ht := pressure hb hf.1.1 hf.1.2.2 hf.2.1 (by rw [hf.1.2.1,sub_self]; exact Matrix.PosSemidef.zero)
    hp
  rw [hf.1.2.1,show (1 : Matrix (Fin j) (Fin j) ℂ).trace.re = j by simp] at ht
  have hk : kinetic (whole d) F ≤ M := le_trans
    (le_add_of_nonneg_right (mul_nonneg ha.le ENNReal.toReal_nonneg)) he
  have hx : μ ≤ μ*j := le_mul_of_one_le_right hp.le (by exact_mod_cast hj)
  have hh : 1 ≤ pressureCost d μ * volume.real (phase F) := by
    unfold pressureCost
    rw [measureReal_def]
    linarith only [ht,hk,hx,show μ = M+1 from rfl]
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hh ha.le]

def CutGap (d : Dim) (j : ℕ) (M g : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ g → ∃ R : ℝ, 0 < R ∧
    ∀ F : Field d (Space d) j, Competitor (whole d) F → energy (whole d) F ≤ M →
    energy (whole d) F < cost (whole d) j + δ/2 →
    ∀ s ≥ R, ∀ y, exchangeDensity d.toNat * localPhase F y (s/2) < δ ∨
      exchangeDensity d.toNat * volume.real (phase F \ Metric.ball y s) < δ

lemma cut_gap (d : Dim) (hj : 1 ≤ j) (M : ℝ) : ∃ g, 0 < g ∧ CutGap d j M g := by
  letI : NeZero j := ⟨by omega⟩
  obtain ⟨g,hg,h⟩ := binary_gap (theorem_1_2 d).2 j
  obtain ⟨L,_,hL⟩ := shell_cut d
  refine ⟨g,hg,fun δ hδ hz => ?_⟩
  let P := slopeCost d (Real.pi/2*L)*j + M
  refine ⟨max 4 (8*P/δ),lt_max_of_lt_left (by norm_num),?_⟩
  intro F hf hm he s hs y
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  have hh := (div_le_iff₀ hδ).mp hs₂
  unfold P at hh
  exact alternative hL hf h hz hs₁ hδ he (by linarith only [hh,hm]) y

lemma phase_center (hb : Bounds d c C) (hj : 1 ≤ j) (hM : 0 ≤ M)
    (h : CutGap d j M g) (hg : 0 < g) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ F : Field d (Space d) j, Competitor (whole d) F →
      energy (whole d) F ≤ M → energy (whole d) F < cost (whole d) j + δ/2 →
      ∃ y, δ ≤ exchangeDensity d.toNat * localPhase F y r := by
  obtain ⟨N,hN⟩ := cover_exists d
  obtain ⟨v,hv,hv'⟩ := minimum_volume hb hj hM
  let δ := min g (v/((N:ℝ)+2))
  have hd : 0 < δ := lt_min hg (by positivity)
  obtain ⟨r,hr,hr'⟩ := h δ hd (min_le_left _ _)
  refine ⟨δ,r,hd,hr,?_⟩
  intro F hf hm he
  let ν := volume.restrict (phase F)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hf.2.1
  have ht : ν.real Set.univ = volume.real (phase F) := by simp [measureReal_def,ν]
  have heq (p s) : localPhase F p s = ν.real (Metric.ball p s) := by
    rw [localPhase,mass_restrict (whole_atlas d),Slab.whole_ball]
    rfl
  simp_rw [heq]
  refine one_center hN ν (exchangeDensity_pos d) hr hd ?_ ?_
  · rw [ht]
    exact ((le_div_iff₀' (by positivity)).mp (min_le_right _ _)).trans (hv' F hf hm)
  intro s hs y
  rw [ht,← heq,← heq,← eq_sub_iff_add_eq.mpr (phase_outside hf y s)]
  exact hr' F hf hm he s hs y

end Size

end HubbardRegion
