-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Event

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

variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {ζ : ℝ}

lemma enlarge {B : ℝ} (h : ContinuumSize d C) (hB : C ≤ B) :
    ContinuumSize d B := by
  intro j hj
  have he : spanScale d C j ≤ spanScale d B j :=
    mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hv (v) (hh : VolumeEstimate d C j v) : VolumeEstimate d B j v :=
    ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  constructor
  · intro F hf
    obtain ⟨⟨p,hp⟩,hs⟩ := (h j hj).1 F hf
    exact ⟨⟨p,fun x hx a => (hp x hx a).trans (by gcongr)⟩,hv _ hs⟩
  intro l hl
  obtain ⟨ha,hh⟩ := (h j hj).2 l (he.trans hl)
  refine ⟨ha,fun F hf => ?_⟩
  obtain ⟨⟨p,hp⟩,hs⟩ := hh F hf
  exact ⟨⟨p,fun x hx a => (hp x hx a).trans (by gcongr)⟩,hv _ hs⟩

lemma near_limit (hj : 1 ≤ j) {L : Filter ℝ} {a : ℝ}
    (h : EnergyLimit d j L a) (ht : Scaling d t L)
    (hn : ∀ n, IsNearTJGround d (t n).L (t n).U j (Mixture.tol n / (t n).R d ^ 2) (σ n)) :
    Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 a) := by
  have he := (h t ht).2
  have hu := he.add Mixture.tol_zero
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le he hu
    (fun n => (near_energy_sandwich (s := t n) (hn n)).1) fun n => ?_
  have hh := (near_energy_sandwich (s := t n) (hn n)).2
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 ((t n).R_pos d).ne')] at hh
  exact hh

lemma escape (hC : 0 < C) (hs : ContinuumSize d C) (hj : 1 ≤ j) (hz : 0 < ζ)
    (ht : Tendsto (fun i => (t i).R d) atTop atTop)
    (hl : ∀ i, spanScale d C j ≤ (t i).ratio d)
    (hσ : ∀ n, Projected d j (t n) (σ n))
    (he : Tendsto (fun n => scaledState d j (t n) (σ n) - (t n).scaledY d j) atTop (𝓝 0))
    (hbad : ∀ n, clusterProbability d (t n) (2 * spanScale d C j * (t n).R d) (σ n) < 1-ζ) :
    Tendsto (fun n => (t n).ratio d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  by_contra h
  have hn : ∃ᶠ n in atTop, (t n).ratio d < B := by
    exact fun hh => h (hh.mono fun _ hx => le_of_not_gt hx)
  obtain ⟨u,hu,hb⟩ := extraction_of_frequently_atTop hn
  obtain ⟨a,ha,v,hv,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (t (u n)).ratio d) (fun n => ⟨hl _,(hb n).le⟩)
  let l : Period := ⟨a,(span_pos hC hj).trans_le ha.1⟩
  have hk := (hu.comp hv).tendsto_atTop
  have hscale : Scaling d (t ∘ u ∘ v) (𝓝 l.val) := ⟨ht.comp hk,hlim⟩
  have hE := (((theorem_1_1 d j hj).2 l).2 _ hscale).2
  have hb' := (he.comp hk).add hE
  simp only [Function.comp_def,sub_add_cancel,zero_add] at hb'
  exact contradiction hC hs hj ha.1 hz hscale (σ := fun n => σ (u (v n)))
    (fun _ => hσ _) hb' (fun n => hbad _)

end Size

end HubbardRegion
