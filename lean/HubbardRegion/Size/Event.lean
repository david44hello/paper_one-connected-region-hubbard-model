-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Interval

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

lemma expectation_controls (hj : 1 ≤ j) (hw : 0 < W)
    (h : Projected d j s ρ) (hr : Trial.rate l s ≤ 2*s.R d) :
    W/4 * (1 - clusterProbability d s (2 * W * s.R d) ρ) ≤
      stateExpect (positionOp s (spread (d := d) (l := l) (j := j) W)) ρ := by
  classical
  rw [Joint.position_exact h,Readout.hole_sum (d := d) (s := s)]
  have hcard : Fintype.card (Sites d s) = torusSites d s.L := by
    simp [Sites, Site, torusSites]
  have hs : LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (Fintype.card (Sites d s) - j) := by
    rw [hcard]; exact h.2.2.2
  unfold clusterProbability
  rw [← sum_basisProb_eq_one h.2.2.1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hz : basisProb ρ S = 0
  · simp [hz]
  have hv : NoDouble S ∧ S.card = Fintype.card (Sites d s) - j := by
    by_contra! hbad
    exact hz (basisProb_eq_zero_of_not_mem_range hs
      (by by_cases hnd : NoDouble S
          · exact Or.inr (hbad hnd)
          · exact Or.inl hnd))
  have he : (emptySites S).card = j := by
    have hc := card_emptySites_of_noDouble hv.1
    have := hv.2
    have hjn := h.1
    omega
  split
  · rw [sub_self,mul_zero,testValue,dite_eq_left he]
    exact mul_nonneg (spread_nonneg _ _) (basisProb_nonneg h.2.1 _)
  rename_i hbad
  rw [sub_zero]
  refine mul_le_mul_of_nonneg_right (le_of_not_gt fun hh => hbad ⟨hv.1,?_⟩) (basisProb_nonneg h.2.1 _)
  exact small_configuration hj hw he hh hr

lemma spread_equilibrium (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) {p : Law d l j} (hp : Component p) :
    testMean (spread (spanScale d C j)) p = 0 := by
  obtain ⟨F,hf,he⟩ := hp.2.2.2.2
  exact support_spread hp (he ▸ (((hs j hj).2 l hl).2 F hf).1)

lemma contradiction (hC : 0 < C) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) {ζ : ℝ} (hz : 0 < ζ)
    {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)}
    (ht : Scaling d t (𝓝 l.val)) (hσ : ∀ n, Projected d j (t n) (σ n))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 (cost (periodic d l) j)))
    (hbad : ∀ n, clusterProbability d (t n) (2 * spanScale d C j * (t n).R d) (σ n) < 1-ζ) :
    False := by
  let W := spanScale d C j
  have hw : 0 < W := span_pos hC hj
  obtain ⟨_,k,m,hk,hm,h⟩ := ((proposition_5_2 d j hj).2 l t σ _ ht hσ hb).2 rfl
  obtain ⟨_,hlim,_⟩ := h (spread W) (symmetric_spread W)
  rw [integral_eq_zero_of_ae (hm.mono fun p hp => spread_equilibrium hs hj hl hp)] at hlim
  have ht' := (ht.2.div_const l.val).comp hk.tendsto_atTop
  rw [div_self l.property.ne'] at ht'
  obtain ⟨n,hn,hv⟩ := ((ht'.eventually_lt_const (by norm_num : (1:ℝ) < 2)).and
    (hlim.eventually_lt_const (show 0 < W/4*ζ by positivity))).exists
  have hr : Trial.rate l (t (k n)) ≤ 2*(t (k n)).R d := by
    apply (div_le_iff₀ ((t (k n)).R_pos d)).mp
    rw [Trial.rate,div_right_comm]
    exact hn.le
  have hh := expectation_controls hj hw (hσ (k n)) hr
  exact hv.not_ge (le_trans (mul_le_mul_of_nonneg_left
    (show ζ ≤ 1-clusterProbability d (t (k n)) (2*W*(t (k n)).R d) (σ (k n)) by
      linarith only [hbad (k n)]) (by positivity)) hh)

end Size

end HubbardRegion
