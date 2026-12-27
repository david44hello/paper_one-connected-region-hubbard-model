-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Flatten
public import HubbardRegion.Mixture.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture Orbital Discrete
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {ε : ℝ}


def excess (d : Dim) (E ε C r : ℝ) :=
  ((1+ε)^2-1)*E + (1+ε)^2*r + (1+ε)*ε + penalty d C ε*r

lemma choose_budget (d : Dim) (k : ℕ) (E : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ tol k ∧ excess d E ε C r ≤ tol k := by
  have ht := tol_pos k
  have h1 : Continuous (fun e : ℝ => ((1+e)^2-1)*E + (1+e)*e) := by fun_prop
  have h0 : ((1+(0:ℝ))^2-1)*E + (1+0)*0 < tol k := by simpa using ht
  have he := ((h1.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)).eventually_lt_const h0
  obtain ⟨e,he0,he1⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨e,he0,fun C => ?_⟩
  have h2 : Continuous (excess d E e C) := by unfold excess; fun_prop
  have h3 : excess d E e C 0 < tol k := by simpa [excess] using he1
  obtain ⟨r,hr,hr1,hr2⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds ht).and ((h2.tendsto 0).eventually_lt_const h3)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))).exists
  exact ⟨r,hr,hr1.le,hr2.le⟩

lemma volume_nonneg (d : Dim) (s : Sample) (Ω : Finset (Sites d s)) :
    0 ≤ volumeCharge d s Ω :=
  div_nonneg (mul_nonneg (exchange_pos _).le (Nat.cast_nonneg _)) (pow_nonneg (s.R_pos d).le _)

variable {c : Cut d (s.R d) k} {r C E : ℝ} (p : Result d j s ρ r)
  (q : ∀ i, Refine d j s (p.state i) c ε)

lemma expense (he : 0 < ε) (hc : 0 < C) (hs : s.R d ^ 2 ≤ C * (c.step:ℝ)^2)
    (hE : scaledState d j s ρ ≤ E) :
    mean (prob p q) (fun i => scaledFunctional d (sampleKernel p q i) c.coeff (s.R d)
        c.blocks c.step (fun i => Pi.single i 1)) ≤
      scaledState d j s ρ + excess d E ε C r := by
  have hp := prob_weights p q
  refine (hp.mono fun i => (selected p q i).cut (domain p q i) he hs).trans ?_
  rw [mean_add,mean_add,mean_scale,mean_scale,sample_charge]
  have h1 := mul_le_mul_of_nonneg_left (sample_cost p q) (by positivity : 0 ≤ 1+ε)
  have h2 := mul_le_mul_of_nonneg_left (sample_loss p q)
    (show 0 ≤ penalty d C ε by unfold penalty; positivity)
  have h3 := mul_le_mul_of_nonneg_left p.expense (sq_nonneg (1+ε))
  have h4 : 0 ≤ (1+ε)^2-1 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left (p.hp.le_mean fun i => volume_nonneg d s (p.cells i)) h4
  change (1+ε) * _ + penalty d C ε * mean (prob p q) (fun i =>
    j - particleCount (sampleKernel p q i)) + _ ≤ _
  unfold excess
  linarith only [h1,h2,h3,h5,mul_le_mul_of_nonneg_left hE h4]

def samples (he : 0 < ε) (hc : 0 < C) (hs : s.R d ^ 2 ≤ C * (c.step:ℝ)^2)
    (hE : scaledState d j s ρ ≤ E) (hr : r ≤ tol k) (hb : excess d E ε C r ≤ tol k) :
    Slice d j (Sites d s) (fun i => Pi.single i 1) (s.R d) (scaledState d j s ρ) k where
  cut := c
  count := Fintype.card (Index p q)
  mass := prob p q
  weights := prob_weights p q
  kernel := sampleKernel p q
  admissible i := (selected p q i).norm.kernel (selected p q i).unit _
  loss _ := 0
  nonneg _ := le_rfl
  trace i := (selected p q i).norm.particle_le (selected p q i).unit _
  short := (sample_loss p q).trans hr
  expense := by
    rw [(prob_weights p q).const,add_zero]
    exact (expense p q he hc hs hE).trans (add_le_add le_rfl hb)

end Readout

end HubbardRegion
