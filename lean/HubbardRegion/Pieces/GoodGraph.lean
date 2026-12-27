-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

def peakSet {X : Type} [TopologicalSpace X] {ι : ℕ → Type} (z : ∀ n, ι n → X)
    (E : ∀ n, ι n → ℝ) (b : ℝ) : Set X :=
  {x | ∃ (k : ℕ → ℕ) (i : ∀ n, ι (k n)), StrictMono k ∧
    Tendsto (fun n => z (k n) (i n)) atTop (𝓝 x) ∧
    Tendsto (fun n => E (k n) (i n)) atTop (𝓝 b)}


private theorem diagonal_peak {X : Type} [MetricSpace X] {ι : ℕ → Type}
    (z : ∀ n, ι n → X) (E y : ∀ n, ι n → ℝ) (b : ℝ)
    (F : X → ℝ) (h : ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (x : X), StrictMono k →
      Tendsto (fun n => z (k n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => E (k n) (i n)) atTop (𝓝 b) →
      Tendsto (fun n => y (k n) (i n)) atTop (𝓝 (F x)))
    {u : ℕ → X} {x : X} (hu : ∀ n, u n ∈ peakSet z E b) (hx : Tendsto u atTop (𝓝 x)) :
    x ∈ peakSet z E b ∧ ∃ k : ℕ → ℕ, Tendsto (fun n => F (u (k n))) atTop (𝓝 (F x)) := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ∃ (k : ℕ) (i : ι k), n ≤ k ∧ dist (u n) (z k i) ≤ r n ∧
      dist (E k i) b ≤ r n ∧ dist (y k i) (F (u n)) ≤ r n := by
    obtain ⟨k,i,hk,hz,he⟩ := hu n
    have hp : 0 < r n := by unfold r; positivity
    have hy := h k i (u n) hk hz he
    obtain ⟨m,hm,hm₁,hm₂,hm₃⟩ := ((hk.tendsto_atTop.eventually (eventually_ge_atTop n)).and
      ((Metric.tendsto_nhds.mp hz _ hp).and ((Metric.tendsto_nhds.mp he _ hp).and
      (Metric.tendsto_nhds.mp hy _ hp)))).exists
    exact ⟨k m,i m,hm,by rw [dist_comm]; exact hm₁.le,hm₂.le,hm₃.le⟩
  choose k i h₀ h₁ h₂ h₃ using he
  obtain ⟨a,ha,hk⟩ := strictMono_subseq_of_id_le h₀
  have hz := hx.congr_dist (f₂ := fun n => z (k n) (i n)) (squeeze_zero
    (fun n => dist_nonneg) h₁ hr)
  have hE : Tendsto (fun n => E (k n) (i n)) atTop (𝓝 b) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) h₂ hr)
  have hs := hz.comp ha.tendsto_atTop
  have ht := hE.comp ha.tendsto_atTop
  have hy := h _ (fun n => i (a n)) _ hk hs ht
  refine ⟨⟨k ∘ a,fun n => i (a n),hk,hs,ht⟩,a,hy.congr_dist ?_⟩
  exact (squeeze_zero (fun n => dist_nonneg) h₃ hr).comp ha.tendsto_atTop

theorem peak_closed {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {ι : ℕ → Type} (z : ∀ n, ι n → X) (E : ∀ n, ι n → ℝ) (b : ℝ) :
    IsClosed (peakSet z E b) := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  apply isSeqClosed_iff_isClosed.mp
  intro u x hu hx
  exact (diagonal_peak z E (fun _ _ => 0) b (fun _ => 0)
    (fun _ _ _ _ _ _ => tendsto_const_nhds) hu hx).1


theorem peak_extend {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {ι : ℕ → Type} (z : ∀ n, ι n → X) (E y : ∀ n, ι n → ℝ) (b : ℝ)
    (F : X → ℝ) (h : ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (x : X), StrictMono k →
      Tendsto (fun n => z (k n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => E (k n) (i n)) atTop (𝓝 b) →
      Tendsto (fun n => y (k n) (i n)) atTop (𝓝 (F x))) :
    ∃ G : C(X,ℝ), ∀ x ∈ peakSet z E b, G x = F x := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hc : Continuous (fun x : peakSet z E b => F x) := by
    apply continuous_iff_seqContinuous.mpr
    intro u x hx
    apply tendsto_of_subseq_tendsto
    intro r hr
    have hh : Tendsto (fun n => (u (r n)).val) atTop (𝓝 x.val) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hx).comp hr
    exact (diagonal_peak z E y b F h (fun n => (u (r n)).property) hh).2
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (peak_closed z E b) ⟨_,hc⟩
  exact ⟨G,fun x hx => congrArg (fun f : C(peakSet z E b,ℝ) => f ⟨x,hx⟩) hG⟩

end Pieces

end HubbardRegion
