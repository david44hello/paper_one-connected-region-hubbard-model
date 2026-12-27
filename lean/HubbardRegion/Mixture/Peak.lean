-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Probability
public import HubbardRegion.Pieces.GoodGraph

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

open Pieces
variable {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
  {z : ∀ n, ι n → X}

def Compatible {ι : ℕ → Type} (z : ∀ n, ι n → X) (E y : ∀ n, ι n → ℝ) (b : ℝ)
    (F : X → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (x : X), StrictMono k →
    Tendsto (fun n => z (k n) (i n)) atTop (𝓝 x) →
    Tendsto (fun n => E (k n) (i n)) atTop (𝓝 b) →
    Tendsto (fun n => y (k n) (i n)) atTop (𝓝 (F x))

lemma peak_nonempty (h : Budget p E b) (hl : Lower E b) (z : ∀ n, ι n → X) :
    (peakSet z E b).Nonempty := by
  obtain ⟨i,_,hi⟩ := h.minima
  obtain ⟨x,k,hk,ht⟩ := CompactSpace.tendsto_subseq fun n => z n (i n)
  exact ⟨x,k,fun n => i (k n),hk,ht,(energy_close h hl i hi).comp hk.tendsto_atTop⟩

theorem peak_zero (h : Budget p E b) (hl : Lower E b) {M : ℝ} (hb : ∀ n i, |y n i| ≤ M)
    (hy : Compatible z E y b (fun _ => 0)) :
    Tendsto (fun n => mean (p n) (y n)) atTop (𝓝 0) := by
  refine h.concentrates hl hb fun i hi => ?_
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨l,_,hl'⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨x,r,hr,ht⟩ := CompactSpace.tendsto_subseq (fun n => z (k (l n)) (i (k (l n))))
  exact ⟨l ∘ r,hy _ (fun n => i _) x (hl'.comp hr) ht (hi.comp (hl'.comp hr).tendsto_atTop)⟩

variable [MeasurableSpace X] [BorelSpace X] {m : ProbabilityMeasure X} {k : ℕ → ℕ}

def WeakMixture (p : ∀ n, ι n → ℝ) (z : ∀ n, ι n → X) (k : ℕ → ℕ)
    (m : ProbabilityMeasure X) : Prop :=
  ∀ G : C(X,ℝ), Tendsto (fun n => mean (p (k n)) (fun i => G (z (k n) i)))
    atTop (𝓝 (∫ x, G x ∂(m : Measure X)))

lemma WeakMixture.carried (hm : WeakMixture p z k m) (hk : StrictMono k)
    (h : Budget p E b) (hl : Lower E b) :
    ∀ᵐ x ∂(m : Measure X), x ∈ peakSet z E b := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let A := peakSet z E b
  let G : C(X,ℝ) := ⟨fun x => Metric.infDist x A, Metric.continuous_infDist_pt A⟩
  have hc : Compatible z E (fun n i => G (z n i)) b (fun _ => 0) := by
    intro r i x hr hx he
    have hz : G x = 0 := Metric.infDist_zero_of_mem (s := A) ⟨r,i,hr,hx,he⟩
    exact hz ▸ ((G.continuous.tendsto x).comp hx)
  have hb (n i) : |G (z n i)| ≤ ‖G‖ := G.norm_coe_le_norm _
  have ht := peak_zero h hl hb hc
  have hz : (∫ x, G x ∂(m : Measure X)) = 0 :=
    tendsto_nhds_unique (hm G) (ht.comp hk.tendsto_atTop)
  have hi : Integrable G (m : Measure X) := G.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hn (x) : 0 ≤ G x := Metric.infDist_nonneg
  have hh := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hi).mp hz
  filter_upwards [hh] with x hx
  exact ((peak_closed z E b).mem_iff_infDist_zero (peak_nonempty h hl z)).mpr hx

theorem WeakMixture.pass (hm : WeakMixture p z k m) (hk : StrictMono k)
    (h : Budget p E b) (hl : Lower E b) {M : ℝ} (hb : ∀ n i, |y n i| ≤ M)
    {F : X → ℝ} (hy : Compatible z E y b F) :
    Integrable F (m : Measure X) ∧
    Tendsto (fun n => mean (p (k n)) (y (k n))) atTop (𝓝 (∫ x, F x ∂(m : Measure X))) := by
  obtain ⟨G,hG⟩ := peak_extend z E y b F hy
  have he : G =ᵐ[(m : Measure X)] F := (hm.carried hk h hl).mono hG
  have hi : Integrable G (m : Measure X) := G.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let r := fun n i => y n i - G (z n i)
  have hr : Compatible z E r b (fun _ => 0) := by
    intro l i x hl' hx he'
    have ht := (hy l i x hl' hx he').sub ((G.continuous.tendsto x).comp hx)
    rw [hG x ⟨l,i,hl',hx,he'⟩,sub_self] at ht
    exact ht
  have hbound (n i) : |r n i| ≤ M + ‖G‖ :=
    (abs_sub _ _).trans (add_le_add (hb n i) (G.norm_coe_le_norm _))
  have ht := ((peak_zero h hl hbound hr).comp hk.tendsto_atTop).add (hm G)
  rw [zero_add,integral_congr_ae he] at ht
  refine ⟨hi.congr he,ht.congr fun n => ?_⟩
  simp only [Function.comp_apply,r,mean_sub,sub_add_cancel]

end Mixture

end HubbardRegion
