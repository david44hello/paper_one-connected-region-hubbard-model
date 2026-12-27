-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Finish

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}
variable [TopologicalSpace X] [OpensMeasurableSpace X] [MeasurableAdd₂ X]
  [D.vol.IsAddRightInvariant] [SFinite D.vol] [SecondCountableTopology (Lp Spinor 2 D.vol)]
  {w : ℕ → Datum X}

theorem of_estimates (hd : Setting D B) (he : ∀ n, ValidData D B (w n))
    (hp : p ∈ Set.Ioc 0 (alpha d)) (ha : Tendsto (fun n => (w n).a) atTop (𝓝 p))
    (hr : Tendsto (fun n => (w n).r) atTop (𝓝 0))
    (hm : Tendsto (fun n => (w n).mass) atTop (𝓝 (j:ℝ)))
    (hb : Tendsto (fun n => (w n).kinetic + exchangeDensity d.toNat * (w n).vol) atTop (𝓝 b)) :
    CompactConclusion D j p b (fun n => (w n).ρ) (fun n => (w n).cells) := by
  obtain ⟨M,hM⟩ := hb.bddAbove_range
  have hv (n) : (w n).vol ∈ Set.Icc 0 (M / exchangeDensity d.toNat) := by
    have h := he n
    unfold ValidData at h
    refine ⟨h.volume,?_⟩
    rw [le_div_iff₀ (exchange_pos d),mul_comm]
    exact (le_add_of_nonneg_left h.kinetic).trans (hM ⟨n,rfl⟩)
  obtain ⟨v,_,k,hk,hv⟩ := isCompact_Icc.tendsto_subseq hv
  let q := b - exchangeDensity d.toNat * v
  have hq : Tendsto (fun n => (w (k n)).kinetic) atTop (𝓝 q) := by
    refine ((hb.comp hk.tendsto_atTop).sub (hv.const_mul (exchangeDensity d.toNat))).congr ?_
    intro n
    simp
  have hh : Sequence D B j (w ∘ k) p v q :=
    ⟨fun _ => he _,hr.comp hk.tendsto_atTop,ha.comp hk.tendsto_atTop,hm.comp hk.tendsto_atTop,
      hv,hq,hp⟩
  obtain ⟨l,u,hl,h⟩ := scalar_limit hd hh
  obtain ⟨r,U,s,H,hr',ho⟩ := select_limit (hh.subseq hl) h
  have hseq := (hh.subseq hl).subseq hr'
  have hlim := h.subseq hr'
  obtain ⟨F,hf,hs,hle⟩ := field_limit hd hseq hlim ho
  exact finish (w := w) ((hk.comp hl).comp hr') hseq hlim hf hs hle
    (by unfold q; ring)

theorem mesh_compact (hd : Setting D B) {V : ℕ → Type} [∀ i, AddCommGroup (V i)]
    {e : ∀ i, Fin d.toNat → V i} {loc : ∀ i, X → V i} {R : ℕ → ℝ}
    {K : ∀ i, Kernel (V i)} (h : ∀ i, Mesh D (R i) (loc i) (e i))
    (hb : ∀ i, occupied (K i) (loc i) ⊆ B) :
    CompactSequence D j V e loc R K := by
  intro a S N p b hk hp ha _ hr hm hq
  let W : ℕ → Datum X := fun n =>
    ⟨2^N n*S n/R n,a n,particleCount (K n),(K n).sites.card/R n^d.toNat,
      R n^2 * differenceForm d (K n) (a n) (N n) (S n) (e n),
      dens d (K n) (R n) (loc n),occupied (K n) (loc n)⟩
  have he (n) : ValidData D B (W n) :=
    mesh_estimate (h n) (hk n).1 ⟨(hk n).2.1.1,(hk n).2.1.2.le⟩
      (hk n).2.2.2 (hk n).2.2.1 (hb n)
  refine of_estimates (w := W) hd he hp ha hr hm ?_
  exact hq.congr fun n => by simp only [scaledFunctional,W,mul_div_assoc]

end Discrete

end HubbardRegion
