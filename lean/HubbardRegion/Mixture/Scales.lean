-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Component
public import HubbardRegion.Mixture.Charges
public import HubbardRegion.TorusLower

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
open Discrete
variable {ι : ℕ → Type} {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample}
  {R a : ℕ → ℝ} {N s : ℕ → ℕ} {b : ℝ}

structure Scales (d : Dim) (R a : ℕ → ℝ) (N s : ℕ → ℕ) : Prop where
  valid : ∀ n, a n ∈ Set.Ioo 0 (alpha d) ∧ 1 ≤ s n ∧ 1 ≤ N n
  coefficient : Tendsto a atTop (𝓝 (alpha d))
  least : Tendsto s atTop atTop
  diameter : Tendsto (fun n => (2:ℝ)^N n*s n/R n) atTop (𝓝 0)

lemma Scales.subseq {k : ℕ → ℕ} (h : Scales d R a N s) (hk : StrictMono k) :
    Scales d (R ∘ k) (a ∘ k) (N ∘ k) (s ∘ k) :=
  ⟨fun n => h.valid (k n),h.coefficient.comp hk.tendsto_atTop,h.least.comp hk.tendsto_atTop,
    h.diameter.comp hk.tendsto_atTop⟩

lemma missing_limit {v : ℕ → ℝ} (h : Tendsto (fun n => (j:ℝ) - v n) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 (j:ℝ)) := by simpa using h.const_sub (j:ℝ)

lemma compact_lower {X : Type} [MeasurableSpace X] {D : Geometry d X} {f : ℕ → X → ℝ}
    {A : ℕ → Set X} (h : CompactConclusion D j (alpha d) b f A) : cost D j ≤ b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  simpa [div_self (alpha_pos d).ne'] using hc

def torCost (d : Dim) (t : ℕ → Sample) (l : Period) (a : ℕ → ℝ) (N s : ℕ → ℕ)
    (K : ∀ n, ι n → Kernel (Sites d (t n))) (n : ℕ) (i : ι n) :=
  scaledFunctional d (K n i) (a n) ((t n).L / l.val) (N n) (s n) (fun k => Pi.single k 1)

def missing (j : ℕ) {V : ℕ → Type} (K : ∀ n, ι n → Kernel (V n)) (n : ℕ) (i : ι n) :=
  (j:ℝ) - particleCount (K n i)

variable {K : ∀ n, ι n → Kernel (Sites d (t n))}

lemma torus_compact (ht : Scaling d t (𝓝 l.val)) (hs : Scales d (fun n => (t n).L/l.val) a N s)
    (hv : ∀ n i, AdmissibleKernel (K n i)) {k : ℕ → ℕ} (hk : StrictMono k)
    (i : ∀ n, ι (k n)) (hm : Tendsto (fun n => missing j K (k n) (i n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => torCost d t l a N s K (k n) (i n)) atTop (𝓝 b)) :
    CompactConclusion (periodic d l) j (alpha d) b
      (fun n => pdf (d := d) (s := t (k n)) l (K (k n) (i n)))
      (fun n => sitesRegion (d := d) (s := t (k n)) l (K (k n) (i n))) := by
  have he := hs.subseq hk
  exact (lemma_5_1 d j).2 l (t ∘ k) ⟨ht.1.comp hk.tendsto_atTop,ht.2.comp hk.tendsto_atTop⟩
    (fun n => K (k n) (i n)) (a ∘ k) (s ∘ k) (N ∘ k) _ _
    (fun n => ⟨hv _ _,he.valid n⟩) ⟨alpha_pos d,le_rfl⟩ he.coefficient he.least he.diameter
    (missing_limit (v := fun n => particleCount (K (k n) (i n))) hm) hb

theorem torus_floor (ht : Scaling d t (𝓝 l.val)) (hs : Scales d (fun n => (t n).L/l.val) a N s)
    (hv : ∀ n i, AdmissibleKernel (K n i)) :
    CostFloor (torCost d t l a N s K) (missing j K) (cost (periodic d l) j) :=
  fun _ i _ hk hm hb => compact_lower (torus_compact ht hs hv hk i hm hb)

def latCost (d : Dim) (R a : ℕ → ℝ) (N s : ℕ → ℕ)
    (K : ∀ n, ι n → Kernel (Lattice d)) (n : ℕ) (i : ι n) :=
  scaledFunctional d (K n i) (a n) (R n) (N n) (s n) (fun k => Pi.single k 1)

theorem lattice_floor (hs : Scales d R a N s) (hp : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) {K : ∀ n, ι n → Kernel (Lattice d)}
    (hv : ∀ n i, AdmissibleKernel (K n i)) {M : ℝ} (hM : 1 ≤ M)
    (hz : ∀ n i, ∀ x ∈ (K n i).sites, ∀ a, (x a : ℝ) ∈ Set.Icc 0 (M * R n)) :
    CostFloor (latCost d R a N s K) (missing j K) (cost (whole d) j) := by
  intro k i c hk hm hb
  have he := hs.subseq hk
  exact compact_lower ((lemma_5_1 d j).1 M (R ∘ k) (fun n => K (k n) (i n))
    hM (fun n => hp _) (hr.comp hk.tendsto_atTop) (fun n => hz _ _)
    (a ∘ k) (s ∘ k) (N ∘ k) _ _
    (fun n => ⟨hv _ _,he.valid n⟩) ⟨alpha_pos d,le_rfl⟩ he.coefficient he.least he.diameter
    (missing_limit (v := fun n => particleCount (K (k n) (i n))) hm) hb)

end Mixture

end HubbardRegion
