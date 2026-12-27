-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Scales
public import HubbardRegion.Passage

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
open Discrete
variable {ι : ℕ → Type} {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample}
  {R a : ℕ → ℝ} {N s : ℕ → ℕ} {b : ℝ}

open Pieces
attribute [local instance] points_borel law_borel
variable {K : ∀ n, ι n → Kernel (Sites d (t n))}
  {z : ∀ n, ι n → Law d l j} {S : ∀ n, ι n → C(Torus d l,ℝ) → ℝ}
  {L p E : ∀ n, ι n → ℝ} {ρ : ∀ n, Operators d (t n)}

def Readings (K : ∀ n, ι n → Kernel (Sites d (t n)))
    (S : ∀ n, ι n → C(Torus d l,ℝ) → ℝ) (L : ∀ n, ι n → ℝ) :=
  ∀ g : C(Torus d l,ℝ), ∃ (C : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ n i, |S n i g - predicted (s := t n) l (K n i) g| ≤ C * L n i + e n

structure Paths (j : ℕ) (z : ∀ n, ι n → Law d l j)
    (S : ∀ n, ι n → C(Torus d l,ℝ) → ℝ) (E : ∀ n, ι n → ℝ) (c : ℝ) : Prop where
  good : ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (P : Law d l j), StrictMono k →
      Tendsto (fun n => z (k n) (i n)) atTop (𝓝 P) →
      Tendsto (fun n => E (k n) (i n)) atTop (𝓝 c) →
      Component P ∧ ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ g : C(Torus d l, ℝ),
        Tendsto (fun n => S (k (r n)) (i (r n)) g) atTop (𝓝 (complement g P))

lemma Paths.supported (hp : Paths j z S E b) : ∀ P ∈ peakSet z E b, Component P := by
  rintro P ⟨k,i,hk,hi,he⟩
  exact (hp.good k i P hk hi he).1

lemma Paths.continuous (hp : Paths j z S E b) (g : C(Torus d l,ℝ)) :
    Compatible z E (fun n i => S n i g) b (complement g) := by
  intro k i P hk hi he
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨a,_,ha⟩ := strictMono_subseq_of_tendsto_atTop hr
  obtain ⟨_,v,_,hv⟩ := hp.good (k ∘ (r ∘ a)) (fun n => i (r (a n))) P
    (hk.comp ha) (hi.comp ha.tendsto_atTop) (he.comp ha.tendsto_atTop)
  exact ⟨a ∘ v,hv g⟩

theorem paths (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val))
    (hs : Scales d (fun n => (t n).L/l.val) a N s)
    (hk : ∀ n i, AdmissibleKernel (K n i)) (hm : ∀ n i, Marginal (s := t n) (K n i) (z n i))
    (hcost : ∀ n i, 0 ≤ torCost d t l a N s K n i)
    (hl : ∀ n i, 0 ≤ L n i) (hread : Readings K S L)
    (he : Charge E (torCost d t l a N s K) (missing j K) L) :
    Paths j z S E (cost (periodic d l) j) := by
  constructor
  intro k i P hk' hp hb
  have hf := torus_floor (j := j) ht hs hk
  have hm' := he.trace k i _ hk' hb
  obtain ⟨hq,hz⟩ := he.equal hcost hl hf i hk' hb
  have hc := torus_compact ht hs hk hk' i hm' hq
  have hL : Tendsto (fun n => (t n).L) atTop atTop :=
    tendsto_atTop.mpr (side_eventually_large ht)
  obtain ⟨hP,r,hr,hg⟩ := identify (t := t ∘ k) (K' := fun n => K (k n) (i n))
    (P' := fun n => z (k n) (i n)) hj (hL.comp hk'.tendsto_atTop) (fun n => hk _ _)
    (fun n => hm _ _) (missing_limit hm') hp hc
  refine ⟨hP,r,hr,fun g => ?_⟩
  obtain ⟨C,e,hlim,ha⟩ := hread g
  have hle := (hz.const_mul C).add (hlim.comp hk'.tendsto_atTop)
  rw [mul_zero,add_zero] at hle
  exact return_limit (a := fun n => S (k n) (i n) g)
    (q := fun n => predicted (s := t (k n)) l (K (k n) (i n)) g) hr
    (tendsto_difference hle (Eventually.of_forall fun n => ha _ _)) (hg g)

variable [∀ n, Fintype (ι n)]

theorem bounds_and_law (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val))
    (hρ : ∀ n, Projected d j (t n) (ρ n))
    (hs : Scales d (fun n => (t n).L/l.val) a N s)
    (hk : ∀ n i, AdmissibleKernel (K n i)) (hm : ∀ n i, Marginal (s := t n) (K n i) (z n i))
    (hread : Readings K S L) (hr : Represents t ρ p z S)
    (hb : Brackets p (torCost d t l a N s K) (missing j K) L b) :
    cost (periodic d l) j ≤ b ∧ (b = cost (periodic d l) j → RegionLimit d j l t ρ) := by
  have hf := torus_floor (j := j) ht hs hk
  refine ⟨hb.lower hf,fun he => ?_⟩
  subst b
  obtain ⟨E,hE,hc⟩ := charge hb
  have hp := paths hj ht hs hk hm hb.cost hb.loss hread hc
  exact region_limit hρ hE (hc.lower hb.cost hf) hr hp.supported hp.continuous

end Mixture

end HubbardRegion
