-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Peak
public import HubbardRegion.Mixture.Borel
public import HubbardRegion.States
public import HubbardRegion.Transfer.Complete

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

open Pieces HubbardCoexistence.Phys
attribute [local instance] points_borel law_borel
variable {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample} {ρ : ∀ n, Operators d (t n)}
  {z : ∀ n, ι n → Law d l j} {S : ∀ n, ι n → C(Torus d l, ℝ) → ℝ}

lemma prob_zero {s : Sample} {σ : Operators d s} (h : Projected d j s σ) :
    doubleProbability (d := d) (s := s) σ = 0 := by
  have he : projectionOp (Sites d s) * σ = σ := by
    apply LinearMap.ext
    intro x
    exact projectionOp_eq_self (show σ x ∈ projectedSpace (Sites d s) from
      (h.2.2.2 (LinearMap.mem_range_self σ x)).1)
  simp [doubleProbability,stateExpect,sub_mul,he]

lemma test_cont (G : C(Points d l j, ℝ)) : Continuous (testMean G) := test_continuous G

lemma test_bound (G : C(Points d l j, ℝ)) (P : Law d l j) : |testMean G P| ≤ ‖G‖ := by
  rw [← Real.norm_eq_abs,testMean]
  simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure (Points d l j)))
    (f := fun x => G x) (Eventually.of_forall fun x => G.norm_coe_le_norm x)

structure Represents (t : ℕ → Sample) (ρ : ∀ n, Operators d (t n)) (p : ∀ n, ι n → ℝ)
    (z : ∀ n, ι n → Law d l j) (S : ∀ n, ι n → C(Torus d l, ℝ) → ℝ) : Prop where
  bounded : ∀ g, ∃ M, ∀ n i, |S n i g| ≤ M
  holes : ∀ G : C(Points d l j, ℝ), symmetricTest G →
    Tendsto (fun n => stateExpect (positionOp (t n) G) (ρ n) -
      mean (p n) (fun i => testMean G (z n i))) atTop (𝓝 0)
  joint : ∀ G : C(Points d l j, ℝ), symmetricTest G → ∀ g : C(Torus d l, ℝ),
    Tendsto (fun n => stateExpect (jointOp (t n) G g) (ρ n) -
      mean (p n) (fun i => testMean G (z n i) * S n i g)) atTop (𝓝 0)

def complement (g : C(Torus d l, ℝ)) (P : Law d l j) :=
  exchangeDensity d.toNat * ∫ x in (region P)ᶜ, g x ∂(periodic d l).vol

lemma return_limit {a q : ℕ → ℝ} {k : ℕ → ℕ} (hk : StrictMono k)
    (he : Tendsto (fun n => a n - q n) atTop (𝓝 0))
    (hh : Tendsto (fun n => q (k n)) atTop (𝓝 b)) :
    Tendsto (fun n => a (k n)) atTop (𝓝 b) := by
  simpa [Function.comp_def] using (he.comp hk.tendsto_atTop).add hh

theorem region_limit (hproj : ∀ n, Projected d j (t n) (ρ n))
    (h : Budget p E b) (hl : Lower E b) (ht : Represents t ρ p z S)
    (hc : ∀ P ∈ peakSet z E b, Component P)
    (hs : ∀ g, Compatible z E (fun n i => S n i g) b (complement g)) :
    RegionLimit d j l t ρ := by
  obtain ⟨k,m,hk,hμ⟩ := mixture_subseq h.weights z
  have hm : WeakMixture p z k m := hμ
  refine ⟨?_,k,m,hk,(hm.carried hk h hl).mono hc,fun G hG => ?_⟩
  · simp only [fun n => prob_zero (hproj n)]
    exact tendsto_const_nhds
  let F : C(Law d l j,ℝ) := ⟨_,test_cont G⟩
  refine ⟨(test_cont G).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    return_limit hk (ht.holes G hG) (hμ F),fun g => ?_⟩
  obtain ⟨M,hM⟩ := ht.bounded g
  have hh : Compatible z E (fun n i => testMean G (z n i) * S n i g) b (spinMean G g) :=
    fun r i x hr hx he => (((test_cont G).tendsto x).comp hx).mul (hs g r i x hr hx he)
  have hb (n i) : |testMean G (z n i) * S n i g| ≤ ‖G‖ * M := by
    rw [abs_mul]
    exact mul_le_mul (test_bound G _) (hM n i) (abs_nonneg _) (norm_nonneg _)
  obtain ⟨hi,ht'⟩ := hm.pass hk h hl hb hh
  exact ⟨hi,return_limit hk (ht.joint G hG g) ht'⟩

end Mixture

end HubbardRegion
