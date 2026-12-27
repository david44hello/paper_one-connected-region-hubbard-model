-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Test

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

variable {c : Cut d (s.R d) k} {ρ : Operators d s} {ε : ℝ}

def Test (d : Dim) (j : ℕ) (s : Sample) (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ)
    (g : Finset (Sites d s) → ℝ) (p : ℝ) : Prop :=
  ∀ (f : Finset (Sites d s) → ℂ) (χ : Sites d s → Spinor),
    (∀ X, X.card ≠ j → f X = 0) → (∀ x, ‖χ x‖ = 1) →
    (∑ X, g X * ‖f X‖^2) ≤ p * raw (s := s) c sg f χ

def Bound (d : Dim) (j : ℕ) (s : Sample) (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ)
    (P : Finset (Sites d s) → ℝ) (B : ℝ) : Prop :=
  ∀ (g : Finset (Sites d s) → ℝ) (p : ℝ), 0 ≤ p → Test d j s c sg g p →
    (∑ X, g X * P X) ≤ p * B

lemma Bound.hull {P : Finset (Sites d s) → ℝ} {B : ℝ}
    (h : Bound d j s c sg P B) (hp : ∑ X, P X = 1) :
    ∃ b ≤ B, (P,b) ∈ convexHull ℝ (record (s := s) c sg '' classSet d s j) := by
  refine duality (compact_records c sg j) fun g p v h0 hg => ?_
  have ht : Test d j s c sg (fun X => v-g X) p := by
    intro f χ hf hχ
    have hu := test_raw hf hχ hg
    simp only [evaluation,record] at hu
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith only [hu]
  have hb := h _ _ h0 ht
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one] at hb
  unfold evaluation
  dsimp
  linarith only [hb]


theorem Bound.refinement
    (h : Bound d j s c sg (holeSetProb ρ) ((1+ε) * scaledK d j s ρ + ε))
    (hs : IsSignRule sg) (hρ : Projected d j s ρ) :
    Nonempty (Refine d j s ρ c ε) := by
  have hsum : (∑ X, holeSetProb ρ X) = 1 := by
    simpa only [one_mul,sum_basisProb_eq_one hρ.2.2.1] using hole_sum (d := d) (s := s) ρ (fun _ => 1)
  obtain ⟨b,hb,he⟩ := h.hull hsum
  obtain ⟨ι,hi,w,z,hw,hw1,hz,hv⟩ := mem_convexHull_iff_exists_fintype.mp he
  choose u hu hu' using hz
  let e := (Fintype.equivFin ι).symm
  let labels : ι → Readout.Label d j s := fun i =>
    ⟨sg,(u i).1,(u i).2,⟨hs.1,hs.2,(hu i).1,(hu i).2.1⟩,(hu i).2.2⟩
  have hs' : ∑ i, w i • record c sg (u i) = (holeSetProb ρ,b) := by
    simp only [hu']
    exact hv
  refine ⟨⟨_,w ∘ e,⟨fun i => hw _,(Equiv.sum_comp e w).trans hw1⟩,labels ∘ e,?_,?_⟩⟩
  · intro X
    refine Eq.trans ?_ (Equiv.sum_comp e (fun i => w i * ‖(u i).1 X‖^2)).symm
    simpa only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,record]
      using (congrArg (fun v => v.1 X) hs').symm
  refine le_trans (le_of_eq ?_) hb
  refine Eq.trans (Equiv.sum_comp e (fun i => w i * (labels i).cost c)) ?_
  have hu'' (i) : (labels i).cost c = raw (s := s) c sg (u i).1 (u i).2 :=
    (value c (labels i)).symm
  simp only [hu'']
  simpa only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,record] using congrArg Prod.snd hs'

end Cubature

end HubbardRegion
