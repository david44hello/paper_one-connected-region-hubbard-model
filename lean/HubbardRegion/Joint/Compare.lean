-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Test
public import HubbardRegion.Joint.Counting

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {b m : ℕ} {w : Fin m → ℝ} {σ : Fin m → Operators d s} {Ω : Fin m → Finset (Sites d s)}
  {δ e : ℝ}

def gap (d : Dim) (s : Sample) (ρ : Operators d s) (w : Fin m → ℝ)
    (Ω : Fin m → Finset (Sites d s)) (b : ℕ) (e : ℝ) :=
  exchangeDensity d.toNat * ((torusSites d s.L:ℝ) - mean w (fun i => ((Ω i).card:ℝ))) -
    stateExpect (exchangeOp (torusGraph d.toNat s.L)) ρ + allowance d s b e

def values (d : Dim) (s : Sample) (ρ : Operators d s)
    (w : Fin m → ℝ) (σ : Fin m → Operators d s) (Ω : Fin m → Finset (Sites d s))
    (g : C(Torus d l,ℝ)) (X : Finset (Sites d s)) :=
  mixedTest s g ρ X - ∑ z, val s g z * target d s w σ Ω X z

structure Reading (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s)
    {m : ℕ} (w : Fin m → ℝ) (σ : Fin m → Operators d s) (Ω : Fin m → Finset (Sites d s))
    (b : ℕ) (e : ℝ) : Prop where
  state : Projected d j s ρ
  projs : ∀ i, Projected d j s (σ i)
  weights : Weights w
  law : ∀ X, holeSetProb ρ X = mean w (fun i => holeSetProb (σ i) X)
  pos : 1 ≤ b
  fit : b ≤ s.L
  tol : e ∈ Set.Icc (0:ℝ) 1
  caps : Caps b e ρ w σ Ω

variable (h : Reading d j s ρ w σ Ω b e)
include h

lemma Reading.compare (g : C(Torus d l,ℝ)) (hd : 0 ≤ δ)
    (ho : ∀ x y, torCell b x = torCell b y → |val s g x - val s g y| ≤ δ) :
    (∑ X, |values d s ρ w σ Ω g X|) ≤ ‖g‖ * gap d s ρ w Ω b e + δ*envelope d s := by
  have hv (X : Finset (Sites d s)) := stats h.state h.pos h.fit X
  have ht (X : Finset (Sites d s)) :
      |values d s ρ w σ Ω g X| ≤ ‖g‖ * ((∑ z, target d s w σ Ω X z) -
        subtotal (d := d) (s := s) ρ X + allowance d s b e * holeSetProb ρ X) +
        δ * (envelope d s * holeSetProb ρ X) := by
    have hh := test_abs (c := torCell b) (p := target d s w σ Ω X)
      (hv X).1 (norm_nonneg g) hd (fun x => by simpa [val] using g.norm_coe_le_norm (embed (d := d) (s := s) l x)) ho (h.caps X) (hv X).2
        (mul_nonneg h.tol.1 (prob_pos h.state X)) (target_upper h.state h.projs h.weights h.law h.tol.2 Ω X)
    rw [site_count] at hh
    refine hh.trans_eq ?_
    unfold allowance subtotal
    ring
  refine (Finset.sum_le_sum fun X _ => ht X).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,prob_total h.state,
    mul_one,mul_one,count_out h.projs h.weights,bond_mass]
  rfl

lemma Reading.nonneg : 0 ≤ gap d s ρ w Ω b e := by
  have hh := h.compare (l := (⟨1,one_pos⟩ : Period)) 1 (le_refl 0) (by simp [val])
  have hu : 0 ≤ gap d s ρ w Ω b e :=
    by simpa using (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans hh
  exact hu

end Joint

end HubbardRegion
