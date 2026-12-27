-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Readings

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Mixture
open Discrete Pieces HubbardSurface
attribute [local instance] points_borel law_borel

def tol (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma tol_pos (n) : 0 < tol n := by unfold tol; positivity
lemma tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Cut (d : Dim) (R : ℝ) (k : ℕ) where
  coeff : ℝ
  blocks : ℕ
  step : ℕ
  valid : coeff ∈ Set.Ioo 0 (alpha d) ∧ 1 ≤ step ∧ 1 ≤ blocks
  close : alpha d - coeff ≤ tol k
  least : k ≤ step
  diameter : 2^blocks * (step:ℝ) / R ≤ tol k

lemma cut_scales {d : Dim} {R : ℕ → ℝ} (hp : ∀ n, 0 < R n)
    (h : ∀ n, Cut d (R n) n) :
    Scales d R (fun n => (h n).coeff) (fun n => (h n).blocks) (fun n => (h n).step) := by
  refine ⟨fun n => (h n).valid,?_,tendsto_atTop_mono (fun n => (h n).least) tendsto_id,?_⟩
  · have hl := tendsto_const_nhds (x := alpha d) |>.sub tol_zero
    rw [sub_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => by dsimp; linarith only [(h n).close]) (fun n => (h n).valid.1.2.le)
  exact squeeze_zero (fun n => by have := hp n; positivity) (fun n => (h n).diameter) tol_zero

structure Slice (d : Dim) (j : ℕ) (V : Type) [AddCommGroup V]
    (e : Fin d.toNat → V) (R b : ℝ) (k : ℕ) where
  cut : Cut d R k
  count : ℕ
  mass : Fin count → ℝ
  weights : Weights mass
  kernel : Fin count → Kernel V
  admissible : ∀ i, AdmissibleKernel (kernel i)
  loss : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ loss i
  trace : ∀ i, particleCount (kernel i) ≤ j
  short : mean mass (fun i => j - particleCount (kernel i)) ≤ tol k
  expense : mean mass (fun i => scaledFunctional d (kernel i) cut.coeff R cut.blocks cut.step e) +
    mean mass loss ≤ b + tol k

def Oscillation {X : Type} [PseudoMetricSpace X] (g : C(X,ℝ)) (r δ : ℝ) :=
  ∀ x y, dist x y ≤ r → |g x - g y| ≤ δ

structure PeriodicSlice (d : Dim) (j : ℕ) (l : Period) (s : Sample) (σ : Operators d s)
    (C : ℝ) (k : ℕ) where
  data : Slice d j (Sites d s) (fun a => Pi.single a 1) (s.L/l.val) (scaledState d j s σ) k
  law : Fin data.count → Law d l j
  spin : Fin data.count → C(Torus d l,ℝ) → ℝ
  marginal : ∀ i, Marginal (s := s) (data.kernel i) (law i)
  bounded : ∀ i g, |spin i g| ≤ C * ‖g‖
  compare : ∀ i g, |spin i g - predicted (s := s) l (data.kernel i) g| ≤
    C * ‖g‖ * (data.loss i + tol k)
  holes : ∀ G : C(Points d l j,ℝ), symmetricTest G →
    |stateExpect (positionOp s G) σ - mean data.mass (fun i => testMean G (law i))| ≤ tol k * ‖G‖
  joint : ∀ G : C(Points d l j,ℝ), symmetricTest G →
    ∀ g : C(Torus d l,ℝ), ∀ δ : ℝ, 0 ≤ δ → Oscillation g (tol k) δ →
    |stateExpect (jointOp s G g) σ - mean data.mass (fun i => testMean G (law i) * spin i g)| ≤
      C * ‖G‖ * (tol k * ‖g‖ + δ)

structure BoxSlice (d : Dim) (j : ℕ) (M : ℝ) (s : Sample) (σ : Operators d s) (k : ℕ) where
  data : Slice d j (Lattice d) (fun a => Pi.single a 1) (s.R d) (scaledState d j s σ) k
  confine : ∀ i, ∀ x ∈ (data.kernel i).sites, ∀ a, (x a : ℝ) ∈ Set.Icc 0 (4*M*s.R d)

end Mixture

end HubbardRegion
