-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Upper
public import HubbardRegion.Pieces.ProductState

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

open Pieces.ProductState

def up : Spinor := EuclideanSpace.single 0 (1:ℂ)
lemma up_norm : ‖up‖ = 1 := by simp [up]
lemma up_one : up 1 = 0 := by simp [up]

def conjugate (v : Spinor) : Spinor := WithLp.toLp 2 (fun i => conj (v i))

lemma norm_conj (v : Spinor) : ‖conjugate v‖ = ‖v‖ := by
  simp [conjugate,EuclideanSpace.norm_eq]

lemma prod_conj (u v : Spinor) : ⟪conjugate u,conjugate v⟫_ℂ = ⟪v,u⟫_ℂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,conjugate,dotProduct,mul_comm]

def assigned (U : Finset V → V → Spinor) (X : Finset V) (z : V) :=
  if z ∈ X then up else conjugate (U X z)

lemma assigned_unit {U : Finset V → V → Spinor} (hu : ∀ X z, ‖U X z‖ = 1)
    (X : Finset V) (z : V) : ‖assigned U X z‖ = 1 := by
  unfold assigned
  split
  · exact up_norm
  rw [norm_conj,hu]

def trialSpin (F : Finset V → ℂ) (U : Finset V → V → Spinor) (X : Finset V) (σ : Cfg V) :=
  F X * tensor (assigned U X) σ

lemma trial_dummy (F : Finset V → ℂ) (U : Finset V → V → Spinor) (X : Finset V) :
    Dummy X (trialSpin F U X) := by
  rintro σ ⟨x,hx,hσ⟩
  have he : σ x = 1 := by omega
  unfold trialSpin tensor
  rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [assigned,hx,he,up_one]),mul_zero]

lemma dressed_norm {U : Finset V → V → Spinor} (hu : ∀ X z, ‖U X z‖ = 1)
    (F : Finset V → ℂ) (X : Finset V) : sqn (trialSpin F U X) = ‖F X‖^2 := by
  simp only [sqn,trialSpin,norm_mul,mul_pow,← Finset.mul_sum]
  exact (congrArg (‖F X‖^2 * ·) (norm_tensor (assigned_unit hu X))).trans (mul_one _)

lemma dressed_amp (sg : V → V → ℝ) (F : Finset V → ℂ) (U : Finset V → V → Spinor)
    (Y : Finset V) (x : V) (σ : Cfg V) :
    amp sg (trialSpin F U) Y x σ =
      amp sg F Y x * tensor (assigned U (insert x Y)) σ := by
  by_cases hx : x ∈ Y <;> simp [amp,hx,trialSpin,mul_assoc]

variable {d : Dim} {s : Sample}

lemma dressed_normal {F : Finset (Sites d s) → ℂ}
    {U : Finset (Sites d s) → Sites d s → Spinor} (hu : ∀ X z, ‖U X z‖ = 1)
    (hf : ∀ X, X.card ≠ j → F X = 0) (hn : ∑ X, ‖F X‖^2 = 1) :
    Cubature.SpinNormal d j s (trialSpin F U) := by
  refine ⟨trial_dummy _ _,fun X hx => ?_,?_⟩
  · funext σ
    simp [trialSpin,hf X hx]
  simpa only [dressed_norm hu] using hn

lemma hop_value (sg : V → V → ℝ) (F : Finset V → ℂ) {U : Finset V → V → Spinor}
    (hu : ∀ X z, ‖U X z‖ = 1) (Y : Finset V) (x y : V) :
    sqn (fun σ => amp sg (trialSpin F U) Y y σ -
      amp sg (trialSpin F U) Y x (swapCfg x y σ)) =
    ‖amp sg F Y x‖^2 + ‖amp sg F Y y‖^2 -
      2 * (conj (amp sg F Y y) * amp sg F Y x *
        ∏ z, ⟪assigned U (insert y Y) z, assigned U (insert x Y) (Equiv.swap x y z)⟫_ℂ).re := by
  simp only [dressed_amp]
  exact phase_hop (assigned_unit hu _) (assigned_unit hu _) _ _ _ _

end Trial

end HubbardRegion
