-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Raw
public import HubbardRegion.Cubature.Duality

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

lemma bond_smul (a t : ℝ) (sg : Sites d s → Sites d s → ℝ) (f : Finset (Sites d s) → ℂ)
    (χ : Sites d s → Spinor) (Y : Finset (Sites d s)) (x y : Sites d s) :
    bond (s := s) (d := d) a sg (t • f) χ Y x y =
      t^2 * bond (s := s) (d := d) a sg f χ Y x y := by
  have he (x : Sites d s) :
      amp sg (t • f) Y x • χ x = t • (amp sg f Y x • χ x) := by
    rw [amp,amp]
    by_cases hx : x ∈ Y
    · simp [hx]
    rw [ite_eq_right hx,ite_eq_right hx,Pi.smul_apply,smul_comm _ t,smul_assoc]
  simp only [bond,he,← smul_sub,edge,endpoint_smul]
  ring

lemma raw_smul (c : Cut d (s.R d) k) (t : ℝ) (sg : Sites d s → Sites d s → ℝ)
    (f : Finset (Sites d s) → ℂ) (χ : Sites d s → Spinor) :
    raw (s := s) c sg (t • f) χ = t^2 * raw (s := s) c sg f χ := by
  simp only [raw,blockAverage,bond_smul,← Finset.mul_sum,mul_div_assoc]
  ring

end Cubature

end HubbardRegion
