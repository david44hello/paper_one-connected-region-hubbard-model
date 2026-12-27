-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Mixture

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

open HubbardDoping HubbardDoping.Spin HubbardCoexistence.Phys
variable {F : SpinState d s}

lemma hole_mass (hF : SpinNormal d j s F) (hs : IsSignRule sg) :
    holeSum sg F = j := by
  let σ : SignRule (Sites d s) := ⟨sg,hs.1,hs.2⟩
  unfold holeSum
  rw [Finset.sum_comm]
  have he (x) : ∑ Y, sqn (amp sg F Y x) = ∑ X, if x ∈ X then sqn (F X) else 0 := by
    change ∑ Y, sqn (amp σ.sgn F Y x) = _
    simp only [sqn_amp]
    exact sum_insert_flip x fun X => sqn (F X)
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ X, (j:ℝ) * sqn (F X) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hx : X.card = j
      · rw [← Finset.sum_filter]
        simp [hx]
      simp [hF.holes _ hx,sqn]
    _ = _ := by rw [← Finset.mul_sum,hF.unit,mul_one]

lemma kin_nonneg (sg : Sites d s → Sites d s → ℝ) (F : SpinState d s) :
    0 ≤ kinSum sg F := by
  unfold kinSum sqn
  positivity

lemma test_labels (hF : SpinNormal d j s F) (cell : Sites d s → Sites d s)
    {c : Cut d (s.R d) k} {B : ℝ} (U : (Sites d s → HubbardDoping.Spin.Label (Sites d s)) → ℝ)
    (hu : Integrable U (allMeasure _ _)) (hb : (∫ ξ, U ξ ∂allMeasure _ _) ≤ B)
    (h : ∀ ξ, ∃ χ, (∀ x, ‖χ x‖ = 1) ∧
      raw (s := s) c sg (fun X => ampl cell X ξ (F X)) χ ≤ U ξ) :
    Bound d j s c sg (fun X => sqn (F X)) B := by
  refine of_integral (fun ξ X => ampl cell X ξ (F X)) U
    (fun X => (integral_ampl cell X (F X) (hF.dummy X)).1)
    (fun X => (integral_ampl cell X (F X) (hF.dummy X)).2) hu hb (Eventually.of_forall ?_)
  intro ξ
  refine ⟨fun X hx => ?_,h ξ⟩
  simp [ampl,hF.holes X hx]

end Cubature

end HubbardRegion
