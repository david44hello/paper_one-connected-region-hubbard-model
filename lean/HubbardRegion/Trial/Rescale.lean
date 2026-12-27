-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Clean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

namespace Profile
variable (p : Profile d) (M δ : ℝ) (j : ℕ)

def adjusted (h mass move osc perp : ℝ) :=
  let c := p.costBound M
  let b := (j:ℝ)*c
  (1+δ)^2*move +
    4*(1+δ)*(1+δ⁻¹) * (d.toNat * (2*(mass*h^2*b^4 + j*(c^2 * osc)))) +
    ((1+δ)*(p.S * perp) + d.toNat * (p.gradientPenalty M δ * osc) +
      d.toNat * (mass * (1+δ⁻¹)*(8*p.core.card*b^2)^2*h^2))

lemma rescale (u : Directions d (Sites d s)) (φ : Sites d s → ℂ) {K : ℝ} (hK : 0 < K) :
    K^2 * p.boundCost (wrap d s.L) u M δ K⁻¹ j φ =
      p.adjusted M δ j K⁻¹ (∑ x, ‖φ x‖^2) (K^2*p.movingCost (wrap d s.L) u K⁻¹ φ)
        (p.oscillation (wrap d s.L) (scaled u φ)) (∑ x, ∑ a, ‖normal u φ a x‖^2) := by
  unfold boundCost adjusted Rotation.remainder vari
  dsimp only
  field_simp

lemma adjusted_limit {mass move osc perp : ℕ → ℝ} {A B C : ℝ}
    (hk : Tendsto k atTop atTop)
    (hm : Tendsto mass atTop (𝓝 A)) (hv : Tendsto move atTop (𝓝 B))
    (ho : Tendsto osc atTop (𝓝 0)) (hp : Tendsto perp atTop (𝓝 C)) :
    Tendsto (fun n => p.adjusted M δ j (k n)⁻¹ (mass n) (move n) (osc n) (perp n))
      atTop (𝓝 ((1+δ)^2*B + (1+δ)*(p.S*C))) := by
  have hh : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := hk.inv_tendsto_atTop
  suffices h : Tendsto (fun n => p.adjusted M δ j (k n)⁻¹ (mass n) (move n) (osc n) (perp n))
      atTop (𝓝 (p.adjusted M δ j 0 A B 0 C)) by simpa [adjusted] using h
  unfold adjusted
  dsimp only
  repeat' first | assumption | exact tendsto_const_nhds | apply Tendsto.add |
    apply Tendsto.mul | apply Tendsto.pow

end Profile

end Trial

end HubbardRegion
