-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Scale
public import HubbardRegion.Cubature.Comparison

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open MeasureTheory

variable {C D δ K R η : ℝ} {j : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def bill (C δ R : ℝ) (X Y Z M : Ω → ℝ) (ξ : Ω) :=
  R^2 * ((1+C*δ)*X ξ + C*δ*(Y ξ + (R⁻¹)^2*M ξ) + Z ξ)

lemma integrated {X Y Z M : Ω → ℝ}
    (hc : 1 ≤ C) (hd : 1 ≤ D) (hδ : 0 < δ) (hr : 0 < R) (hk : 0 ≤ K)
    (he : total C D δ ≤ η) (he' : total C D δ * j ≤ η)
    (iX : Integrable X μ) (iY : Integrable Y μ) (iZ : Integrable Z μ) (iM : Integrable M μ)
    (hx : (∫ ξ, X ξ ∂μ) ≤ (1+D*δ)*K + D*δ*(R⁻¹)^2*j)
    (hy : δ*(∫ ξ, Y ξ ∂μ) ≤ D*δ*(K+(R⁻¹)^2*j))
    (hz : (∫ ξ, Z ξ ∂μ) ≤ D*δ*(K+(R⁻¹)^2*j))
    (hm : (∫ ξ, M ξ ∂μ) = j) :
    Integrable (bill C δ R X Y Z M) μ ∧
    (∫ ξ, bill C δ R X Y Z M ξ ∂μ) ≤ (1+η)*(R^2*K)+η := by
  have h1 := iX.const_mul (1+C*δ)
  have h2 := iM.const_mul ((R⁻¹)^2)
  have h3 : Integrable (fun ξ => C*δ*(Y ξ + (R⁻¹)^2*M ξ)) μ :=
    (iY.add h2).const_mul (C*δ)
  have h4 : Integrable (fun ξ => (1+C*δ)*X ξ + C*δ*(Y ξ + (R⁻¹)^2*M ξ)) μ := h1.add h3
  refine ⟨((h1.add h3).add iZ).const_mul _,?_⟩
  unfold bill
  rw [integral_const_mul, integral_add h4 iZ, integral_add h1 h3, integral_const_mul,
    integral_const_mul, integral_add iY h2,integral_const_mul,hm]
  exact absorb hc hd hδ hr hk he he' hx hy hz

end Cubature

end HubbardRegion
