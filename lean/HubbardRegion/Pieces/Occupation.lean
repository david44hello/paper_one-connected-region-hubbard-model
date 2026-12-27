-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum
public import HubbardDoping.Body.Slater

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

open HubbardDoping.Body
open scoped ComplexConjugate
namespace Occupation
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}
  {sg : V → V → ℝ} {f : Finset V → ℂ} {φ : Fin j → V → ℂ}

def Slater (sg : V → V → ℝ) (f : Finset V → ℂ) (φ : Fin j → V → ℂ) :=
  ∀ x y, ∑ Y, conj (amp sg f Y x) * amp sg f Y y = ∑ i, conj (φ i x) * φ i y

lemma slater_diag (h : Slater sg f φ) (x : V) :
    (∑ Y, ‖amp sg f Y x‖^2) = ∑ i, ‖φ i x‖^2 := by
  have hh := congrArg Complex.re (h x x)
  simpa only [Complex.conj_mul',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re] using hh

lemma slater_shift (h : Slater sg f φ) (x y : V) (b c : Spinor) :
    (∑ Y, ‖amp sg f Y y • c - amp sg f Y x • b‖^2) =
      ∑ i, ‖φ i y • c - φ i x • b‖^2 := by
  have he := congrArg (fun z => (z * ⟪c,b⟫_ℂ).re) (h y x)
  simp only [Finset.sum_mul,Complex.re_sum,mul_assoc] at he
  simp only [norm_sub_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,norm_smul,mul_pow,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    slater_diag h,RCLike.re_to_complex]
  have hh (p q : ℂ) : p * (conj q * ⟪c,b⟫_ℂ) = conj q * (p * ⟪c,b⟫_ℂ) := mul_left_comm _ _ _
  simp only [hh,he]

lemma slater_near (h : Slater sg f φ) (x y : V) (b c : Spinor) (hb : ‖b‖ = 1) :
    (∑ Y : Finset V, if y ∈ Y then ‖amp sg f Y x‖^2 else 0) ≤
      ∑ i, ‖φ i y • c - φ i x • b‖^2 := by
  rw [← slater_shift h]
  exact Finset.sum_le_sum fun Y _ => by
    by_cases hy : y ∈ Y
    · have hz : amp sg f Y y = 0 := by simp [amp,hy]
      simp [hy,hz,norm_smul,hb]
    rw [ite_eq_right hy]
    exact sq_nonneg _

end Occupation
end Pieces
end HubbardRegion
