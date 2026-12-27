-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Extract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

variable {χ : Space d → ℝ} {ν : Space d} {β : ℝ}

def half (ν : Space d) := Metric.ball (0 : Space d) 1 ∩ {x | ⟪x,ν⟫_ℝ < 0}

lemma half_open (ν : Space d) : IsOpen (half ν) :=
  Metric.isOpen_ball.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)

lemma half_convex (ν : Space d) : Convex ℝ (half ν) := by
  apply (convex_ball (0 : Space d) 1).inter
  intro x hx y hy a b ha hb hab
  change ⟪x,ν⟫_ℝ < 0 at hx
  change ⟪y,ν⟫_ℝ < 0 at hy
  change ⟪a • x + b • y,ν⟫_ℝ < 0
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hy
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.le)

lemma half_slope (hβ : 0 < β) {x : Space d} (hx : x ∈ half ν) : 0 < slope ν β x :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos hβ) hx.2

lemma half_modulus {x : Space d} (hx : x ∈ half ν) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (β : ℝ) : ramp χ ν β x = slope ν β x := by
  have hn : ⟪x,ν⟫_ℝ < 0 := hx.2
  rw [ramp,hχ x hx.1,one_mul,negativePart,max_eq_left (neg_pos.mpr hn).le,slope,mul_neg,neg_mul]

lemma half_grad {x : Space d} (hx : x ∈ half ν) (hχ : ∀ x ∈ unitBall d, χ x = 1)
    (β : ℝ) (k : Fin d.toNat) : rampGrad χ ν β k x = -β * ν k := by
  have he : χ =ᶠ[𝓝 x] fun _ => 1 :=
    (Metric.isOpen_ball.eventually_mem hx.1).mono hχ
  simp [rampGrad,show ⟪x,ν⟫_ℝ < 0 from hx.2,partialχ,he.fderiv_eq,he.eq_of_nhds]

def normalize (ν : Space d) (β : ℝ) (f : Space d → Spinor) (x : Space d) :=
  (slope ν β x)⁻¹ • f x

variable {G : Field d (Space d) j}

lemma RadialProfile.on_half (h : RadialProfile χ ν β G)
    (hχ : ∀ x ∈ unitBall d, χ x = 1) (hβ : 0 < β) :
    ∀ᵐ x ∂volume, x ∈ half ν → magnitude G x = slope ν β x ∧
      ∀ i k, G.grad i k x = ((-β * ν k) / slope ν β x) • G.value i x := by
  filter_upwards [h.modulus,h.derivative] with x he hd hx
  have hm := half_modulus hx hχ β
  refine ⟨he.symm.trans hm,fun i k => ?_⟩
  rw [hd ((half_slope hβ hx).trans_eq hm.symm),hm,half_grad hx hχ]

end Contact

end HubbardRegion
