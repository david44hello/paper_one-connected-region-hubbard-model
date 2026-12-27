-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Moments
public import HubbardRegion.Trial.Motion

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

variable [PseudoMetricSpace X] {n : X → Direction} {G : Field d X j}

variable (b : Frame n G) (g : Grid D O (pack G) t k)

def power {d : Dim} (f : Fin d.toNat → X → Spinor) (x : X) := ∑ a, ‖f a x‖^2

def along (D : Geometry d X) (O : Set X) (n : X → Direction) (G : Field d X j) (i : Fin j) :=
  ∫ x in O, power (d := d) (parallel n G i) x ∂D.vol

def across (D : Geometry d X) (O : Set X) (n : X → Direction) (G : Field d X j) (i : Fin j) :=
  ∫ x in O, power (d := d) (normalPart n G i) x ∂D.vol

variable [OpensMeasurableSpace X]
namespace Texture
variable [T2Space X] (h : Texture D O n G)
include g h

lemma parts (i : Fin j) :
    IntegrableOn (power (d := d) (parallel n G i)) O D.vol ∧
    IntegrableOn (power (d := d) (normalPart n G i)) O D.vol := by
  have hc₁ : Continuous (power (d := d) (parallel n G i) ∘ D.cover) := by
    simp only [power,Function.comp_def]
    refine continuous_finsetSum Finset.univ fun a _ => Continuous.pow (Continuous.norm ?_) _
    have he : parallel n G i a ∘ D.cover = (G.grad i a ∘ D.cover) -
        (normalPart n G i a ∘ D.cover) := by
      funext z
      simp [normalPart]
    have ht := (h.grad i a).sub (h.vcont i a)
    rw [← he] at ht
    exact ht
  have hc₂ : Continuous (power (d := d) (normalPart n G i) ∘ D.cover) :=
    continuous_finsetSum Finset.univ fun a _ => (h.vcont i a).norm.pow 2
  exact ⟨(mean g h hc₁ fun x hx => by simp [power,parallel,h.outside hx,zero_proj]).1,
    (mean g h hc₂ fun x hx => by simp [power,h.off hx]).1⟩

lemma split_integral (i : Fin j) (c : ℝ) :
    (∫ x in O, ∑ a, (‖parallel n G i a x‖^2 + c * ‖normalPart n G i a x‖^2) ∂D.vol) =
      along D O n G i + c * across D O n G i := by
  obtain ⟨hp,hv⟩ := h.parts g i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  change (∫ x in O, power (d := d) (parallel n G i) x + c *
    power (d := d) (normalPart n G i) x ∂D.vol) = _
  rw [integral_add hp (hv.const_mul c), integral_const_mul]
  rfl

lemma orbitals (i : Fin j) :
    orbitalEnergy D O n G i = along D O n G i + alpha d * across D O n G i :=
  h.split_integral g i (alpha d)

end Texture

lemma perpendicular_square (n : Direction) (hn : ‖n‖ = 1) (x : Spinor) (v : ℝ) :
    ‖x - v • (x - pauliProject n x)‖^2 =
      ‖pauliProject n x‖^2 + (1-v)^2 * ‖x - pauliProject n x‖^2 := by
  let P := projOp n
  have he : P (x - v • (x-P x)) = P x := by
    rw [map_sub,map_smul,map_sub,show P (P x) = P x from Smooth.proj_idem _ hn _,sub_self,
      smul_zero,sub_zero]
  have hq := Pieces.pauli_contract n hn (x - v • (x-P x))
  change ‖P _‖^2 + ‖_ - P _‖^2 = _ at hq
  rw [he,show x - v • (x-P x) - P x = (1-v) • (x-P x) by module,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at hq
  exact hq.symm

end Trial

end HubbardRegion
