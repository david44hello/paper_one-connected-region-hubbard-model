-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Projection
public import HubbardRegion.Gram.Sobolev

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

variable [MeasurableSpace X] {D : Geometry d X} {F : Field d X j}

lemma corrected_h1 (h : SobolevTuple D F) (A : Matrix (Fin j) (Fin j) ℂ) :
    SobolevTuple D (corrected A F) := fun k => h1_mix h (fun i => A i k)

lemma corrected_rank (h : RankOne D F) (A : Matrix (Fin j) (Fin j) ℂ) :
    RankOne D (corrected A F) := by
  filter_upwards [h] with x hx
  obtain ⟨w, hw⟩ := hx
  exact ⟨w, corrected_line A (F := F) (x := x) hw⟩

lemma pairing {f g : X → Spinor} {μ : Measure X} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

lemma corrected_gram (h : SobolevTuple D F) (A : Matrix (Fin j) (Fin j) ℂ) :
    gram D (corrected A F) = Aᴴ * gram D F * A := by
  ext i k
  change (∫ x, ⟪mix A (fun r => F.value r x) i, mix A (fun r => F.value r x) k⟫_ℂ ∂D.vol) = _
  have hs (r : Fin j) : Integrable
      (fun x => conj (A r i) * ⟪F.value r x, mix A (fun b => F.value b x) k⟫_ℂ) D.vol :=
    (pairing (h r).1 ((corrected_h1 h A) k).1).const_mul _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hexpand (x : X) :
      ⟪mix A (fun r => F.value r x) i, mix A (fun r => F.value r x) k⟫_ℂ =
      ∑ r, conj (A r i) * ⟪F.value r x, mix A (fun b => F.value b x) k⟫_ℂ := by
    simp only [mix, sum_inner, inner_smul_left]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun r _ => hs r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, Matrix.conjTranspose_apply, Matrix.mul_apply]
  congr 1
  simp only [mix, inner_sum, inner_smul_right]
  rw [integral_finsetSum _ (fun b _ => (pairing (h r).1 (h b).1).const_mul (A b k))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

end Ortho

end HubbardRegion
