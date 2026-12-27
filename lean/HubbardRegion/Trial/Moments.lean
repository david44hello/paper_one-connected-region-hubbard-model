-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Sample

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

open scoped ComplexConjugate
variable [OpensMeasurableSpace X]

variable (h : Texture D O n G)

include h in
lemma mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : Continuous (f ∘ D.cover)) (hz : ∀ x ∉ pack G, f x = 0) :
    IntegrableOn f O D.vol ∧ Tendsto
      (fun m => ((k m)^d.toNat)⁻¹ • ∑ z, f (g.point m z)) atTop
      (𝓝 (∫ x in O, f x ∂D.vol)) :=
  g.quadrature (w := 0) (F := fun _ x _ => f x) h.smooth.1.measurableSet h.smooth.2.1
    (fun _ hx => hf.continuousAt.tendsto.comp hx) (fun _ _ _ he _ => hz _ he)

namespace Frame

lemma point_entry (m : ℕ) (i l : Fin j) (z : Sites d (t m)) :
    conj ((b.sample g).φ m i z) * (b.sample g).φ m l z =
      ((k m)^d.toNat)⁻¹ • ⟪G.value i (g.point m z),G.value l (g.point m z)⟫_ℂ := by
  have he := congrArg₂ (fun x y : Spinor => ⟪x,y⟫_ℂ) (b.scaled g m i z) (b.scaled g m l z)
  dsimp only [Profile.scaled] at he
  rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,Directions.unit,
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ (G.value i _),
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ (G.value l _),inner_smul_real_left,
    inner_smul_real_right,smul_smul,← sq,weight_square d (g.pos m)] at he
  simpa using he

include h

lemma gram_limit : Tendsto (b.sample g).err atTop (𝓝 0) := by
  suffices hh : Tendsto (fun m => massMatrix ((b.sample g).φ m)) atTop (𝓝 1) by
    simpa only [sub_self,norm_zero] using! (hh.sub_const 1).norm
  rw [← h.smooth.2.2.2.2.1]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
  let f := fun x => ⟪G.value i x,G.value l x⟫_ℂ
  have hc : Continuous (f ∘ D.cover) := (h.value i).continuous.inner (𝕜 := ℂ) (h.value l).continuous
  have hz (x) (hx : x ∉ pack G) : f x = 0 := by simp [f,vanish hx]
  have ht := (mean g h hc hz).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hz x fun hy => hx (h.subset hy))] at ht
  refine ht.congr fun m => ?_
  rw [entry_mass,Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ => (b.point_entry g m i l z).symm

lemma mass_limit (i : Fin j) : ∃ r, Tendsto ((b.sample g).mass i) atTop (𝓝 r) := by
  let f := fun x => ‖G.value i x‖^2
  have hc : Continuous (f ∘ D.cover) := (h.value i).continuous.norm.pow 2
  have hz (x) (hx : x ∉ pack G) : f x = 0 := by simp [f,vanish hx]
  refine ⟨_,(mean g h hc hz).2.congr fun m => ?_⟩
  simp only [Data.mass,b.point_mass,smul_eq_mul,Finset.mul_sum,f]

end Frame

end Trial

end HubbardRegion
