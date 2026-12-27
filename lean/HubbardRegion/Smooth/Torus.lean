-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Partial
public import HubbardRegion.Smooth.Classical

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces
variable {d : Dim} {l : Period} {j : ℕ}


def approxSpin {f : Torus d l → Spinor} (hf : MemLp f 2 (periodic d l).vol)
    (s : Modes d) (y : Torus d l) : Spinor :=
  WithLp.toLp 2 (fun i => partialSum (memLp_piLp_iff.mp hf i) s y)

lemma approxSpin_smooth {f : Torus d l → Spinor} (hf : MemLp f 2 (periodic d l).vol)
    (s : Modes d) : ContDiff ℝ ∞ (approxSpin hf s ∘ (periodic d l).cover) :=
  (contDiff_piLp 2).mpr (fun i => partial_smooth (memLp_piLp_iff.mp hf i) s)

lemma approxSpin_grad {f : Torus d l → Spinor} {g : Fin d.toNat → Torus d l → Spinor}
    (h : H1 (periodic d l) f g) (s : Modes d) (x : Space d) (a : Fin d.toNat) :
    approxSpin (h.2 a).1 s ((periodic d l).cover x) =
      fderiv ℝ (approxSpin h.1 s ∘ (periodic d l).cover) x (axis (d := d) a) := by
  apply PiLp.ext
  intro i
  let q := approxSpin h.1 s ∘ (periodic d l).cover
  have hd := (spinProj i).hasFDerivAt.comp x
    (((approxSpin_smooth h.1 s).differentiable (by simp) x).hasFDerivAt)
  change _ = ((spinProj i).comp (fderiv ℝ q x)) (axis (d := d) a)
  rw [← hd.fderiv]
  exact partial_gradient (scalarH1_of_spinorH1 h i) s x a

lemma approxSpin_limit {f : Torus d l → Spinor} (hf : MemLp f 2 (periodic d l).vol)
    {s : ℕ → Modes d} (hs : Tendsto s atTop atTop)
    (hu : ∀ n, MemLp (approxSpin hf (s n)) 2 (periodic d l).vol) :
    StrongL2 (periodic d l).vol (fun n => approxSpin hf (s n)) f := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let v := fun n => approxSpin hf (s n) - f
  have h (i : Fin 2) : Tendsto (fun n => eLpNorm (fun x => v n x i) 2 (periodic d l).vol)
      atTop (𝓝 0) := (partial_sum_limit (memLp_piLp_iff.mp hf i)).comp hs
  have ht := (h 0).add (h 1)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  let w := fun i x => (v n x i) • e i
  have he : v n = w 0 + w 1 := by
    funext x
    have hrepr := (e.sum_repr (v n x)).symm
    rw [Fin.sum_univ_two] at hrepr
    simpa [e,w] using hrepr
  change eLpNorm (v n) 2 _ ≤ _
  conv_lhs => rw [he]
  have hb (i) : eLpNorm (w i) 2 (periodic d l).vol ≤
      eLpNorm (fun x => v n x i) 2 (periodic d l).vol := by
    refine eLpNorm_mono (((memLp_piLp_iff.mp ((hu n).sub hf)) i).aestronglyMeasurable.smul
      aestronglyMeasurable_const) (fun x => ?_)
    simp [w,e,norm_smul,v]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hb 0) (hb 1))


theorem density_torus (d : Dim) (l : Period) (j : ℕ) : SmoothDensity (periodic d l) j := by
  intro F hf
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  obtain ⟨s,hs⟩ := (atTop (α := Modes d)).exists_seq_tendsto
  let G := fun n => (⟨fun i => approxSpin (hf i).1 (s n),
    fun i a => approxSpin ((hf i).2 a).1 (s n)⟩ : Field d (Torus d l) j)
  have hc (n) : ClassicalField (periodic d l) (G n) := by
    intro i
    exact ⟨approxSpin_smooth (hf i).1 _,HasCompactSupport.of_compactSpace _,
      fun a x => approxSpin_grad (hf i) (s n) x a⟩
  have hG (n) := classical_h1 (Growth.torus_atlas d l) (hc n)
  exact ⟨G,fun n => ⟨hc n,hG n⟩,fun i =>
    ⟨approxSpin_limit (hf i).1 hs (fun n => (hG n i).1),
     fun a => approxSpin_limit ((hf i).2 a).1 hs (fun n => ((hG n i).2 a).1)⟩⟩

end Smooth

end HubbardRegion
