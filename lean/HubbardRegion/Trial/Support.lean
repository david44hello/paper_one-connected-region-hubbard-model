-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Grid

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

def pack (G : Field d X j) := ⋃ i, tsupport (G.value i)

def parallel (n : X → Direction) (G : Field d X j) (i : Fin j) (a : Fin d.toNat) (x : X) :=
  pauliProject (n x) (G.grad i a x)

def normalPart (n : X → Direction) (G : Field d X j) (i : Fin j) (a : Fin d.toNat) (x : X) :=
  G.grad i a x - parallel n G i a x

lemma vanish {x : X} (hx : x ∉ pack G) (i : Fin j) : G.value i x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (Set.mem_iUnion.mpr ⟨i,h⟩))

structure Texture (D : Geometry d X) (O : Set X) (n : X → Direction) (G : Field d X j) : Prop where
  smooth : SmoothTexture D O n G
  cover : Continuous D.cover
  onto : Function.Surjective D.cover

namespace Texture
variable (h : Texture D O n G)
include h

lemma compact : IsCompact (pack G) := isCompact_iUnion fun i => (h.smooth.2.2.2.2.2 i).2.1

lemma subset : pack G ⊆ O :=
  Set.iUnion_subset fun i => (h.smooth.2.2.2.2.2 i).2.2.1

lemma outside {x : X} (hx : x ∉ pack G) (i : Fin j) (a : Fin d.toNat) :
    G.grad i a x = 0 := by
  obtain ⟨y,rfl⟩ := h.onto x
  have hy : y ∉ tsupport (G.value i ∘ D.cover) :=
    fun he => hx (Set.mem_iUnion.mpr ⟨i,tsupport_comp_subset_preimage _ h.cover he⟩)
  rw [(h.smooth.2.2.2.2.2 i).2.2.2.1,fderiv_of_notMem_tsupport ℝ hy]
  rfl

lemma value (i : Fin j) : ContDiff ℝ ∞ (G.value i ∘ D.cover) := (h.smooth.2.2.2.2.2 i).1

lemma grad (i : Fin j) (a : Fin d.toNat) :
    Continuous (G.grad i a ∘ D.cover) := by
  simp only [Function.comp_def,(h.smooth.2.2.2.2.2 i).2.2.2.1]
  exact ((h.value i).continuous_fderiv (by simp)).clm_apply continuous_const

end Texture

end Trial

end HubbardRegion
