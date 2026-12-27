-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Rotate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
variable {d : Dim} {j : ℕ} {X : Type} {F G : Field d X j} {A B : Set X}

abbrev spin (V : Rotation) := V.toLinearIsometry.toContinuousLinearMap

lemma project_rotated (V : Rotation) (F : Field d X j) (x : X) (u : Spinor) :
    project (transform (spin V) F) x (V u) = V (project F x u) := by
  simp [project,density,transform,spin,map_sum]

lemma kinetic_rotated (V : Rotation) (F : Field d X j) (x : X) :
    kineticDensity (transform (spin V) F) x = kineticDensity F x := by
  have he (i a) : (transform (spin V) F).grad i a x = V (F.grad i a x) := rfl
  simp only [kineticDensity,he,project_rotated,← map_sub,V.norm_map]

def assemble [AddCommGroup X] (F : Field d X j) (A B : Set X) (t : X) (V : Rotation) :=
  plus (part F A) (transform (spin V) (moved (part F B) t))

def Matches (F G : Field d X j) (x y : X) :=
  (∀ i, F.value i x = G.value i y) ∧ ∀ i a, F.grad i a x = G.grad i a y

lemma Matches.kinetic {x y : X} (h : Matches F G x y) :
    kineticDensity F x = kineticDensity G y := by
  simp only [kineticDensity,project,density,h.1,h.2]

variable [AddCommGroup X] {x t : X} {V : Rotation}

lemma assemble_left (hx : x ∈ A) (hy : x+t ∉ B) :
    Matches (assemble F A B t V) F x x := by
  simp [Matches,assemble,plus,part,moved,transform,Set.indicator_of_mem hx,
    Set.indicator_of_notMem hy]

lemma assemble_right (hx : x ∉ A) (hy : x+t ∈ B) :
    Matches (assemble F A B t V) (transform (spin V) F) x (x+t) := by
  simp [Matches,assemble,plus,part,moved,transform,Set.indicator_of_notMem hx,
    Set.indicator_of_mem hy]

lemma assemble_off (hx : x ∉ A) (hy : x+t ∉ B) :
    ZeroAt (assemble F A B t V) x := by
  simp [ZeroAt,assemble,plus,part,moved,transform,Set.indicator_of_notMem hx,
    Set.indicator_of_notMem hy]

lemma assemble_kinetic (F : Field d X j) (V : Rotation) (h : ¬(x ∈ A ∧ x+t ∈ B)) :
    kineticDensity (assemble F A B t V) x =
      A.indicator (kineticDensity F) x + B.indicator (kineticDensity F) (x+t) := by
  by_cases hx : x ∈ A
  · have hy := fun hm => h ⟨hx,hm⟩
    rw [(assemble_left hx hy).kinetic,Set.indicator_of_mem hx,Set.indicator_of_notMem hy,add_zero]
  rw [Set.indicator_of_notMem hx,zero_add]
  by_cases hy : x+t ∈ B
  · rw [(assemble_right hx hy).kinetic,kinetic_rotated,Set.indicator_of_mem hy]
  rw [Set.indicator_of_notMem hy]
  simp [kineticDensity,project,(assemble_off (F := F) (V := V) hx hy).2]

def pair (F : Field d X j) (i k : Fin j) (x : X) := ⟪F.value i x,F.value k x⟫_ℂ

lemma assemble_pair (F : Field d X j) (V : Rotation) (i k : Fin j)
    (h : ¬(x ∈ A ∧ x+t ∈ B)) :
    pair (assemble F A B t V) i k x =
      A.indicator (pair F i k) x + B.indicator (pair F i k) (x+t) := by
  by_cases hx : x ∈ A
  · have hy := fun hm => h ⟨hx,hm⟩
    simp [pair,(assemble_left (F := F) (V := V) hx hy).1,Set.indicator_of_mem hx,
      Set.indicator_of_notMem hy]
  rw [Set.indicator_of_notMem hx,zero_add]
  by_cases hy : x+t ∈ B
  · rw [Set.indicator_of_mem hy]
    simp only [pair,(assemble_right (F := F) (V := V) hx hy).1]
    exact V.inner_map_map _ _
  simp [pair,(assemble_off (F := F) (V := V) hx hy).1,Set.indicator_of_notMem hy]

def Line (F : Field d X j) (x : X) := ∃ χ : Spinor, ∀ i, ∃ z : ℂ, F.value i x = z • χ

lemma assemble_rank (V : Rotation) (hf : Line F x) (hg : Line F (x+t))
    (h : ¬(x ∈ A ∧ x+t ∈ B)) : Line (assemble F A B t V) x := by
  by_cases hx : x ∈ A
  · simpa only [Line,(assemble_left (F := F) (V := V) hx (t := t) (B := B)
      (fun hm => h ⟨hx,hm⟩)).1] using hf
  by_cases hy : x+t ∈ B
  · obtain ⟨w,hw⟩ := hg
    refine ⟨V w,fun i => ?_⟩
    obtain ⟨z,hz⟩ := hw i
    rw [(assemble_right hx hy).1]
    exact ⟨z,(congrArg V hz).trans (map_smul V z w)⟩
  exact ⟨0,fun i => ⟨0,by rw [(assemble_off hx hy).1,smul_zero]⟩⟩

lemma assemble_phase (V : Rotation) (hf : x ∈ phase F ↔ x ∈ A ∪ B)
    (hg : x+t ∈ phase F ↔ x+t ∈ A ∪ B)
    (h : ¬(x ∈ A ∧ x+t ∈ B)) :
    x ∈ phase (assemble F A B t V) ↔ x ∈ A ∨ x+t ∈ B := by
  by_cases hx : x ∈ A
  · have hh := assemble_left (F := F) (V := V) hx (t := t) (B := B) (fun hm => h ⟨hx,hm⟩)
    have ht : 0 < density F x := hf.mpr (Or.inl hx)
    exact iff_of_true (by simpa only [phase,Set.mem_ofPred_eq,density,hh.1] using ht) (Or.inl hx)
  by_cases hy : x+t ∈ B
  · have hh := assemble_right (F := F) (V := V) hx hy
    have ht : 0 < density F (x+t) := hg.mpr (Or.inr hy)
    refine iff_of_true ?_ (Or.inr hy)
    simp only [phase,Set.mem_ofPred_eq,density,hh.1]
    simpa [transform,spin,density] using ht
  simp [phase,density,(assemble_off (F := F) (V := V) hx hy).1,hx,hy]

end Touch

end HubbardRegion
