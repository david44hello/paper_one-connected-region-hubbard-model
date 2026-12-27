-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Cross

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

def adjust (F : Field d X j) (χ : Spinor) (τ : X → ℝ) (dτ : Fin d.toNat → X → ℝ) :=
  plus F (weighted (transform (onto χ - 1) F) τ dτ)

def modify (F : Field d X j) (χ : Spinor) (i : Fin j) (y : Spinor)
    (τ : X → ℝ) (dτ : Fin d.toNat → X → ℝ) (b : X → ℝ) (db : Fin d.toNat → X → ℝ) :=
  plus (adjust F χ τ dτ) (spike i y b db)

def edit (F : Field d (Space d) j) (χ : Spinor) (i : Fin j) (y : Spinor) (φ : Space d → ℝ) :=
  modify F χ i y φ (partialχ φ) bump (partialχ bump)

omit [MeasurableSpace X] in
lemma line_adjust {x : X} (h : Line F x) : Line (adjust F χ τ dτ) x := by
  obtain ⟨z,hz⟩ := h
  let L := onto χ - 1
  refine ⟨z + τ x • L z,fun i => ?_⟩
  obtain ⟨c,hc⟩ := hz i
  refine ⟨c,?_⟩
  change F.value i x + τ x • L (F.value i x) = _
  rw [hc,map_smul,smul_add,smul_comm (τ x)]

omit [MeasurableSpace X] in
lemma line_modify {x : X} (h : Line F x) (hy : Along χ y)
    (hb : b x = 0 ∨ τ x = 1) : Line (modify F χ i y τ dτ b db) x := by
  rcases hb with hb|ht
  · have he (k) : (modify F χ i y τ dτ b db).value k x = (adjust F χ τ dτ).value k x := by
      simp [modify,plus,spike,hb]
    simpa only [Line,he] using line_adjust (χ := χ) (τ := τ) (dτ := dτ) h
  refine ⟨χ,fun k => ?_⟩
  have h₁ : Along χ ((adjust F χ τ dτ).value k x) := by
    have hv : (adjust F χ τ dτ).value k x = onto χ (F.value k x) := by
      simp [adjust,plus,weighted,transform,ht]
    rw [hv]
    exact ⟨_,rfl⟩
  have h₂ : Along χ ((spike i y b db).value k x) := by
    simp only [spike]
    split
    · exact hy.smul _
    · exact along_zero χ
  exact h₁.add h₂

omit [MeasurableSpace X] in
lemma Flat.adjust_eq (h : Flat χ F) : adjust F χ τ dτ = F := by
  have h₁ (k x) : (onto χ - 1) (F.value k x) = 0 := by simp [(h.val k x).fix h.unit]
  have h₂ (k a x) : (onto χ - 1) (F.grad k a x) = 0 := by simp [(h.grad k a x).fix h.unit]
  simp only [adjust,plus,weighted,transform,Function.comp_apply,h₁,h₂,smul_zero,add_zero]

variable {H : Field d (Space d) j} {S : ℕ → Field d (Space d) j}

lemma strong_edit (hf : Flat χ H) (hs : strongH1Ball S H) (hp : InteriorTest (unitBall d) φ)
    (i : Fin j) (y : Spinor) :
    StrongField (ballVol d) (fun n => edit (S n) χ i y φ) (plus H (testField d i y)) := by
  let L := onto χ - 1
  have hm := strong_field_map (μ := ballVol d) (S := S) (F := H) L hs
  have ht : MemLp φ ∞ (ballVol d) := hp.1.continuous.memLp_top_of_hasCompactSupport hp.2.1 _
  have hd (a : Fin d.toNat) : MemLp (partialχ φ a) ∞ (ballVol d) :=
    ((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hp.2.1.fderiv_apply ℝ _) _
  have hw : StrongField (ballVol d)
      (fun n => weighted (transform L (S n)) φ (partialχ φ))
      (weighted (transform L H) φ (partialχ φ)) :=
    fun k => ⟨strong_weight ht (hm k).1,fun a => strong_plus
      (strong_weight ht ((hm k).2 a)) (strong_weight (hd a) (hm k).1)⟩
  have ha : StrongField (ballVol d) (fun n => adjust (S n) χ φ (partialχ φ))
      (adjust H χ φ (partialχ φ)) := strong_field_plus (S := S) (F := H) hs hw
  rw [hf.adjust_eq] at ha
  have hc : StrongField (ballVol d) (fun _ => testField d i y) (testField d i y) := by
    intro k
    simp [StrongL2]
  exact strong_field_plus ha hc

end Touch

end HubbardRegion
