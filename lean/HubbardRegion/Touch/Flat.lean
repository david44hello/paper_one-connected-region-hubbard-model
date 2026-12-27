-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Dirichlet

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

def onto (χ : Spinor) := (innerSL ℂ χ).smulRight χ

def Along (χ y : Spinor) : Prop := ∃ z : ℂ, y = z • χ

lemma Along.add {x y : Spinor} (hx : Along χ x) (hy : Along χ y) : Along χ (x+y) := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨z+w,(add_smul _ _ _).symm⟩

lemma Along.smul {x : Spinor} (hx : Along χ x) (t : ℝ) : Along χ (t • x) := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨(t:ℂ)*z,by rw [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]; rfl⟩

lemma along_zero (χ : Spinor) : Along χ 0 := ⟨0,(zero_smul ℂ _).symm⟩

lemma Along.fix {y : Spinor} (hy : Along χ y) (h : ‖χ‖ = 1) : onto χ y = y := by
  obtain ⟨z,rfl⟩ := hy
  change ⟪χ,z • χ⟫_ℂ • χ = _
  simp [inner_self_eq_norm_sq_to_K,h]

structure Flat (χ : Spinor) (F : Field d X j) : Prop where
  unit : ‖χ‖ = 1
  val : ∀ i x, Along χ (F.value i x)
  grad : ∀ i a x, Along χ (F.grad i a x)

omit [MeasurableSpace X] in
lemma Flat.equality (h : Flat χ F) {x : X} (hx : x ∈ phase F) :
    kineticDensity F x = flatCost F x := by
  have he (i a) : project F x (F.grad i a x) = F.grad i a x := by
    rw [projected_unit hx h.unit (fun k => h.val k x)]
    exact (h.grad i a x).fix h.unit
  simp [kineticDensity,flatCost,he]

lemma ray_along (h : ∀ k, Along χ (u k)) (ν : Space d) (i : Fin j) (x : Space d) :
    Along χ ((ray ν u).value i x) ∧ ∀ a, Along χ ((ray ν u).grad i a x) := by
  refine ⟨(h i).smul _,fun a => ?_⟩
  simp only [ray]
  split
  · exact (h i).smul _
  · exact along_zero χ

variable {i : Fin j}
lemma Aligned.flat (h : Aligned χ u w i) (ν : Space d) : Flat χ (ridge ν u w) :=
  ⟨h.unit,fun k x => (ray_along h.left ν k x).1.add (ray_along h.right (-ν) k x).1,
    fun k a x => ((ray_along h.left ν k x).2 a).add ((ray_along h.right (-ν) k x).2 a)⟩

lemma plane_null (hν : ‖ν‖ = 1) : ∀ᵐ x ∂volume, ⟪x,ν⟫_ℝ ≠ 0 := by
  let K := LinearMap.ker (innerSL ℝ ν).toLinearMap
  have hn : K ≠ ⊤ := by
    intro h
    have hh : ν ∈ K := by rw [h]; exact Submodule.mem_top
    change ⟪ν,ν⟫_ℝ = 0 at hh
    simp [hν] at hh
  filter_upwards [show ∀ᵐ x ∂volume, x ∉ K from by
    rw [ae_iff]; simpa using! Measure.addHaar_submodule volume K hn] with x hx
  rw [real_inner_comm]
  exact hx

lemma Aligned.full (h : Aligned χ u w i) (hν : ‖ν‖ = 1) :
    ∀ᵐ x ∂ballVol d, x ∈ phase (ridge ν u w) := by
  filter_upwards [ae_restrict_of_ae (plane_null hν)] with x hx
  by_contra hz
  rcases hx.lt_or_gt with hl|hr
  · have he := zero_off_phase _ hz i
    have hm : 0 < negativePart ν x := lt_max_of_lt_left (neg_pos.mpr hl)
    have hh : negativePart (-ν) x = 0 := by simp [negativePart,max_eq_right hl.le]
    exact (smul_ne_zero hm.ne' h.active) (by simpa [ridge,plus,ray,hh] using he)
  · obtain ⟨k,hk⟩ := h.other
    have he := zero_off_phase _ hz k
    have hm : 0 < negativePart (-ν) x := by
      unfold negativePart
      rw [inner_neg_right,neg_neg]
      exact lt_max_of_lt_left hr
    have hh : negativePart ν x = 0 := max_eq_right (neg_nonpos.mpr hr.le)
    exact (smul_ne_zero hm.ne' hk) (by simpa [ridge,plus,ray,hh] using he)

lemma ray_square (ν : Space d) (u : Fin j → Spinor) : Square (ballVol d) (ray ν u) := by
  constructor
  · intro i
    have hc : Continuous ((ray ν u).value i) := by simp only [ray,negativePart]; fun_prop
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space d) 1).exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
        hC x (Metric.ball_subset_closedBall hx))
  intro i a
  exact (memLp_const ((-ν a) • u i)).indicator
    (show MeasurableSet {x : Space d | ⟪x,ν⟫_ℝ < 0} from
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet).nullMeasurableSet

lemma ridge_square (ν : Space d) (u w : Fin j → Spinor) :
    Square (ballVol d) (ridge ν u w) :=
  ⟨fun i => ((ray_square ν u).val i).add ((ray_square (-ν) w).val i),
   fun i a => ((ray_square ν u).grad i a).add ((ray_square (-ν) w).grad i a)⟩

end Touch

end HubbardRegion
