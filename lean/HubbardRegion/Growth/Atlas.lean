-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

variable [TopologicalSpace X] [OpensMeasurableSpace X]

structure Atlas (D : Geometry d X) (R : ℝ) : Prop where
  cont : Continuous D.cover
  onto : Function.Surjective D.cover
  shift : ∀ x y : Space d, D.cover x = D.cover y → ∀ z, D.cover (z + (y-x)) = D.cover z
  around : ∀ p : Space d, ∃ U, Density.Domain D U ∧ Metric.ball p R ⊆ U

lemma whole_atlas (d : Dim) : Atlas (whole d) 1 :=
  ⟨continuous_id,Function.surjective_id,
    fun x y (h : x = y) z => by simp only [h,sub_self,add_zero],
    fun _ => ⟨_,Density.euclidean _, Set.subset_univ _⟩⟩

lemma torus_atlas (d : Dim) (l : Period) : Atlas (periodic d l) (min 1 (l.val/4)) := by
  refine ⟨?_,fun x => ⟨_,Pieces.cover_torusSec d l x⟩,?_,?_⟩
  · unfold periodic
    dsimp
    fun_prop
  · intro x y h z
    ext a
    have hx : (x a : AddCircle l.val) = ↑(y a) := congrFun h a
    simp only [periodic,PiLp.add_apply,PiLp.sub_apply,AddCircle.coe_add,AddCircle.coe_sub,
      hx,sub_self,add_zero]
  intro p
  let b := fun a => p a - l.val/2
  let I : Set (Fin d.toNat → ℝ) := Set.univ.pi (fun a => Set.Ioo (b a) (b a + l.val))
  let U : Set (Space d) := WithLp.ofLp ⁻¹' I
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h := (PiLp.volume_preserving_ofLp (Fin d.toNat)).restrict_preimage ho.measurableSet
  have hc (a) : MeasurePreserving ((↑) : ℝ → AddCircle l.val)
      (volume.restrict (Set.Ioo (b a) (b a + l.val))) volume := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk _ _
  have hp := measurePreserving_pi _ _ hc
  have he : (volume : Measure (Fin d.toNat → ℝ)).restrict I =
      Measure.pi (fun a => volume.restrict (Set.Ioo (b a) (b a + l.val))) :=
    Measure.restrict_pi_pi (fun _ => volume) _
  rw [he] at h
  refine ⟨U, ⟨⟨ho.preimage (PiLp.continuous_ofLp 2 _), hp.comp h⟩, ?_,
    (Density.flat d l).openMap,(Density.flat d l).locallyFinite⟩, ?_⟩
  · intro x hx y hy hxy
    ext a
    have hx' : x a ∈ Set.Ioc (b a) (b a + l.val) :=
      Set.Ioo_subset_Ioc_self (hx a (Set.mem_univ a))
    have hy' : y a ∈ Set.Ioc (b a) (b a + l.val) :=
      Set.Ioo_subset_Ioc_self (hy a (Set.mem_univ a))
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx' hy').mp (congrFun hxy a)
  · intro x hx a _
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have ha := (PiLp.norm_apply_le (x-p) a).trans_lt (hx.trans_le (min_le_right _ _))
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at ha
    change x a ∈ Set.Ioo (p a - l.val / 2) (p a - l.val / 2 + l.val)
    constructor <;> linarith [l.property]

lemma Atlas.ball_volume {R r : ℝ} (h : Atlas D R) (p : Space d) (hr : 0 < r)
    (hr' : r ≤ R) :
    D.vol.real (localBall D p r) = volume.real (Metric.ball (0 : Space d) 1) * r^d.toNat := by
  obtain ⟨U,hU,hs⟩ := h.around p
  have hh := (Metric.ball_subset_ball hr').trans hs
  have he := hU.on_ball (A := Set.univ) MeasurableSet.univ.nullMeasurableSet hh
  simp only [Set.inter_univ, Set.preimage_univ, Set.univ_inter,
    Set.inter_eq_self_of_subset_left hh] at he
  have hdim : Module.finrank ℝ (Space d) = d.toNat := finrank_euclideanSpace_fin
  simp only [measureReal_def,he,Measure.addHaar_ball_of_pos volume p hr,hdim,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le d.toNat)]
  ring

end Growth

end HubbardRegion
