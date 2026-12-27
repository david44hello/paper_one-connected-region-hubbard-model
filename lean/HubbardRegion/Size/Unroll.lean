-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Result
public import HubbardRegion.Growth.Bump

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

open Closure
variable {U : Set (Space d)} {T : Field d (Torus d l) j}

lemma big_chart (p : Space d) (l : Period) :
    ∃ U, Density.Domain (periodic d l) U ∧ Metric.ball p (l.val/4) ⊆ U := by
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
    have ha := (PiLp.norm_apply_le (x-p) a).trans_lt (hx)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at ha
    change x a ∈ Set.Ioo (p a - l.val / 2) (p a - l.val / 2 + l.val)
    constructor <;> linarith [l.property]


def copyAt (F : Field d (Space d) j) (T : Field d (Torus d l) j)
    (x : Space d) :=
  (∀ i, F.value i x = T.value i ((periodic d l).cover x)) ∧
  ∀ i a, F.grad i a x = T.grad i a ((periodic d l).cover x)

lemma cut_copy (hj : 1 ≤ j) (hf : Minimizes (periodic d l) T) {p : Space d}
    (hs : support (periodic d l) T ⊆ (periodic d l).cover '' Metric.closedBall p (l.val/16))
    (hU : Density.Domain (periodic d l) U) (hb : Metric.ball p (l.val/4) ⊆ U) :
    ∃ F : Field d (Space d) j, SobolevTuple (whole d) F ∧
      (∀ᵐ x ∂volume.restrict U, copyAt F T x) ∧
      ∀ x ∉ U, (∀ i, F.value i x = 0) ∧ (∀ i a, F.grad i a x = 0) := by
  have hl := l.property
  obtain ⟨_,_,hsmooth⟩ := Growth.ball_bump d
  obtain ⟨a,ha,hc,hsu,_,hone,_⟩ := hsmooth p (l.val/4) (by positivity)
  let D := periodic d l
  refine ⟨_,Variation.cut_lift hf.1.1.1 ha hc,?_,?_⟩
  · have hT := ((theorem_1_2 d).1 j hj).2 l T hf
    have hv : Vanish D.vol T := vanish_of_components (D := D)
      (fun i b => chart_zero hU.chart (hf.1.1.1 i).1 ((hf.1.1.1 i).2 b).1
        (interior_zero hU.chart.1 (lift_interior hU.chart hf.1.1.1) i b))
    have hq := hU.chart.2.quasiMeasurePreserving.ae (hv.and hT.2.2.symm)
    filter_upwards [hq,ae_restrict_mem hU.chart.1.measurableSet] with x hx hxU
    by_cases h : D.cover x ∈ phase T
    · obtain ⟨y,hy,he⟩ := hs ((Iff.of_eq hx.2).mp h)
      have hi : y ∈ Metric.ball p (l.val/4 / 2) :=
        Metric.closedBall_subset_ball (by linarith) hy
      have hxy : y = x := hU.inj (hb (Metric.ball_subset_ball (by linarith) hi)) hxU he
      subst y
      have hloc : a =ᶠ[𝓝 x] fun _ => 1 :=
        Eventually.mono (Metric.isOpen_ball.mem_nhds hi) (fun _ hx => hone _ hx)
      have hd : fderiv ℝ a x = 0 := by rw [hloc.fderiv_eq]; simp
      simp [copyAt,Cutoff.trim,Closure.lift,hone x hi,hd]
    have hn := zero_off_phase T h
    have hg : ∀ i b, T.grad i b (D.cover x) = 0 := hx.1 h
    simp only [copyAt,Cutoff.trim,Closure.lift,Function.comp_apply,← show D = periodic d l from rfl,
      hn,hg,smul_zero,add_zero,implies_true,true_and]
  intro x hx
  have hz : x ∉ tsupport a := fun he => hx (hb (hsu he))
  simp [Cutoff.trim,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz]

end Size

end HubbardRegion
