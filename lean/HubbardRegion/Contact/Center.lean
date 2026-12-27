-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Lemma
public import HubbardRegion.Assembly

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth

def center (D : Geometry d X) (p : Space d) : Geometry d X :=
  ⟨D.vol, fun x => D.cover (x+p)⟩

lemma centered_ball (D : Geometry d X) (p x : Space d) (r : ℝ) :
    localBall (center D p) x r = localBall D (p+x) r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z+p,by simpa [Metric.mem_ball, add_comm p x,dist_add_right] using hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z + -p,?_,by simp [center]⟩
    rw [Metric.mem_ball,← dist_add_right _ _ p]
    simpa [add_comm x p] using (Metric.mem_ball.mp hz)

lemma recenter_real {u : X → ℝ} {du : Fin d.toNat → X → ℝ}
    (hu : RealSobolev D u du) (p : Space d) : RealSobolev (center D p) u du := by
  refine ⟨hu.1,fun a => ⟨(hu.2 a).1,?_⟩⟩
  intro φ hφ hc
  have hc' : HasCompactSupport (fun x => φ (x + -p)) :=
    hc.comp_homeomorph (Homeomorph.addRight (-p))
  have he := (hu.2 a).2 (fun x => φ (x + -p)) (hφ.comp (contDiff_id.add contDiff_const)) hc'
  rw [← integral_add_right_eq_self (fun x => φ (x + -p) * du a (D.cover x)) p,
    ← integral_add_right_eq_self (fun x =>
      fderiv ℝ (fun z => φ (z + -p)) x (axis (d := d) a) * u (D.cover x)) p] at he
  simpa only [center,fderiv_comp_add_right,add_neg_cancel_right] using he

lemma recenter_real_iff {u : X → ℝ} {du : Fin d.toNat → X → ℝ} {p : Space d} :
    RealSobolev (center D p) u du ↔ RealSobolev D u du := by
  refine ⟨fun h => ?_,fun h => recenter_real h p⟩
  have he : center (center D p) (-p) = D := by simp [center]
  rw [← he]
  exact recenter_real h (-p)

variable [TopologicalSpace X] [OpensMeasurableSpace X] {R : ℝ}

omit [OpensMeasurableSpace X] in
lemma recenter_atlas (hd : Atlas D R) (p : Space d) : Atlas (center D p) R := by
  let τ := fun x => x+p
  have hc : Continuous τ := continuous_id.add continuous_const
  have ht : IsOpenMap τ := (Homeomorph.addRight p).isOpenMap
  have hi : Function.Injective τ := (Homeomorph.addRight p).injective
  refine ⟨hd.cont.comp hc, hd.onto.comp (Homeomorph.addRight p).surjective, ?_,?_⟩
  · intro x y h z
    change D.cover ((z+(y-x))+p) = D.cover (z+p)
    rw [show (z+(y-x))+p = z+p+((y+p)-(x+p)) by abel]
    exact hd.shift _ _ h _
  intro q
  obtain ⟨U,hU,hb⟩ := hd.around (q+p)
  have hmp := (measurePreserving_add_right (volume : Measure (Space d)) p).restrict_preimage
    hU.chart.1.measurableSet
  refine ⟨τ ⁻¹' U,⟨⟨hU.chart.1.preimage hc,hU.chart.2.comp hmp⟩,?_,hU.openMap.comp ht,?_⟩,?_⟩
  · exact fun _ hx _ hy he => hi (hU.inj hx hy he)
  · intro y r
    rw [centered_ball]
    exact hU.locallyFinite _ _
  · intro x hx
    apply hb
    simpa [τ,Metric.mem_ball,dist_add_right] using hx

omit [OpensMeasurableSpace X] in
lemma recenter_sub {du : Fin d.toNat → X → ℝ} {Λ : ℝ}
    (h : subInequality D F Λ du) (p : Space d) : subInequality (center D p) F Λ du := by
  rintro φ dφ hφ hc hn ⟨K,hK⟩
  refine h φ dφ (recenter_real_iff.mp hφ) hc hn ⟨K,?_⟩
  have ht : Isometry (fun x : Space d => x + -p) := isometry_add_right (-p)
  simpa [Function.comp_def,center] using hK.comp ht.lipschitzWith

end Contact

end HubbardRegion
