-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Subharmonic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

def MeanAt (D : Geometry d X) (u : X → ℝ) (C : ℝ) (x : X) : Prop :=
  ∀ (p : Space d), D.cover p = x → ∀ r : ℝ, 0 < r → r ≤ 1 →
    u x ≤ C / r^d.toNat * ∫ z in localBall D p r, u z ∂D.vol

structure Mean (D : Geometry d X) (G : Field d X j) (C : ℝ) (u : X → ℝ) : Prop where
  ae : u =ᵐ[D.vol] magnitude G
  nonneg : ∀ x, 0 ≤ u x
  avg : ∀ (p : Space d) (r : ℝ), 0 < r → r ≤ 1 →
    u (D.cover p) ≤ C / r^d.toNat * ∫ z in localBall D p r, u z ∂D.vol

lemma represent (hC : 0 < C)
    (ha : ∀ᵐ x ∂D.vol, MeanAt D (magnitude G) C x) : ∃ u, Mean D G C u := by
  classical
  let v := fun x => if MeanAt D (magnitude G) C x then magnitude G x else 0
  have he : v =ᵐ[D.vol] magnitude G := ha.mono fun x hx => ite_eq_left hx
  have hn (x) : 0 ≤ v x := by unfold v; split; exact Real.sqrt_nonneg _; exact le_rfl
  refine ⟨v,he,hn,fun p r hr hr' => ?_⟩
  rw [integral_congr_ae (show v =ᵐ[D.vol.restrict (localBall D p r)] magnitude G from
    ae_restrict_of_ae he)]
  unfold v
  split
  · rename_i hp
    exact hp p rfl r hr hr'
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.sqrt_nonneg _)

lemma Stable.weak (h : Stable D G Λ) (hA : Atlas D R) (hn : NormRule D j) (hp : ProductRule D) :
    ∃ du, RealSobolev D (magnitude G) du ∧ WeakBound D (magnitude G) du Λ := by
  obtain ⟨_,hd,_⟩ := hA.around 0
  obtain ⟨du,hu,hc,hz⟩ := hn G h.valid.1.1
  have hi := Stable.subsolution hd.openMap hA.onto hp h hu hc hz
  exact ⟨du,hu,weak_bound hd.chart hn h.valid.1 hu hi⟩

theorem mean_whole {F : Field d (Space d) j} (h : Stable (whole d) F Λ) :
    ∃ u, Mean (whole d) F (meanConst d Λ) u := by
  obtain ⟨du,hu,hw⟩ := h.weak (whole_atlas _) (norm_rule_whole _ _) (Pieces.regularized_product d).1
  have hm : MemLp (magnitude F) 2 volume := hu.1
  have hl := hm.locallyIntegrable (by norm_num)
  refine represent (meanConst_pos _ _) ?_
  filter_upwards [mean_ae h.nonneg hl (fun _ => Real.sqrt_nonneg _)] with y hy p hp r hr hr'
  change p = y at hp
  subst y
  rw [Slab.whole_ball]
  exact hy r hr hr' fun _ hs _ => lap_test hu hl hw p hs

theorem mean_torus {l : Period} {T : Field d (Torus d l) j} (hl : 4 ≤ l.val)
    (h : Stable (periodic d l) T Λ) : ∃ u, Mean (periodic d l) T (meanConst d Λ) u := by
  obtain ⟨du,hu,hw⟩ := h.weak (torus_atlas d l) (norm_rule_periodic _ _ _)
    ((Pieces.regularized_product d).2 l)
  refine represent (meanConst_pos _ _) ?_
  filter_upwards [torus_ae h.nonneg hu (fun _ => Real.sqrt_nonneg _) hw] with y hy p hp r hr hr'
  subst y
  have hb := hy r hr (le_min hr' (by linarith))
  rwa [same_ball (torus_atlas d l) (Pieces.cover_torusSec d l ((periodic d l).cover p)) r] at hb

end Size

end HubbardRegion
