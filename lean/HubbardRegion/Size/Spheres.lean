-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Radius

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

lemma recenter (h : Atlas D R) {x y z : Space d} (he : D.cover x = D.cover y) :
    ∃ w, D.cover w = D.cover z ∧ dist y w = dist x z :=
  ⟨z+(y-x),h.shift x y he z,by
    calc dist y _ = dist (x + (y-x)) (z+(y-x)) := by rw [add_sub_cancel]
         _ = _ := dist_add_right _ _ _⟩

lemma inside_ball (h : Atlas D R) (hp : D.cover p ∈ A)
    (he : DiameterExceeds D A (2*r)) :
    ∃ x ∈ A, x ∉ D.cover '' Metric.closedBall p r := by
  by_contra! hh
  obtain ⟨x,hx,y,hy,hbad⟩ := he
  obtain ⟨u,hu,he⟩ := hh _ hx
  obtain ⟨v,hv,hv'⟩ := hh _ hy
  obtain ⟨z,hz,hz'⟩ := recenter (z := v) h he
  apply hbad
  refine ⟨z,Metric.mem_closedBall.mpr ?_,hz.trans hv'⟩
  rw [dist_comm,hz']
  linarith only [dist_triangle_right u v p,Metric.mem_closedBall.mp hu,Metric.mem_closedBall.mp hv]

lemma choose_center (h : Atlas D R) (hc : IsConnected A) (hp : D.cover p ∈ A)
    (he : DiameterExceeds D A (2*r)) (ht : 0 < t) (hr : t ≤ r) :
    ∃ y : Space d, D.cover y ∈ A ∧ dist y p ≤ t ∧ D.cover y ∉ localBall D p t := by
  obtain ⟨x,hx,hv⟩ := inside_ball h hp he
  let B := D.cover '' Metric.closedBall p t
  let U := localBall D p t
  have hB : IsClosed B := ((isCompact_closedBall _ _).image h.cont).isClosed
  obtain ⟨_,hd,_⟩ := h.around p
  have hU : IsOpen U := hd.openMap _ Metric.isOpen_ball
  have ha : A ⊆ B ∪ Uᶜ := by
    intro y _
    by_cases hy : y ∈ U
    · exact Or.inl (Set.image_mono Metric.ball_subset_closedBall hy)
    exact Or.inr hy
  obtain ⟨z,hz,⟨w,hw,rfl⟩,ho⟩ :=
    isPreconnected_closed_iff.mp hc.2 B Uᶜ hB hU.isClosed_compl ha
      ⟨D.cover p,hp,⟨p,Metric.mem_closedBall_self ht.le,rfl⟩⟩
      ⟨x,hx,fun hh => hv (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr)) hh)⟩
  exact ⟨w,hz,Metric.mem_closedBall.mp hw,ho⟩

lemma meeting (h : Atlas D R) {u v : Space d} (hz : D.cover v ∉ localBall D p t)
    (hi : (localBall D u s ∩ localBall D v s).Nonempty) :
    t < dist u p + 2*s := by
  obtain ⟨x,⟨y,hy,rfl⟩,z,hz',he⟩ := hi
  obtain ⟨w,hw,hw'⟩ := recenter (z := v) h he
  have ha : t ≤ dist w p := le_of_not_gt fun hd => hz ⟨w,hd,hw⟩
  rw [Metric.mem_ball] at hy hz'
  linarith only [dist_triangle_left w p y,dist_triangle y u p,dist_comm w y,dist_comm p y,
    hw',ha,hy,hz']

lemma centers (h : Atlas D R) (hc : IsConnected A) (hp : D.cover p ∈ A)
    (he : DiameterExceeds D A (2*r)) (hs : 0 < s) (hr : r = 4 * N * s) :
    ∃ y : Fin N → Space d, (∀ i, D.cover (y i) ∈ A) ∧
      (∀ i, localBall D (y i) s ⊆ localBall D p r) ∧
      Pairwise (fun i k => Disjoint (localBall D (y i) s) (localBall D (y k) s)) := by
  have hi (i : Fin N) : ((i:ℕ):ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  choose y hy hd ho using fun i : Fin N => choose_center h hc hp he
    (show 0 < (4*(i.val:ℝ)+2)*s by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right (hi i) hs.le])
  have hu (i k : Fin N) (hik : i < k) : Disjoint (localBall D (y i) s) (localBall D (y k) s) := by
    rw [Set.disjoint_iff_inter_eq_empty,← Set.not_nonempty_iff_eq_empty]
    intro hx
    have ht := meeting h (ho k) hx
    have hv : (i.val:ℝ)+1 ≤ (k.val:ℝ) := by exact_mod_cast hik
    linarith only [ht,hd i,mul_le_mul_of_nonneg_right hv hs.le,hs]
  refine ⟨y,hy,?_,fun i k hik => (lt_or_gt_of_ne hik).elim (hu i k) (fun he => (hu k i he).symm)⟩
  rintro i _ ⟨x,hx,rfl⟩
  refine ⟨x,Metric.mem_ball.mpr ?_,rfl⟩
  linarith only [dist_triangle x (y i) p,Metric.mem_ball.mp hx,hd i,hr,hs,
    mul_le_mul_of_nonneg_right (hi i) hs.le]

end Size

end HubbardRegion
