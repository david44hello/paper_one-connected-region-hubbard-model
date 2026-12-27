-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Atlas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth
open scoped Pointwise
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [AddCommGroup X]
  {D : Geometry d X} {A B : Set X} {p v : Space d} {R : ℝ}

def Additive (D : Geometry d X) : Prop :=
  ∀ x y, D.cover (x+y) = D.cover x + D.cover y

lemma Additive.zero (h : Additive D) : D.cover 0 = 0 := by
  have he := h 0 0
  simpa only [zero_add, left_eq_add] using he

lemma Additive.sub (h : Additive D) (x y : Space d) :
    D.cover (x-y) = D.cover x - D.cover y := by
  rw [eq_sub_iff_add_eq,← h,sub_add_cancel]

def Nearest (D : Geometry d X) (A B : Set X) (v : Space d) : Prop :=
  0 < ‖v‖ ∧ ∀ u : Space d, D.cover u ∈ B - A → ‖v‖ ≤ ‖u‖

variable [TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X]

lemma nearest (hd : Atlas D R) (h : Additive D)
    (ha : IsCompact A) (hb : IsCompact B) (hne : A.Nonempty) (hne' : B.Nonempty)
    (hab : Disjoint A B) :
    ∃ p v, D.cover p ∈ A ∧ D.cover (p+v) ∈ B ∧ Nearest D A B v := by
  let W := D.cover ⁻¹' (B - A)
  have hk : IsCompact (B - A) := by
    have he : B - A = (fun z : X × X => z.1 - z.2) '' (B ×ˢ A) := by
      ext x
      constructor
      · rintro ⟨b,hb',a,ha',rfl⟩
        exact ⟨(b,a),⟨hb',ha'⟩,rfl⟩
      · rintro ⟨⟨b,a⟩,⟨hb',ha'⟩,rfl⟩
        exact ⟨b,hb',a,ha',rfl⟩
    rw [he]
    exact (hb.prod ha).image (continuous_fst.sub continuous_snd)
  have hw : IsClosed W := hk.isClosed.preimage hd.cont
  obtain ⟨a,ha'⟩ := hne
  obtain ⟨b,hb'⟩ := hne'
  obtain ⟨u,hu⟩ := hd.onto (b-a)
  have hu' : u ∈ W := ⟨b,hb',a,ha',hu.symm⟩
  obtain ⟨v,hv,hmin⟩ := ((isCompact_closedBall (0 : Space d) ‖u‖).inter_right hw).exists_isMinOn
    ⟨u,by simp,hu'⟩ continuous_norm.continuousOn
  obtain ⟨b',hb'',a',ha'',he⟩ := hv.2
  obtain ⟨p,hp⟩ := hd.onto a'
  refine ⟨p,v,hp.symm ▸ ha'',?_,?_,?_⟩
  · rw [h,hp,← he,add_sub_cancel]
    exact hb''
  · have hn : v ≠ 0 := by
      intro hz
      rw [hz,h.zero,sub_eq_zero] at he
      exact Set.disjoint_left.mp hab ha'' (he ▸ hb'')
    exact norm_pos_iff.mpr hn
  intro z hz
  by_cases hzu : ‖z‖ ≤ ‖u‖
  · exact hmin ⟨by simpa using hzu,hz⟩
  exact (show ‖v‖ ≤ ‖u‖ from by simpa using hv.1).trans (le_of_not_ge hzu)

omit [T2Space X] in
lemma nearest_disjoint [BorelSpace X] (hd : Atlas D R) (h : Additive D)
    (ha : IsClosed A) (hb : IsClosed B) (hv : Nearest D A B v) :
    D.vol (A ∩ (fun x => x + D.cover v) ⁻¹' B) = 0 := by
  let E := A ∩ (fun x => x + D.cover v) ⁻¹' B
  have hm : MeasurableSet E := ha.measurableSet.inter (hb.preimage
    (continuous_id.add continuous_const)).measurableSet
  obtain ⟨U,hU,_⟩ := hd.around 0
  let V := D.cover ⁻¹' E ∩ U
  have hV : MeasurableSet V :=
    (hd.cont.measurable hm).inter hU.chart.1.measurableSet
  have he : D.vol E = volume V := by
    rw [← hU.chart.2.measure_preimage hm.nullMeasurableSet,
      Measure.restrict_apply' hU.chart.1.measurableSet]
  rw [show A ∩ (fun x => x + D.cover v) ⁻¹' B = E from rfl, he]
  by_contra hne
  have ht := Measure.sub_mem_nhds_zero_of_addHaar_pos volume V hV (pos_of_ne_zero hne)
  have hlim : Tendsto (fun t : ℝ => (-t) • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (-t) • v) := by fun_prop
    simpa only [neg_zero,zero_smul] using (hc.continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ (-t) • v ∈ V - V := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),hlim.eventually ht] with t ht₀ ht₁ htv
    exact ⟨ht₀,ht₁,htv⟩
  obtain ⟨t,ht₀,ht₁,htv⟩ := hex.exists
  obtain ⟨x,hx,y,hy,hxy⟩ := htv
  have hbound : ‖v‖ ≤ ‖(x-y)+v‖ := by
    refine hv.2 _ ⟨D.cover x + D.cover v,hx.1.2,D.cover y,hy.1.1,?_⟩
    rw [h,h.sub]
    abel
  change x - y = -t • v at hxy
  rw [hxy,show (-t) • v + v = (-t + 1) • v by rw [add_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
    at hbound
  exact (mul_lt_of_lt_one_left hv.1 (show -t + 1 < 1 by linarith)).not_ge hbound

end Touch

end HubbardRegion
