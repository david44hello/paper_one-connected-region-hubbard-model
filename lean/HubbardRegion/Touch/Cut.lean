-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Balls
public import HubbardRegion.Growth.Product

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

def part (F : Field d X j) (A : Set X) : Field d X j where
  value i := A.indicator (F.value i)
  grad i a := A.indicator (F.grad i a)

lemma vanish {U : Set (Space d)} (hd : Chart D U) (hf : SobolevTuple D F) :
    Vanish D.vol F :=
  vanish_of_components (fun i a => chart_zero hd (hf i).1 ((hf i).2 a).1
    (interior_zero hd.1 (lift_interior hd hf) i a))

lemma weak_congr {f g u w : Space d → Spinor} (hf : WeakPartial v f g)
    (h : f =ᵐ[volume] u) (h' : g =ᵐ[volume] w) : WeakPartial v u w := by
  refine ⟨hf.1.congr h,hf.2.1.congr h',fun φ hφ hc => ?_⟩
  rw [← integral_congr_ae (show (fun x => φ x • g x) =ᵐ[volume] (fun x => φ x • w x) from
      h'.mono fun x he => by simp only [he]), hf.2.2 φ hφ hc]
  exact congrArg Neg.neg (integral_congr_ae (h.mono fun x he => by simp only [he]))

variable [TopologicalSpace X]

lemma pull_ae (hd : Atlas D R) (hR : 0 < R) {P : X → Prop}
    (h : ∀ᵐ x ∂D.vol, P x) : ∀ᵐ y ∂volume, P (D.cover y) := by
  choose U hu hs using hd.around
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U
    (fun p => (hu p).chart.1) (fun x _ => Set.mem_iUnion.mpr ⟨x,hs x (Metric.mem_ball_self hR)⟩)
  have ht (n : ℕ) : ∀ᵐ y ∂volume, y ∈ U (f n) → P (D.cover y) :=
    (ae_restrict_iff' (hu _).chart.1.measurableSet).mp ((hu _).chart.2.quasiMeasurePreserving.ae h)
  filter_upwards [ae_all_iff.mpr ht] with y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hf (Set.mem_univ y))
  exact hy n hn

lemma zero_outside (hd : Atlas D R) (hf : SobolevTuple D F)
    (he : phase F =ᵐ[D.vol] A) : ∀ᵐ x ∂D.vol, x ∉ A → ZeroAt F x := by
  obtain ⟨_,hu,_⟩ := hd.around 0
  filter_upwards [he,vanish hu.chart hf] with x hx hx' hn
  have hz : x ∉ phase F := fun h => hn ((show x ∈ phase F ↔ x ∈ A from Iff.of_eq hx).mp h)
  exact ⟨zero_off_phase F hz,hx' hz⟩

/-- A separator is needed only on the covering space to test weak derivatives.
Both extreme values are stationary, including on the edges of the pieces. -/
lemma part_h1 [OpensMeasurableSpace X] (hd : Atlas D R) (hR : 0 < R) (ha : IsClosed A) (hb : IsClosed B)
    (hab : Disjoint A B) (hf : SobolevTuple D F) (he : phase F =ᵐ[D.vol] A ∪ B) :
    SobolevTuple D (part F A) := by
  obtain ⟨b,hb',hr,h0,h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (hb.preimage hd.cont) (ha.preimage hd.cont) (hab.symm.preimage D.cover)
  have hzero := pull_ae hd hR (zero_outside hd hf he)
  have hh : ∀ᵐ x ∂volume, ∀ i,
      b x • F.value i (D.cover x) = (part F A).value i (D.cover x) ∧ ∀ a,
      b x • F.grad i a (D.cover x) + (fderiv ℝ b x (axis (d := d) a)) • F.value i (D.cover x) =
        (part F A).grad i a (D.cover x) := by
    filter_upwards [hzero] with x hx i
    by_cases hm : D.cover x ∈ A
    · have ho : b x = 1 := (h1 x).mp hm
      have ht : IsLocalMax b x := Eventually.of_forall fun y => ho.symm ▸ (hr (Set.mem_range_self y)).2
      simp [part,Set.indicator_of_mem hm,ht.fderiv_eq_zero,ho]
    by_cases hn : D.cover x ∈ B
    · have ho : b x = 0 := (h0 x).mp hn
      have ht : IsLocalMin b x := Eventually.of_forall fun y => ho.symm ▸ (hr (Set.mem_range_self y)).1
      simp [part,Set.indicator_of_notMem hm,ht.fderiv_eq_zero,ho]
    have hz := hx (by simp [hm,hn])
    simp [part,Set.indicator_of_notMem hm,hz.1,hz.2]
  intro i
  refine ⟨(hf i).1.indicator ha.measurableSet.nullMeasurableSet,fun a =>
    ⟨((hf i).2 a).1.indicator ha.measurableSet.nullMeasurableSet,?_⟩⟩
  exact weak_congr (weak_product ((hf i).2 a).2 hb') (hh.mono fun x hx => (hx i).1)
    (hh.mono fun x hx => (hx i).2 a)

end Touch

end HubbardRegion
