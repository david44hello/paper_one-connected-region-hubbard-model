-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Volume
public import HubbardRegion.Pieces.FoldH1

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

open Pieces

def fold (l : Period) (F : Field d (Space d) j) : Field d (Torus d l) j where
  value i := F.value i ∘ torusSec d l
  grad i a := F.grad i a ∘ torusSec d l

lemma supported_fold (hf : Competitor (whole d) F)
    (hs : ∀ᵐ x ∂volume, x ∈ phase F → x ∈ halfCell d l 0) :
    Competitor (periodic d l) (fold l F) ∧ energy (periodic d l) (fold l F) = energy (whole d) F := by
  have hp := section_measure d l
  have hi : Function.Injective (torusSec d l) :=
    Function.LeftInverse.injective (g := (periodic d l).cover) (cover_torusSec d l)
  have he : MeasurableEmbedding (torusSec d l) := hp.measurable.measurableEmbedding hi
  have hz : Closure.Vanish (whole d).vol F := Closure.vanish_of_components (D := whole d)
    (fun i a => Closure.chart_zero Closure.chart_whole (hf.1.1 i).1 ((hf.1.1 i).2 a).1
      (Closure.interior_zero isOpen_univ (Closure.lift_interior Closure.chart_whole hf.1.1) i a))
  have h0 : ∀ᵐ x ∂volume, x ∉ halfCell d l 0 →
      (∀ i, F.value i x = 0) ∧ (∀ i a, F.grad i a x = 0) := by
    filter_upwards [hs,hz] with x hx hy hn
    exact ⟨zero_off_phase F (mt hx hn),hy (mt hx hn)⟩
  have h1 : SobolevTuple (periodic d l) (fold l F) := fun i =>
    fold_h1 _ _ (hf.1.1 i) (h0.mono fun x hx hn => ⟨(hx hn).1 i,(hx hn).2 i⟩)
  have hvol : (periodic d l).vol (phase (fold l F)) = volume (phase F) := by
    have hq : (phase F ∩ halfCell d l 0) =ᵐ[volume] phase F := by
      filter_upwards [hs] with x hx
      exact propext ⟨And.left,fun h => ⟨h,hx h⟩⟩
    change (periodic d l).vol (torusSec d l ⁻¹' phase F) = _
    rw [hp.measure_preimage_emb he,Measure.restrict_apply' (measurableSet_halfCell _ _ _),
      measure_congr hq]
  refine ⟨Ortho.competitor_iff.mpr ⟨⟨h1,?_,?_⟩,hvol.trans_ne hf.2.1⟩,?_⟩
  · rw [← hf.1.2.1]
    ext i k
    refine (hp.integral_comp he (fun x => ⟪F.value i x,F.value k x⟫_ℂ)).trans ?_
    exact setIntegral_eq_integral_of_ae_compl_eq_zero
      (h0.mono fun x hx hn => by simp [(hx hn).1])
  · exact hp.quasiMeasurePreserving.ae (ae_restrict_of_ae hf.1.2.2)
  rw [energy,energy,hvol,Direct.kinetic_eq (Closure.chart_periodic d l) h1,
    Direct.kinetic_eq Closure.chart_whole hf.1.1]
  refine congrArg (· + _) ((hp.integral_comp he (kineticDensity F)).trans ?_)
  exact setIntegral_eq_integral_of_ae_compl_eq_zero
    (h0.mono fun x hx hn => by simp [kineticDensity,(hx hn).2,project])

lemma torus_below (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    {p : Space d} (hl : W ≤ l.val) (hs : ∀ x ∈ support (whole d) F, ∀ i, |x i-p i| ≤ W/8) :
    cost (periodic d l) j ≤ cost (whole d) j := by
  obtain ⟨_,_,he⟩ := ((theorem_1_2 d).1 j hj).1 F hf
  let z : Space d := WithLp.toLp 2 fun i => p i - l.val/2
  have h := shift_minimizes hf he.symm z
  have ht : ∀ᵐ x ∂volume, x ∈ phase (shift F z) → x ∈ halfCell d l 0 := by
    filter_upwards [(measurePreserving_add_right (volume : Measure (Space d)) z).quasiMeasurePreserving.ae
      he.symm] with x hx
    intro hxx i
    have ha := abs_le.mp (hs (x+z) ((show x+z ∈ phase F ↔ x+z ∈ support (whole d) F from
      Iff.of_eq hx).mp hxx) i)
    simp only [PiLp.add_apply,z,PiLp.toLp_apply] at ha
    simp only [Pi.zero_apply,Int.cast_zero,zero_mul,zero_add,Set.mem_Ioc]
    constructor <;> linarith [l.property]
  obtain ⟨hc,hv⟩ := supported_fold h.1 ht
  exact (cost_le hc).trans_eq (hv.trans h.2)

end Size

end HubbardRegion
