-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Marginal
public import HubbardRegion.Connected

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
open Discrete Pieces
attribute [local instance] points_borel law_borel
variable {d : Dim} {j : ℕ} {l : Period} {s : Sample} {t : ℕ → Sample}
  {P : Law d l j} {K : Kernel (Sites d s)}

lemma component (hj : 1 ≤ j) {ρ : Torus d l → ℝ}
    (hp : symmetricLaw P) (hi : intensity P =
      (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hr : Integrable ρ (periodic d l).vol) (hn : ∀ x, 0 ≤ ρ x)
    (hm : (∫ x, ρ x ∂(periodic d l).vol) = (j:ℝ))
    {F : Field d (Torus d l) j} (hf : Minimizes (periodic d l) F)
    (ha : {x | 0 < ρ x} =ᵐ[(periodic d l).vol] phase F) :
    Component P ∧ region P =ᵐ[(periodic d l).vol] phase F := by
  have he : region P = support (periodic d l) F := identify_support P ρ hr hn hi _ ha.symm
  obtain ⟨_,hc,hs⟩ := ((theorem_1_2 d).1 j hj).2 l F hf
  have hs' : region P =ᵐ[(periodic d l).vol] phase F := by rw [he]; exact hs
  have hpos : ∀ᵐ x ∂(periodic d l).vol.restrict (region P), 0 < ρ x := by
    rw [ae_restrict_iff' (show MeasurableSet (region P) from Measure.isClosed_support.measurableSet)]
    filter_upwards [hs'.trans ha.symm] with x hx hx'
    exact hx ▸ hx'
  exact ⟨⟨hp,by rwa [he],point_support P,⟨ρ,hr,Eventually.of_forall hn,hm,hi,hpos⟩,F,hf,he.symm⟩,hs'⟩

def sitesRegion (l : Period) (K : Kernel (Sites d s)) :=
  occupied K (plocate d l s.L)

def predicted (l : Period) (K : Kernel (Sites d s)) (g : C(Torus d l,ℝ)) :=
  exchangeDensity d.toNat * ∫ x in (sitesRegion (s := s) (d := d) l K)ᶜ, g x ∂(periodic d l).vol

variable {K' : ∀ n, Kernel (Sites d (t n))} {P' : ℕ → Law d l j}

theorem identify (hj : 1 ≤ j) (h : Tendsto (fun n => (t n).L) atTop atTop)
    (hk : ∀ n, AdmissibleKernel (K' n))
    (hm : ∀ n, Marginal (s := t n) (K' n) (P' n))
    (hc : Tendsto (fun n => particleCount (K' n)) atTop (𝓝 (j:ℝ)))
    (hp : Tendsto P' atTop (𝓝 P))
    (hr : CompactConclusion (periodic d l) j (alpha d) (cost (periodic d l) j)
      (fun n => pdf (d := d) (s := t n) l (K' n))
      (fun n => sitesRegion (d := d) (s := t n) l (K' n))) :
    Component P ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ g : C(Torus d l, ℝ),
      Tendsto (fun n => predicted (s := t (k n)) l (K' (k n)) g)
        atTop (𝓝 (complement g P)) := by
  obtain ⟨k,ρ,F,hk',hi,hn,hl,hmass,_,_,_,_,_,_,he⟩ := hr
  obtain ⟨hf,ha,hs⟩ := he rfl rfl
  have hI := intensity_limit (t := t ∘ k) (K' := fun n => K' (k n)) (P' := P' ∘ k)
    (h.comp hk'.tendsto_atTop) (fun _ => hk _) (fun _ => hm _)
    (hc.comp hk'.tendsto_atTop) hl hi hn (hp.comp hk'.tendsto_atTop)
  obtain ⟨hcomp,heq⟩ := component hj (symmetry_limit (fun n => (hm n).1) hp) hI hi hn hmass hf ha
  refine ⟨hcomp,k,hk',fun g => ?_⟩
  have : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  have hA (n) : NullMeasurableSet (sitesRegion (d := d) (s := t (k n)) l (K' (k n)))
      (periodic d l).vol :=
    ((mesh_periodic d l (t (k n)).L).occupied_meas _).nullMeasurableSet
  have hh := set_test hA (Ortho.phase_nullMeasurable hf.1.1.1) hs g
  unfold complement
  rw [Measure.restrict_congr_set heq.compl]
  exact hh.const_mul _

end Mixture

end HubbardRegion
