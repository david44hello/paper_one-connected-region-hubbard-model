-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Pieces
public import HubbardRegion.Size.Uniform
public import HubbardRegion.Size.Continuum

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

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}

variable {y : Fin N → Space d} {t₀ : Fin N → ℝ}

lemma uniform_mono {W : ℝ} (h : UniformBounds D G V c) (hv : V ≤ W) :
    UniformBounds D G W c := by
  intro v he hm
  obtain ⟨h₁,h₂,h₃⟩ := h v he hm
  exact ⟨fun i => (h₁ i).trans hv,h₂.mono fun _ hx => hx.trans hv,h₃⟩

lemma pieces_mono {ok : ℝ → Prop} {W : ℝ} (hg : Competitor D G) (h : Pieces D G ok c 1 V)
    (hv : V ≤ W) : Pieces D G ok c 1 W := by
  intro n y t ht hd core total m hh hr
  refine (h n y t ht hd hh hr).trans (add_le_add (mul_le_mul_of_nonneg_right hv ?_)
    (mul_le_mul_of_nonneg_right hv ?_))
  · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (mass_le hg _ (by linarith))
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact Real.rpow_nonneg (by positivity) _

lemma atlas_any (d : Dim) (r : ℝ) : Atlas (whole d) r := by
  have h := whole_atlas d
  exact ⟨h.cont,h.onto,h.shift,fun _ => ⟨_,Density.euclidean _,Set.subset_univ _⟩⟩

lemma atlas_period (d : Dim) (l : Period) (hr : r ≤ l.val/4) : Atlas (periodic d l) r := by
  have h := torus_atlas d l
  refine ⟨h.cont,h.onto,h.shift,fun p => ?_⟩
  obtain ⟨U,hd,hu⟩ := big_chart p l
  exact ⟨U,hd,(Metric.ball_subset_ball hr).trans hu⟩

/-- The regularity constants and the cutting estimate only need a comparison
with smaller hole counts. The induction closes that comparison on the torus. -/
theorem geometry_of_bounds (hb : Bounds d c C) : GeometricEstimates d := by
  obtain ⟨b,V,hb₁,hv,h⟩ := local_regular hb
  obtain ⟨K,_,hK⟩ := shell_cut d
  let W := max V (cutFactor d (Real.pi/2*K) V c b C)
  have hw : 0 < W := lt_max_of_lt_left hv
  have hu : V ≤ W := le_max_left _ _
  have hp : LocalCut d b 1 W := by
    intro j hj
    letI : NeZero j := ⟨by omega⟩
    obtain ⟨hh,ht⟩ := h j hj
    constructor
    · intro F hf
      obtain ⟨hs,ha,_⟩ := hh F hf
      exact ⟨hs,pieces_mono hf.1 (pieces_of_refill hb hK (whole_refill d j) hf ha hb₁
        (fun r _ => atlas_any d r)) (le_max_right _ _)⟩
    intro l hl hi T hT
    obtain ⟨hs,ha,_⟩ := ht l hl hi T hT
    exact ⟨hs,pieces_mono hT.1 (pieces_of_refill hb hK hi hT ha hb₁
      (fun r hr => atlas_period d l hr)) (le_max_right _ _)⟩
  obtain ⟨c₀,h₀,hp',hi⟩ := uniform_increment hb₁ one_pos hw hp
  obtain ⟨δ,M,hd,hm,hδ⟩ := density_of_cut h₀ hb₁ one_pos hw hp'
  refine ⟨c₀,b,W,1,δ,M,h₀,hb₁,hw,one_pos,hd,hm,?_⟩
  intro j hj
  obtain ⟨hh,ht⟩ := h j hj
  refine ⟨fun F hf => ⟨uniform_mono (hh F hf).2.2 hu,((hp' j hj).1 F hf).2,
    (hδ j hj).1 F hf⟩,fun l T hT => ⟨?_,(hδ j hj).2 l T hT⟩⟩
  intro hl
  obtain ⟨hl',hinc,_⟩ := hi j hj l hl
  exact ⟨uniform_mono (ht l hl' hinc T hT).2.2 hu,((hp' j hj).2 l T hT hl).2⟩

theorem continuum_of_bounds (hb : Bounds d c C) : ∃ B, 0 < B ∧ ContinuumSize d B :=
  continuum_of_geometry hb (geometry_of_bounds hb)

end Size

end HubbardRegion
