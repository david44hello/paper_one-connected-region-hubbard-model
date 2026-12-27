-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Compare

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable {H K : Field d (Space d) j} {W : ℕ → Field d X j}

lemma drop_impossible [TopologicalSpace X] [OpensMeasurableSpace X]
    (hd : Atlas D R) (hs : Tendsto s atTop (𝓝[>] 0)) (hpos : ∀ n, 0 < s n)
    (hb : ∀ n, s n ≤ R) (hf : Minimizes D F) (hw : ∀ n, Change D (s n) F (W n))
    (hh : Square (ballVol d) H) (hk : Square (ballVol d) K)
    (hl : strongH1Ball (fun n => blown D F (s n)) H)
    (hm : strongH1Ball (fun n => blown D (W n) (s n)) K)
    (hp : ∀ᵐ x ∂ballVol d, x ∈ phase H) (he : ∀ᵐ x ∂ballVol d, kineticDensity H x = flatCost H x)
    (hdrop : dirichlet (ballVol d) K < dirichlet (ballVol d) H) : False := by
  let S := fun n => blown D F (s n)
  let T := fun n => blown D (W n) (s n)
  have hS (n) : Square (ballVol d) (S n) := square_scaled hd (hpos n) (hb n) hf.1.1.1
  have hT (n) : Square (ballVol d) (T n) := square_scaled hd (hpos n) (hb n) (hw n).sobolev
  obtain ⟨c,hc,hcl⟩ := lower_witness (D := localGeometry d) (S := S) hh hS hl hp he
  have hdir := dirichlet_limit hk hT hm
  have hvol := vacant_limit (strong_field_weak hl hS hh) hp
  have hgram := gap_limit hl hm hS hT hh hk
  have hz := (tendsto_nhdsWithin_iff.mp hs).1
  have hg := (hz.pow 2).mul hgram
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hg
  have hsmall := (hz.pow d.toNat).mul hg
  rw [mul_zero] at hsmall
  have ht := (((hdir.sub hc).add ((hg.const_mul 2).mul_const (kinetic D F))).add
    (hvol.const_mul (exchangeDensity d.toNat)))
  simp only [mul_zero,zero_mul,add_zero] at ht
  obtain ⟨n,hn,hn',hn''⟩ := ((ht.eventually_lt_const (sub_neg.mpr hdrop)).and
    ((hdir.eventually_lt hc hdrop).and (hsmall.eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)))).exists
  exact hn.not_ge (no_drop hd (hpos n) (hb n) hf (hw n) (hcl n) hn' hn''.le)

end Touch

end HubbardRegion
