-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Estimate
public import HubbardRegion.Size.Reduction
public import HubbardRegion.Connected

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large

variable {d : Dim} {j : ℕ} {W : ℝ}

theorem large_cluster (hj : 1 ≤ j) (hw : Fits d j W) : Size.LargeCluster d j W := by
  intro t ρ ht hp he ζ hζ
  have hW : 0 < W := by linarith [hw.1]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨g,hg,hgap⟩ := penalty (theorem_1_2 d).2 j hj
  obtain ⟨τ,hτ,htg,hc⟩ := choose_price hj hw (by positivity : 0 < ζ/4) hg
  let K := 1 + cost (whole d) 1 + g + 2*τ
  have hK : 0 < K := by
    have h₁ := cost_nonnegative (whole d) 1
    unfold K
    positivity
  let u := τ * ζ / 4
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨A,B,h⟩ := estimate hj hW hτ htg hgap (by positivity : 0 < ζ/4) hc
    (by positivity : 0 < u / (2*j)) (by positivity : 0 < u/K)
  obtain ⟨n,⟨ha,hb⟩,hy⟩ := (((ht.1.eventually (eventually_ge_atTop A)).and
    (ht.2.eventually (eventually_ge_atTop B))).and
    (he.eventually_lt_const (lt_add_of_pos_right _ hu))).exists
  have hz := h _ ha hb (ρ n) (hp n)
  have hγ : 2 * (u / (2*j)) * j = u := by field_simp
  rw [hγ,mul_div_cancel₀ u hK.ne'] at hz
  refine ⟨n,le_of_mul_le_mul_left ?_ hτ⟩
  unfold u at hz hy
  linarith only [hz,hy]

end Large

/-- Theorem 1.5. The continuum size estimate and the two lattice conclusions
share one constant, with the volume condition on the Hubbard conclusion. -/
theorem theorem_1_5 (d : Dim) : SizeTheorem d := by
  obtain ⟨C,hC,h⟩ := proposition_3_1 d
  have hC' : 0 < max 24 (4*C) := by positivity
  exact Size.from_size_and_large hC'
    (Size.enlarge h ((by linarith : C ≤ 4*C).trans (le_max_right _ _)))
    fun j hj => Large.large_cluster hj (Large.fits hC h hj)

end HubbardRegion
