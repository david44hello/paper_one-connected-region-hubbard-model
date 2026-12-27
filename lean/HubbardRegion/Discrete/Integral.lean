-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Mesh
public import HubbardRegion.Discrete.Line

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}

variable {E : Type} [NormedAddCommGroup E] {f : V → E} {T : Finset V}

def Off (T : Finset V) (f : V → E) := ∀ z, z ∉ T → f z = 0

omit [AddCommGroup V] [AddCommGroup X] [MeasurableSpace X] in
lemma sum_cells (loc : X → V) (h : Off T f) :
    (fun x => f (loc x)) = fun x => ∑ z ∈ T, {y | loc y = z}.indicator (fun _ => f z) x := by
  classical
  funext x
  by_cases hx : loc x ∈ T
  · simp [Set.indicator,hx]
  simp [Set.indicator,hx,h _ hx]

lemma Mesh.finite (h : Mesh D R loc e) (z : V) : D.vol {x | loc x = z} ≠ ⊤ := by
  rw [h.volume]; exact ENNReal.ofReal_ne_top

lemma Mesh.mem (h : Mesh D R loc e) (hf : Off T f) (p : ℝ≥0∞) :
    MemLp (fun x => f (loc x)) p D.vol := by
  rw [sum_cells loc hf]
  exact memLp_finsetSum _ fun z _ =>
    memLp_indicator_const p (h.meas z).nullMeasurableSet (f z) (.inr (h.finite z))

variable [NormedSpace ℝ E] [CompleteSpace E]

lemma Mesh.integral_le (h : Mesh D R loc e) (hf : Off T f) {μ : Measure X} (hm : μ ≤ D.vol) :
    (∫ x, f (loc x) ∂μ) = ∑ z ∈ T, μ.real {x | loc x = z} • f z := by
  have hi (z : V) : Integrable ({x | loc x = z}.indicator (fun _ => f z)) μ :=
    memLp_one_iff_integrable.mp ((memLp_indicator_const 1
      (h.meas z).nullMeasurableSet (f z) (.inr (h.finite z))).mono_measure hm)
  rw [sum_cells loc hf,integral_finsetSum _ (fun z _ => hi z)]
  exact Finset.sum_congr rfl fun z _ => integral_indicator_const _ (h.meas z)

lemma Mesh.integral (h : Mesh D R loc e) (hf : Off T f) :
    (∫ x, f (loc x) ∂D.vol) = (R^d.toNat)⁻¹ • ∑ z ∈ T, f z := by
  have hr := h.pos
  rw [h.integral_le hf le_rfl,Finset.smul_sum]
  simp only [Measure.real,h.volume,ENNReal.toReal_ofReal (show 0 ≤ (R^d.toNat)⁻¹ by positivity)]

lemma Mesh.scaled_integral (h : Mesh D R loc e) (hf : Off T f) :
    (∫ x, R^d.toNat • f (loc x) ∂D.vol) = ∑ z ∈ T, f z := by
  have hr := h.pos
  rw [integral_smul,h.integral hf,smul_inv_smul₀ (by positivity : R^d.toNat ≠ 0)]

def scaled (d : Dim) (R : ℝ) (loc : X → V) (u : V → Spinor) (x : X) :=
  Real.sqrt (R^d.toNat) • u (loc x)

lemma scaled_norm (h : Mesh D R loc e) (u : V → Spinor) (x : X) :
    ‖scaled d R loc u x‖^2 = R^d.toNat * ‖u (loc x)‖^2 := by
  have hr := h.pos
  simp [scaled,norm_smul,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ R^d.toNat)]

lemma scaled_mem (h : Mesh D R loc e) {u : V → Spinor} (hu : Off T u) :
    MemLp (scaled d R loc u) 2 D.vol :=
  (h.mem hu 2).const_smul (Real.sqrt (R^d.toNat))

lemma scaled_gram (h : Mesh D R loc e) {u : Fin j → V → Spinor}
    (hu : Family K u) (i k : Fin j) :
    (∫ x, ⟪scaled d R loc (u i) x,scaled d R loc (u k) x⟫_ℂ ∂D.vol) =
      if i = k then 1 else 0 := by
  have hr := h.pos
  have hf : Off K.sites (fun z => ⟪u i z,u k z⟫_ℂ) :=
    fun z hz => by simp [hu.off i z hz]
  rw [← hu.ortho,← h.scaled_integral hf]
  apply integral_congr_ae
  filter_upwards with x
  unfold scaled
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (u i _),
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ (u k _),inner_smul_real_left,inner_smul_real_right,smul_smul,← sq,
    Real.sq_sqrt (by positivity : 0 ≤ R^d.toNat)]


def occupied (K : Kernel V) (loc : X → V) := {x | loc x ∈ K.sites}

omit [AddCommGroup V] [AddCommGroup X] [MeasurableSpace X] in
lemma occupied_union (K : Kernel V) (loc : X → V) :
    occupied K loc = ⋃ z ∈ K.sites, {x | loc x = z} := by
  ext x
  simp [occupied]

lemma Mesh.occupied_meas (h : Mesh D R loc e) (K : Kernel V) :
    MeasurableSet (occupied K loc) := by
  rw [occupied_union]
  exact Finset.measurableSet_biUnion _ fun _ _ => h.meas _

lemma Mesh.occupied_volume (h : Mesh D R loc e) (K : Kernel V) :
    D.vol (occupied K loc) = ENNReal.ofReal ((K.sites.card:ℝ)/R^d.toNat) := by
  have hd : Set.PairwiseDisjoint (↑K.sites : Set V) (fun z => {x | loc x = z}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun _ hx hy => hxy (Eq.trans (Eq.symm hx) hy)
  rw [occupied_union,measure_biUnion_finset hd (fun z _ => h.meas z)]
  simp only [h.volume,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (K.sites.card:ℝ)),ENNReal.ofReal_natCast]

end Discrete

end HubbardRegion
