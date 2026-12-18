module
public import PardonAudit.CapFrame
public import PardonAudit.CapControl

/-! # Comparing directional cap volumes in a finite dimensional real normed space -/
open MeasureTheory Set Module AffineMap
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.CapDepth
@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}

variable {u w : E →L[ℝ] ℝ} {a b s τ : ℝ}

def cap (S : Set E) (u : E →L[ℝ] ℝ) (a : ℝ) := {x | a ≤ u x} ∩ S

def depth (S : Set E) (u : E →L[ℝ] ℝ) (p : E) := μ.real (cap S u (u p))

theorem compact_bound (hd : 0 < finrank ℝ E) (hc : IsCompact S) (hv : Convex ℝ S)
    (hu : u ≠ 0) (hw : w ≠ 0) (hs : s ∈ Ioo 0 (μ.real S)) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hU : μ.real (cap S u a) = s) (hW : μ.real (cap S w b) = s)
    (ho : τ*s ≤ μ.real (cap S u a ∩ cap S w b)) (p : E) (hp : p ∈ S) :
    depth μ S w p ≤ factor (finrank ℝ E) τ ^ (2*finrank ℝ E) * max s (depth μ S u p) := by
  obtain ⟨f,hf,zf,F,F'⟩ := cap_frame μ hc hv hu (hs.1.trans_eq hU.symm) (hU.trans_lt hs.2)
  obtain ⟨g,hg,zg,G,G'⟩ := cap_frame μ hc hv hw (hs.1.trans_eq hW.symm) (hW.trans_lt hs.2)
  have he : below S f 1 = cap S u a := by ext x; simp [below,cap,F]
  have he' : below S g 1 = cap S w b := by ext x; simp [below,cap,G]
  rw [← he] at hU ho
  rw [← he'] at hW ho
  have B := factor_ge hd ht
  have fg := extend_control hv zf hg B (on_cap μ hd hc hv hg ht hs.1 hU ho)
  rw [inter_comm] at ho
  have gf := extend_control hv zg hf B (on_cap μ hd hc hv hf ht hs.1 hW ho)
  have h := volume_control μ hc hv zf B fg gf p hp
  rw [hU,show below S g (g p) = cap S w (w p) by ext x; simp [below,cap,G'],
    show below S f (f p) = cap S u (u p) by ext x; simp [below,cap,F']] at h
  exact h

/-- Both comparisons, for any two nonzero continuous linear functionals.
The common cap volume and overlap fraction are arbitrary. No closedness,
smoothness or exposed-point hypothesis is imposed. -/
theorem compare_depths (hd : 0 < finrank ℝ E) (hb : Bornology.IsBounded S) (hv : Convex ℝ S)
    (hu : u ≠ 0) (hw : w ≠ 0) (hs : s ∈ Ioo 0 (μ.real S)) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hU : μ.real (cap S u a) = s) (hW : μ.real (cap S w b) = s)
    (ho : τ*s ≤ μ.real (cap S u a ∩ cap S w b)) (p : E) (hp : p ∈ S) :
    depth μ S w p ≤ factor (finrank ℝ E) τ ^ (2*finrank ℝ E) * max s (depth μ S u p) ∧
    depth μ S u p ≤ factor (finrank ℝ E) τ ^ (2*finrank ℝ E) * max s (depth μ S w p) := by
  have hV : μ.real (closure S) = μ.real S :=
    congrArg ENNReal.toReal (measure_congr (closure_ae μ hv))
  have hs' : s ∈ Ioo 0 (μ.real (closure S)) := hV.symm ▸ hs
  have hu' : μ.real (cap (closure S) u a) = s :=
    (closure_inter_real μ hv _).trans hU
  have hw' : μ.real (cap (closure S) w b) = s :=
    (closure_inter_real μ hv _).trans hW
  have hoe : τ*s ≤ μ.real (cap (closure S) u a ∩ cap (closure S) w b) := by
    refine ho.trans_eq (congrArg ENNReal.toReal (measure_congr ?_))
    filter_upwards [closure_ae μ hv] with x hx
    simp only [cap]
    exact propext (and_congr (and_congr Iff.rfl (iff_of_eq hx.symm))
      (and_congr Iff.rfl (iff_of_eq hx.symm)))
  have he (v : E →L[ℝ] ℝ) : depth μ (closure S) v p = depth μ S v p :=
    closure_inter_real μ hv _
  rw [← he,← he]
  exact ⟨compact_bound μ hd hb.isCompact_closure hv.closure hu hw hs' ht hu' hw' hoe p
    (subset_closure hp),compact_bound μ hd hb.isCompact_closure hv.closure hw hu hs' ht hw' hu'
      (by rw [inter_comm];exact hoe) p (subset_closure hp)⟩
end
end PoissonPolygons.CapDepth
