module
public import PardonAudit.GrowthClosure
public import PardonAudit.Repair
public import PardonAudit.SweepWedge

/-! # The angular sweep for a bounded, possibly nonclosed convex set -/
open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

namespace Sweep

variable (K : Body) (hv : 2 ≤ K.V) {S : Set Plane}

/-- Area one is an interior cut. The general closure result therefore
gives equality of the chord diameters even for nonclosed convex sets. -/
theorem chord_closure (h : 1 < K.V) (hc : Convex ℝ S) (he : K.carrier = closure S)
    (hi : interior K.carrier = interior S)
    (ha : ∀ (a : Angle) (p : Plane), areaAt S p a = depth a K p)
    (hV : K.V = volume.real S) (a : Angle) :
    chordLength S (exp (-1)) a = length K h a := by
  have hh : exp (-volume.real S) < exp (-1) := exp_lt_exp.mpr (by linarith)
  have hl : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨u,hu,hu',_,hd⟩ := Growth.coordinate hc he hi ha hV a hh hl.le
  rw [log_exp,neg_neg] at hu'
  have heq : u = K.level a (unit K h) :=
    (level_exists_unique a K (unit K h).property).choose_spec.2 u ⟨hu,hu'⟩
  rw [heq] at hd
  exact hd hl

theorem cap_closure (ha : K.carrier =ᵐ[volume] S)
    (hd : ∀ (a : Angle) (p : Plane), areaAt S p a = depth a K p)
    {p : Plane} (hp : p ∈ K.carrier) {t : ℝ} (h : A S p t = 1) :
    cap (outward t) K (one K hv) =ᵐ[volume] C S (outward t) p := by
  have hl : proj (outward t) p = K.level (outward t) (K.oneArea hv) :=
    (level_exists_unique (outward t) K (K.oneArea hv).property).choose_spec.2 _
      ⟨mem_image_of_mem _ hp,(hd _ _).symm.trans h⟩
  change cut (outward t) K (K.level (outward t) (K.oneArea hv)) =ᵐ[volume] _
  rw [← hl]
  filter_upwards [ha] with z hz
  exact propext (and_congr Iff.rfl (iff_of_eq hz))

theorem mass_closure (hc : Convex ℝ S) (he : K.carrier = closure S)
    (hi : interior K.carrier = interior S)
    (ha : ∀ (a : Angle) (p : Plane), areaAt S p a = depth a K p)
    (hV : K.V = volume.real S) (a b : ℝ) :
    (tangentMeasure S).real (arcSet a b) = K.arcMass hv (a+π/2) (b+π/2) := by
  rw [tangentMeasure_eq]
  simp only [mass,chord_closure K (by linarith : 1 < K.V) hc he hi ha hV]
  rfl

end Sweep

/-- Pardon (5.2) with strict bounds independent of the convex set and
the entire chain. Translating both tangent lifts preserves the angular span. -/
theorem equation52_of_bounds (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ MassBounds c C) :
    Equation52 := by
  obtain ⟨c,D,hc,hD,h⟩ := h
  refine ⟨c/2,c+D,by positivity,by linarith,?_⟩
  intro S hs hv γ hγ i
  obtain ⟨K,he,hV,hi,ha⟩ := Growth.close_body hs (by linarith)
  have hvK : 2 ≤ K.V := hv.trans_eq hV.symm
  have hae : K.carrier =ᵐ[volume] S := by
    rw [he]
    exact closure_ae_eq_of_null_frontier (hs.2.addHaar_frontier _)
  have sub : S ⊆ K.carrier := by rw [he]; exact subset_closure
  obtain ⟨hl,hu,x,hx,y,hy,h₁,h₂,hm⟩ := hγ i
  have ht : Adjacent K hvK (γ i + π/2) (γ (i+1) + π/2) := by
    refine ⟨by linarith,by linarith,?_⟩
    have hc' := (Sweep.cap_closure K hvK hae ha (sub hx) h₁).inter
      (Sweep.cap_closure K hvK hae ha (sub hy) h₂)
    exact (congrArg ENNReal.toReal (measure_congr hc')).trans hm
  rw [Sweep.mass_closure K hvK hs.2 he hi ha hV]
  obtain ⟨ha',hb'⟩ := h K hvK _ _ ht
  exact ⟨lt_of_lt_of_le (by linarith) ha',lt_of_le_of_lt hb' (by linarith)⟩

end
end PoissonPolygons.Pardon
