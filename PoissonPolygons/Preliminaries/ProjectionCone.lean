module
public import PoissonPolygons.Preliminaries.LocalCap
public import PoissonPolygons.Preliminaries.Restricted

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section
open Body Config

/-- Sine coefficients for a short arc. Divide by the positive sine of
the angular width to get the nonnegative linear combination. -/
theorem proj_sine (a b t : ℝ) (z : Plane) :
    sin (b-a) * proj t z = sin (b-t) * proj a z + sin (t-a) * proj b z := by
  rw [VisibleArc.proj_turn a t,VisibleArc.proj_turn a b,
    show b-t = (b-a)-(t-a) by ring, sin_sub (b-a) (t-a)]
  ring

theorem proj_endpoint {a b t : ℝ} (hab : a < b) (hs : b < a + π)
    (ht : t ∈ Icc a b) {p z : Plane} (h : proj t p ≤ proj t z) :
    proj a p ≤ proj a z ∨ proj b p ≤ proj b z := by
  rcases ht.1.eq_or_lt with rfl|hl
  · exact Or.inl h
  rcases ht.2.eq_or_lt with rfl|hr
  · exact Or.inr h
  have hc := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  have he := mul_le_mul_of_nonneg_left h hc.le
  rw [proj_sine a b t p,proj_sine a b t z] at he
  by_contra! hn
  exact he.not_gt (add_lt_add
    (mul_lt_mul_of_pos_left hn.1 (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (by linarith)))
    (mul_lt_mul_of_pos_left hn.2 (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith))))

theorem depth_mono_proj (K : Body) (a : Angle) {x y : Plane} (h : proj a x ≤ proj a y) :
    depth a K y ≤ depth a K x :=
  measureReal_mono (fun _ hz => ⟨h.trans hz.1,hz.2⟩) (cut_finite a K (proj a x))

def enlargement (H₀ : ℝ) := max 1 (H₀ * (1 + H₀))

theorem enlargement_ge (H₀ : ℝ) : 1 ≤ enlargement H₀ := le_max_left _ _

/-- Precisely the uniform two-sided depth conclusion of Lemma 2.1. -/
def DepthComparison (H₀ : ℝ) : Prop :=
  ∀ (K : Body) (hv : 2 ≤ K.V) (a b : ℝ), a < b → b < a + π → Pardon.Half K hv a b →
    ∀ p ∈ K.carrier, depth b K p ≤ H₀ * (1 + depth a K p) ∧
      depth a K p ≤ H₀ * (1 + depth b K p)

theorem depthComparison_exists (h36 : Pardon.Lemma36) (h37 : Pardon.Lemma37)
    (hs : Pardon.StandardPosition) (h67 : Pardon.Equation67) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ DepthComparison H₀ :=
  Pardon.lemma21_depth h36 h37 hs h67

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)
variable (i : Fin d.m) {H₀ : ℝ} {s : K.States}

theorem depth_enlarge (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    {p z : Plane} (hp : p ∈ K.carrier) (hz : z ∈ K.carrier)
    {θ : Angle} (ht : θ ∈ d.J i) (h : proj θ p ≤ proj θ z) :
    depth (d.a i) K z ≤ enlargement H₀ * (1 + depth (d.a i) K p) := by
  obtain ⟨t,ht,rfl⟩ := ht
  obtain ⟨hab,hba,hhalf⟩ := d.step i
  have hr := (depth_bounds (d.a i) K p).1
  rcases proj_endpoint hab hba ht h with ha|hb
  · exact (depth_mono_proj K _ ha).trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (enlargement_ge H₀)))
  have cmp := hc K hV _ _ hab hba hhalf
  have h' := (depth_mono_proj K _ hb).trans (cmp p hp).1
  refine (cmp z hz).2.trans ?_
  calc
    _ ≤ H₀ * (1 + H₀) * (1 + depth (d.a i) K p) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) h₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Closed caps, including boundary ties. Any original maximizing point works. -/
theorem localCap_of_above (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hs : s.val.pts.Nonempty) {z : Plane} (hz : z ∈ K.carrier)
    {θ : Angle} (ht : θ ∈ d.J i) (h : support (s.val.pts : Set Plane) θ ≤ proj θ z) :
    z ∈ localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val) := by
  obtain ⟨p,hp,he⟩ := support_attained s.val.pts.finite_toSet.isCompact
    (Finset.coe_nonempty.mpr hs) (d.a i)
  rw [minDepth_support K (d.a i) (s := s.val) hp he]
  exact ⟨hz,d.depth_enlarge i h₀ hc (s.property hp) hz ht
    ((le_support s.val.pts.finite_toSet.isCompact hp θ).trans h)⟩

end Body.Division
end
end PoissonPolygons
