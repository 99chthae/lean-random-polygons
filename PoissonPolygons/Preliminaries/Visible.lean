module
public import Mathlib.Tactic.Choose
public import PoissonPolygons.Preliminaries.VisibleBase
public import PoissonPolygons.Preliminaries.MovingCaps
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MeasureTheory Set Real Topology Filter
open scoped RealInnerProductSpace
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {s : Finset Plane} {z : Plane} {a b c d t : ℝ}

def polarCoord (v : Plane) : ℂ := ⟨v 0,v 1⟩

theorem polar_repr (v : Plane) :
    ‖polarCoord v‖ • normal ((polarCoord v).arg : Angle) = v := by
  ext i
  fin_cases i <;> simp [normal, polarCoord]

theorem exists_visible (hz : z ∉ convexHull ℝ (s : Set Plane)) : ∃ θ : Angle, Visible s z θ := by
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) s.finite_toSet.isClosed_convexHull hz
  let v := (InnerProductSpace.toDual ℝ Plane).symm f
  refine ⟨((polarCoord v).arg : Angle), fun p hp => ?_⟩
  have he (x : Plane) : f x = ‖polarCoord v‖ * proj ((polarCoord v).arg : Angle) x := by
    have hh : ⟪v,x⟫ = f x := InnerProductSpace.toDual_symm_apply
    rw [← hh]
    exact (congrArg (fun w : Plane => ⟪w,x⟫) (polar_repr v)).symm.trans
      (real_inner_smul_left _ _ _)
  have hl := (hf p (subset_convexHull ℝ (s : Set Plane) hp)).trans hu
  rw [he, he] at hl
  exact lt_of_mul_lt_mul_left hl (norm_nonneg _)

namespace VisibleArc

theorem lift_mem (h : VisibleArc s z a b)
    (hl : a - π ≤ t) (hu : t < a + π) (ht : Visible s z (t : Angle)) :
    t ∈ Ioo a b := by
  letI : Fact (0 < 2 * π) := ⟨by linarith [Real.pi_pos]⟩
  obtain ⟨u,⟨h1,h2⟩,he⟩ := (h.arc _).mp ht
  have eq : u = t := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := a-π)
    (x := u) (y := t) ⟨by linarith [Real.pi_pos], by linarith [h.short]⟩
    ⟨hl,by linarith⟩).mp he
  exact eq ▸ ⟨h1,h2⟩

theorem left_not (h : VisibleArc s z a b) : ¬ Visible s z (a : Angle) := by
  intro hv
  exact (lt_irrefl a) (h.lift_mem (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hv).1

theorem right_not (h : VisibleArc s z a b) : ¬ Visible s z (b : Angle) := by
  intro hv
  exact (lt_irrefl b) (h.lift_mem (by linarith [Real.pi_pos,h.lt]) h.short hv).2

theorem small_pos {r : ℝ} (hr : 0 < r) : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < r :=
  (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))

theorem initial_eq (h : VisibleArc s z a b) (θ : Angle) (hn : ¬ Visible s z θ)
    (hr : ∀ᶠ u : ℝ in 𝓝[>] 0, Visible s z (θ + (u : Angle))) : θ = (a : Angle) := by
  obtain ⟨u,⟨hu,hu'⟩,hv⟩ := ((small_pos pi_pos).and hr).exists
  obtain ⟨v,⟨h1,h2⟩,he⟩ := (h.arc _).mp hv
  have eq : θ = ((v-u : ℝ) : Angle) := by rw [Angle.coe_sub, he, add_sub_cancel_right]
  have hle : v-u ≤ a := by
    by_contra! hgt
    exact hn ((h.arc _).mpr ⟨v-u,⟨hgt,by linarith⟩,eq.symm⟩)
  have hge : a ≤ v-u := by
    by_contra! hlt
    obtain ⟨w,⟨hw,hw'⟩,hwv⟩ := ((small_pos (sub_pos.mpr hlt)).and hr).exists
    rw [eq, ← Angle.coe_add] at hwv
    have hmem := h.lift_mem (t := v-u+w) (by linarith) (by linarith [h.short]) hwv
    linarith [hmem.1]
  rw [eq,le_antisymm hle hge]


theorem inside (h : VisibleArc s z a b) {u : ℝ} (h1 : a < u) (h2 : u < b) :
    Visible s z (u : Angle) := (h.arc _).mpr ⟨u,⟨h1,h2⟩,rfl⟩

set_option maxHeartbeats 600000 in
theorem weak (h : VisibleArc s z a b) (ht : t ∈ Icc a b) :
    ∀ p ∈ s, proj (t : Angle) p ≤ proj (t : Angle) z := by
  intro p hp
  have hc (x : Plane) : Continuous (fun u : ℝ => proj (u : Angle) x) := by
    simp only [proj_eq]
    exact continuous_const.inner (Body.continuous_normal.comp Angle.continuous_coe)
  have he : closure (Ioo a b) ⊆ {u : ℝ | proj (u : Angle) p ≤ proj (u : Angle) z} :=
    closure_minimal (fun _ hu => (h.inside hu.1 hu.2 p hp).le) (isClosed_le (hc p) (hc z))
  rw [closure_Ioo h.lt.ne] at he
  exact he ht

theorem left_weak (h : VisibleArc s z a b) :
    ∀ p ∈ s, proj (a : Angle) p ≤ proj (a : Angle) z := h.weak ⟨le_rfl,h.lt.le⟩

theorem right_weak (h : VisibleArc s z a b) :
    ∀ p ∈ s, proj (b : Angle) p ≤ proj (b : Angle) z := h.weak ⟨h.lt.le,le_rfl⟩

theorem left_tie (h : VisibleArc s z a b) :
    ∃ p ∈ s, proj (a : Angle) p = proj (a : Angle) z := by
  by_contra! hne
  exact h.left_not fun p hp => lt_of_le_of_ne (h.left_weak p hp) (hne p hp)

theorem right_tie (h : VisibleArc s z a b) :
    ∃ p ∈ s, proj (b : Angle) p = proj (b : Angle) z := by
  by_contra! hne
  exact h.right_not fun p hp => lt_of_le_of_ne (h.right_weak p hp) (hne p hp)

theorem unique (h : VisibleArc s z a b) (h' : VisibleArc s z c d) :
    (a : Angle) = (c : Angle) ∧ (b : Angle) = (d : Angle) := by
  have ha := h'.initial_eq _ h.left_not (by
    filter_upwards [small_pos (sub_pos.mpr h.lt)] with u hu
    rw [← Angle.coe_add]
    exact h.inside (by linarith [hu.1]) (by linarith [hu.2]))
  refine ⟨ha,?_⟩
  rcases lt_trichotomy (b-a) (d-c) with hl|he|hg
  · have hh := h'.inside (u := c+(b-a)) (by linarith [h.lt]) (by linarith)
    rw [Angle.coe_add, Angle.coe_sub, ← ha, add_sub_cancel] at hh
    exact (h.right_not hh).elim
  · have hh := congrArg (fun u : ℝ => (u : Angle)) he
    simp only [Angle.coe_sub,ha,sub_left_inj] at hh
    exact hh
  · have hh := h.inside (u := a+(d-c)) (by linarith [h'.lt]) (by linarith)
    rw [Angle.coe_add, Angle.coe_sub, ha, add_sub_cancel] at hh
    exact (h'.right_not hh).elim

theorem proj_real (u : ℝ) (x : Plane) :
    proj (u : Angle) x = cos u * x 0 + sin u * x 1 := by
  simp [proj_eq, EuclideanSpace.inner_eq_star_dotProduct, normal, dotProduct, Fin.sum_univ_two]

theorem proj_turn (u t : ℝ) (x : Plane) :
    proj (t : Angle) x = cos (t-u) * proj (u : Angle) x +
      sin (t-u) * proj ((u+π/2 : ℝ) : Angle) x := by
  simp only [proj_real]
  conv_lhs => rw [show t = u + (t-u) by ring, cos_add, sin_add]
  rw [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  ring

theorem turn_diff {p : Plane} {u : ℝ} (he : proj (u : Angle) p = proj (u : Angle) z) (v : ℝ) :
    proj (v : Angle) z - proj (v : Angle) p =
      sin (v-u) * (proj ((u+π/2 : ℝ) : Angle) z - proj ((u+π/2 : ℝ) : Angle) p) := by
  rw [proj_turn u v z,proj_turn u v p,he]
  ring

theorem before (h : VisibleArc s z a b) {t : ℝ} (hl : a - π < t) (hu : t < a) :
    ∃ p ∈ s, proj (t : Angle) z < proj (t : Angle) p := by
  obtain ⟨p,hp,he⟩ := h.left_tie
  obtain ⟨v,hv,hv'⟩ := exists_between h.lt
  have hh := sub_pos.mpr (h.inside hv hv' p hp)
  rw [turn_diff he] at hh
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hv) (by linarith [h.short])
  have hd := pos_of_mul_pos_right hh hs.le
  refine ⟨p,hp,sub_neg.mp ?_⟩
  rw [turn_diff he]
  exact mul_neg_of_neg_of_pos (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)) hd

theorem after (h : VisibleArc s z a b) {t : ℝ} (hl : b < t) (hu : t < b + π) :
    ∃ p ∈ s, proj (t : Angle) z < proj (t : Angle) p := by
  obtain ⟨p,hp,he⟩ := h.right_tie
  obtain ⟨v,hv,hv'⟩ := exists_between h.lt
  have hh := sub_pos.mpr (h.inside hv hv' p hp)
  rw [turn_diff he] at hh
  have hs := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hv') (by linarith [h.short])
  have hd := neg_of_mul_pos_right hh hs.le
  refine ⟨p,hp,sub_neg.mp ?_⟩
  rw [turn_diff he]
  exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hd

end VisibleArc

/-- Lift an argument within one half-turn of a given reference angle. -/
def nearLift (m : ℝ) (θ : Angle) : ℝ := m + (θ - (m : Angle)).toReal

theorem nearLift_coe (m : ℝ) (θ : Angle) : (nearLift m θ : Angle) = θ := by
  rw [nearLift, Angle.coe_add, Angle.coe_toReal, add_sub_cancel]

theorem nearLift_bounds (m : ℝ) (θ : Angle) : m-π ≤ nearLift m θ ∧ nearLift m θ ≤ m+π := by
  obtain ⟨hl,hu⟩ := Angle.toReal_mem_Ioc (θ - (m : Angle))
  unfold nearLift
  constructor <;> linarith

theorem central_cos {u : ℝ} (hl : -(π + π/2) ≤ u) (hu : u ≤ π+π/2) :
    0 < cos u ↔ -(π/2) < u ∧ u < π/2 := by
  constructor
  · intro h
    constructor
    · by_contra! h'
      have hn := cos_nonpos_of_pi_div_two_le_of_le (x := -u) (by linarith) (by linarith)
      rw [cos_neg] at hn
      exact h.not_ge hn
    · exact lt_of_not_ge fun h' => h.not_ge (cos_nonpos_of_pi_div_two_le_of_le h' hu)
  · exact cos_pos_of_mem_Ioo

/-- All semicircles containing m admit lifts whose centers lie strictly
within π/2 of m. No direction may hit the branch cut in this chart. -/
theorem center_formula {p : Plane} {m : ℝ} (h : proj (m : Angle) p < proj (m : Angle) z) :
    ∃ c : ℝ, m - π/2 < c ∧ c < m + π/2 ∧
    (∀ u : ℝ, proj (u : Angle) z - proj (u : Angle) p =
      ‖polarCoord (z-p)‖ * cos (u-c)) ∧
    ∀ u : ℝ, m - π ≤ u → u ≤ m + π →
      (proj (u : Angle) p < proj (u : Angle) z ↔ c - π/2 < u ∧ u < c + π/2) := by
  let α : Angle := ((polarCoord (z-p)).arg : Angle)
  let c := nearLift m α
  have he (u : ℝ) : proj (u : Angle) z - proj (u : Angle) p =
      ‖polarCoord (z-p)‖ * cos (u-c) := by
    have hh : z-p = ‖polarCoord (z-p)‖ • normal (c : Angle) := by
      rw [show (c : Angle) = α from nearLift_coe m α]
      exact (polar_repr _).symm
    conv_lhs => rw [← map_sub, hh, map_smul, smul_eq_mul, VisibleArc.proj_real]
    rw [cos_sub]
    simp only [normal]
    simp
  have hm := sub_pos.mpr h
  rw [he] at hm
  have hpos := pos_of_mul_pos_right hm (norm_nonneg _)
  have hn := pos_of_mul_pos_left hm hpos.le
  obtain ⟨cl,cu⟩ := nearLift_bounds m α
  change m - π ≤ c at cl
  change c ≤ m + π at cu
  obtain ⟨h1,h2⟩ := (central_cos (u := m-c) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).mp hpos
  refine ⟨c,by linarith, by linarith, he, ?_⟩
  intro u hl hu
  rw [← sub_pos, he, mul_pos_iff_of_pos_left hn, central_cos (by linarith) (by linarith)]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

/-- Full dimension excludes every common projection level. -/
theorem not_all_tied (hfull : (interior (convexHull ℝ (insert z (s : Set Plane)))).Nonempty)
    (θ : Angle) (hall : ∀ p ∈ s, proj θ p = proj θ z) : False := by
  have hs : insert z (s : Set Plane) ⊆ {p | proj θ p = proj θ z} := by
    rintro p (rfl | hp)
    · rfl
    · exact hall p hp
  have hsub := convexHull_min hs (convex_hyperplane (proj θ).isLinear (proj θ z))
  have hp := isOpen_interior.measure_pos volume hfull
  exact hp.ne' (measure_mono_null (interior_subset.trans hsub) (level_null θ _))

/-- The weaker dimension condition includes the normal cone at a vertex,
where the remaining generators alone may be collinear. -/
theorem exists_visibleArc_insert
    (hfull : (interior (convexHull ℝ (insert z (s : Set Plane)))).Nonempty)
    (hz : z ∉ convexHull ℝ (s : Set Plane)) :
    ∃ a b, VisibleArc s z a b := by
  obtain ⟨θ,hθ⟩ := exists_visible hz
  let m := θ.toReal
  have hm : Visible s z (m : Angle) := by simpa [m] using hθ
  have hne : s.Nonempty := by
    by_contra hn
    exact not_all_tied hfull θ fun p hp => (hn ⟨p,hp⟩).elim
  have hc := fun p (hp : p ∈ s) => center_formula (hm p hp)
  choose! f hf using hc
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image f hne
  obtain ⟨q,hq,hmin⟩ := s.exists_min_image f hne
  have hs : f q < f p := by
    by_contra! hle
    apply not_all_tied hfull ((f p + π/2 : ℝ) : Angle)
    intro w hw
    have eq := le_antisymm (hmax _ hw) (hle.trans (hmin _ hw))
    have he := (hf w hw).2.2.1 (f p + π/2)
    rw [eq, add_sub_cancel_left, cos_pi_div_two, mul_zero] at he
    exact (sub_eq_zero.mp he).symm
  have h1 := (hf p hp).2.1
  have h2 := (hf q hq).1
  refine ⟨f p - π/2, f q + π/2, by linarith, by linarith, ?_⟩
  intro α
  constructor
  · intro hα
    obtain ⟨hl,hu⟩ := nearLift_bounds m α
    rw [← nearLift_coe m α] at hα
    exact ⟨nearLift m α, ⟨(((hf p hp).2.2.2 _ hl hu).mp (hα _ hp)).1,
      (((hf q hq).2.2.2 _ hl hu).mp (hα _ hq)).2⟩, nearLift_coe m α⟩
  · rintro ⟨u,⟨hl,hu⟩,rfl⟩ w hw
    exact ((hf w hw).2.2.2 u (by linarith) (by linarith)).mpr
      ⟨by linarith [hmax _ hw], by linarith [hmin _ hw]⟩

/-- Visibility of a point exterior to a full-dimensional polygon, L898–903. -/
theorem exists_visibleArc (hfull : (interior (convexHull ℝ (s : Set Plane))).Nonempty)
    (hz : z ∉ convexHull ℝ (s : Set Plane)) :
    ∃ a b, VisibleArc s z a b :=
  exists_visibleArc_insert (hfull.mono (interior_mono
    (convexHull_mono (subset_insert z (s : Set Plane))))) hz

end
end PoissonPolygons
