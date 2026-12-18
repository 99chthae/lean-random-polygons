module
public import PoissonPolygons.Preliminaries.Sides

open Real Set Filter Topology
noncomputable section
namespace PoissonPolygons
@[expose] public section

/-- Adjoining a single boundary point to an open half-space preserves convexity. -/
theorem convex_insert_strict (θ : Angle) (x : Plane) :
    Convex ℝ (insert x {p | proj θ p < proj θ x}) := by
  apply convex_iff_openSegment_subset.mpr
  rintro p hp q hq z ⟨a,b,ha,hb,hab,rfl⟩
  rcases hp with rfl|hp <;> rcases hq with rfl|hq
  · rw [← add_smul, hab, one_smul]
    exact mem_insert _ _
  · right
    change proj θ _ < proj θ _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change proj θ q < proj θ _ at hq
    nlinarith [mul_lt_mul_of_pos_left hq hb,congrArg (· * proj θ p) hab]
  · right
    change proj θ _ < proj θ _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change proj θ p < proj θ _ at hp
    nlinarith [mul_lt_mul_of_pos_left hp ha,congrArg (· * proj θ q) hab]
  · right
    exact (convex_halfSpace_lt (proj θ).isLinear _ ) hp hq ha.le hb.le hab

/-- All other points of the hull remain strictly below a unique maximizing generator. -/
theorem strict_hull_of_visible {s : Finset Plane} {x : Plane} {θ : Angle}
    (h : Visible (s.erase x) x θ) :
    ∀ y ∈ convexHull ℝ (s : Set Plane) \ {x}, proj θ y < proj θ x := by
  have sub : convexHull ℝ (s : Set Plane) ⊆ insert x {p | proj θ p < proj θ x} := by
    refine convexHull_min ?_ (convex_insert_strict θ x)
    intro p hp
    by_cases he : p = x
    · exact .inl he
    · exact .inr (h p (Finset.mem_erase.mpr ⟨he,hp⟩))
  exact fun _ hy => (sub hy.1).resolve_left hy.2

theorem extreme_of_visible {s : Finset Plane} {x : Plane} {θ : Angle} (hx : x ∈ s)
    (h : Visible (s.erase x) x θ) :
    x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ := by
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_diff_convexHull_diff]
  refine ⟨subset_convexHull ℝ _ hx,fun hn => ?_⟩
  exact lt_irrefl (proj θ x) (convexHull_min (fun y hy => strict_hull_of_visible h y hy)
    (convex_halfSpace_lt (proj θ).isLinear _) hn)

theorem extreme_not_mem_erase {s : Finset Plane} {x : Plane}
    (hx : x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ) :
    x ∉ convexHull ℝ (s.erase x : Set Plane) := by
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_diff_convexHull_diff] at hx
  refine fun hn => hx.2 (convexHull_mono ?_ hn)
  intro y hy
  exact ⟨subset_convexHull ℝ _ (Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1⟩

/-- The non-singleton exposed-face criterion for sides. -/
theorem sideNormal_iff_face (s : Finset Plane) (θ : Angle) :
    SideNormal s θ ↔
      {x ∈ convexHull ℝ (s : Set Plane) |
        proj θ x = support (convexHull ℝ (s : Set Plane)) θ}.Nontrivial := by
  rw [support_hull]
  constructor
  · rintro ⟨x,hx,y,hy,hne,he,hf⟩
    exact ⟨x,⟨subset_convexHull ℝ _ hx,he⟩,y,⟨subset_convexHull ℝ _ hy,hf⟩,hne⟩
  · rintro ⟨x,⟨hx,he⟩,y,⟨hy,hf⟩,hne⟩
    by_contra hn
    have hs : (s : Set Plane).Nonempty := convexHull_nonempty_iff.mp ⟨x,hx⟩
    obtain ⟨p,hp,hmax⟩ := support_attained s.finite_toSet.isCompact hs θ
    have hv : Visible (s.erase p) p θ := by
      intro q hq
      obtain ⟨hnp,hq⟩ := Finset.mem_erase.mp hq
      rw [hmax]
      exact (le_support s.finite_toSet.isCompact hq θ).lt_of_ne
        (fun eq => hn ⟨q,hq,p,hp,hnp,eq,hmax⟩)
    have uniq (z : Plane) (hz : z ∈ convexHull ℝ (s : Set Plane))
        (hz' : proj θ z = support (s : Set Plane) θ) : z = p := by
      by_contra hzp
      exact (strict_hull_of_visible hv z ⟨hz,hzp⟩).ne (hz'.trans hmax.symm)
    exact hne ((uniq x hx he).trans (uniq y hy hf).symm)

/-- The selected vertex becomes the unique supporting generator immediately
after the normal is passed in the positive direction. -/
def RightTurn (s : Finset Plane) (θ : Angle) (x : Plane) : Prop :=
  x ∈ s ∧ proj θ x = support (s : Set Plane) θ ∧
  ∀ᶠ t : ℝ in 𝓝[>] 0, Visible (s.erase x) x (θ + (t : Angle))

theorem RightTurn.unique {s : Finset Plane} {θ : Angle} {x y : Plane}
    (hx : RightTurn s θ x) (hy : RightTurn s θ y) : x = y := by
  by_contra h
  obtain ⟨t,ht,ht'⟩ := (hx.2.2.and hy.2.2).exists
  exact (ht y (Finset.mem_erase.mpr ⟨Ne.symm h,hy.1⟩)).not_ge
    (ht' x (Finset.mem_erase.mpr ⟨h,hx.1⟩)).le

theorem RightTurn.extreme {s : Finset Plane} {θ : Angle} {x : Plane}
    (hx : RightTurn s θ x) : x ∈ (convexHull ℝ (s : Set Plane)).extremePoints ℝ := by
  obtain ⟨t,ht⟩ := hx.2.2.exists
  exact extreme_of_visible hx.1 ht

theorem RightTurn.not_visible {s : Finset Plane} {θ : Angle} {x : Plane}
    (hx : RightTurn s θ x) (hs : SideNormal s θ) : ¬ Visible (s.erase x) x θ := by
  obtain ⟨y,hy,z,hz,hne,he,hf⟩ := hs
  intro hv
  by_cases h : y = x
  · exact (hv z (Finset.mem_erase.mpr ⟨by exact fun e => hne (h.trans e.symm),hz⟩)).ne
      (hf.trans hx.2.1.symm)
  · exact (hv y (Finset.mem_erase.mpr ⟨h,hy⟩)).ne (he.trans hx.2.1.symm)

theorem side_turn_exists {s : Finset Plane} {θ : Angle}
    (hn : SideNormal s θ) : ∃ x, RightTurn s θ x := by
  classical
  let F := s.filter (fun x => proj θ x = support (s : Set Plane) θ)
  have ne : F.Nonempty := by
    obtain ⟨x,hx,_,_,_,he,_⟩ := hn
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  obtain ⟨x,hx,hmax⟩ := F.exists_max_image (slopeAt θ) ne
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hx,he,(eventually_all_finset (s.erase x)).mpr ?_⟩
  intro y hy
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  have hle : proj θ y ≤ proj θ x := (le_support s.finite_toSet.isCompact hy _).trans_eq he.symm
  rcases hle.eq_or_lt with h|h
  · have hm := hmax y (Finset.mem_filter.mpr ⟨hy,h.trans he⟩)
    have hlt : slopeAt θ y < slopeAt θ x :=
      hm.lt_of_ne (fun eq => hne (proj_slope_inj h eq))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)] with t ht ht'
    rw [proj_add,proj_add,h,Angle.sin_coe]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hlt (sin_pos_of_pos_of_lt_pi ht ht')) _
  · have c (z : Plane) : Continuous (fun t : ℝ => proj (θ + (t : Angle)) z) := by
      simp only [proj_add, Angle.sin_coe, Angle.cos_coe]
      fun_prop
    have ev := (c y).continuousAt.eventually_lt (c x).continuousAt
      (show proj (θ + ((0 : ℝ) : Angle)) y < proj (θ + ((0 : ℝ) : Angle)) x by simpa using h)
    exact ev.filter_mono nhdsWithin_le_nhds

end
end PoissonPolygons
