module
public import PardonAudit.Sweep
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body Growth

variable (K : Body) (hv : 1 < K.V)


/-- A radial point measured along the directed cutting line. -/
def ray (p : Plane) (r t : ℝ) := p + r • normal ((t+π/2 : ℝ):Angle)

theorem ray_proj (p : Plane) (r t u : ℝ) :
    proj (u : Angle) (ray p r t) = proj (u : Angle) p + r * sin (u-t) := by
  rw [ray,map_add,map_smul,smul_eq_mul]
  congr 2
  rw [VisibleArc.proj_real]
  simp [normal,Angle.cos_add,Angle.sin_add,sin_sub]
  ring

theorem ray_repr {t : ℝ} {x p : Plane} (he : proj (t:Angle) x = proj (t:Angle) p) :
    ray p (side (t:Angle) x - side (t:Angle) p) t = x := by
  have hh : proj (t:Angle) (ray p (side (t:Angle) x - side (t:Angle) p) t) = proj (t:Angle) x := by
    simp [ray_proj,he]
  apply dist_eq_zero.mp
  rw [side_distance hh]
  unfold side
  rw [← Angle.coe_add,ray_proj,add_sub_cancel_left,sin_pi_div_two]
  simp

private theorem triangle_loss {u v : ℝ} {p x y : Plane}
    (hp : p ∈ K.carrier) (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hu : g K hv u p = 0) (hv' : g K hv v p = 0)
    (hx₁ : 0 ≤ g K hv u x) (hx₂ : g K hv v x ≤ 0)
    (hy₁ : 0 ≤ g K hv u y) (hy₂ : g K hv v y ≤ 0) :
    |cross2 (x-p) (y-p)| ≤ 2 * loss K hv u v := by
  let S := U K hv u ∩ {z | proj (v:Angle) z ≤ K.level v (unit K hv)}
  have hm (z : Plane) (hz : z ∈ K.carrier) (h₁ : 0 ≤ g K hv u z) (h₂ : g K hv v z ≤ 0) :
      z ∈ S := ⟨⟨sub_nonneg.mp h₁,hz⟩,sub_nonpos.mp h₂⟩
  have hc : Convex ℝ S := ((convex_halfSpace_ge (proj (u:Angle)).isLinear _).inter
    K.convex).inter (convex_halfSpace_le (proj (v:Angle)).isLinear _)
  have he : loss K hv u v = volume.real S := by
    apply measureReal_congr
    have hn : ∀ᵐ z : Plane ∂volume, proj (v:Angle) z ≠ K.level v (unit K hv) :=
      ae_iff.mpr (by simpa using level_null (v:Angle) (K.level v (unit K hv)))
    filter_upwards [hn] with z hz
    apply propext
    change (z ∈ U K hv u ∧ ¬ (K.level v (unit K hv) ≤ proj (v:Angle) z ∧ z ∈ K.carrier)) ↔
      z ∈ U K hv u ∧ proj (v:Angle) z ≤ K.level v (unit K hv)
    exact and_congr_right (fun h => by simp [unit_sub K hv u h,lt_iff_le_and_ne,hz])
  rw [he]
  exact triangle_le hc (measure_ne_top_of_subset inter_subset_left (cut_finite _ _ _))
    (hm p hp hu.ge hv'.le) (hm x hx hx₁ hx₂) (hm y hy hy₁ hy₂)

theorem concurrent_triangle {u v r : ℝ} {p : Plane}
    (hp : p ∈ K.carrier) (hu : g K hv u p = 0) (hv' : g K hv v p = 0)
    (hx : ray p r u ∈ K.carrier) (hy : ray p r v ∈ K.carrier) :
    r^2 * sin (v-u) ≤ 2 * loss K hv u v := by
  have hx₀ : g K hv u (ray p r u) = 0 := by simpa [g,ray_proj] using hu
  have hy₀ : g K hv v (ray p r v) = 0 := by simpa [g,ray_proj] using hv'
  have he : g K hv v (ray p r u) = -g K hv u (ray p r v) := by
    unfold g at *
    rw [ray_proj,ray_proj,← neg_sub v u,sin_neg]
    linarith
  have hd : cross2 (ray p r u - p) (ray p r v - p) = r^2 * sin (v-u) := by
    simp [cross2,ray,normal,sin_sub,Angle.cos_add,Angle.sin_add]
    ring
  rw [← hd]
  apply (le_abs_self _).trans
  rcases le_total (g K hv v (ray p r u)) 0 with h|h
  · exact triangle_loss K hv hp hx hy hu hv' hx₀.ge h (by linarith) hy₀.le
  rw [loss_swap]
  exact triangle_loss K hv hp hx hy hv' hu h hx₀.le hy₀.ge (by linarith)

end
end PoissonPolygons.Pardon.Sweep
