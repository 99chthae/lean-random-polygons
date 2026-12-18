module
public import PardonAudit.NormalizeFrame
open MeasureTheory Set Real Metric
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

namespace Frame

/-- A special linear map with an arbitrary translation, in inverse coordinates. -/
theorem inverse_affine {L : Plane →ₗ[ℝ] Plane} (hd : L.det = 1) (p : Plane) :
    ∃ T : Transform, (lin T).det = 1 ∧ ∀ u, T (p + L u) = u := by
  let e := L.equivOfDetNeZero (hd ▸ one_ne_zero)
  let A := e.toContinuousLinearEquiv.toContinuousAffineEquiv
  let B := A.trans (ContinuousAffineEquiv.constVAdd ℝ Plane p)
  refine ⟨B.symm,?_,fun u => B.symm_apply_apply u⟩
  have he := B.toAffineEquiv.linear.det_mul_det_symm
  have heq : lin B = L := by ext x; rfl
  change (lin B).det * (lin B.symm).det = 1 at he
  rwa [heq,hd,one_mul] at he

theorem box_bound {s : ℝ} (hs : 0 < s) {u : Plane} (hu : u ∈ closedBall (0:Plane) (s/4)) :
    ∀ i, (!₂[1/4,1/4] + s⁻¹ • u : Plane) i ∈ Icc 0 (1/2:ℝ) := by
  rw [mem_closedBall,dist_zero_right] at hu
  intro i
  have h : |u i| ≤ s/4 := (PiLp.norm_apply_le u i).trans hu
  have hv : (!₂[1/4,1/4] : Plane) i = 1/4 := by fin_cases i <;> rfl
  rw [PiLp.add_apply,hv,PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  constructor
  · field_simp
    linarith [(abs_le.mp h).1]
  · field_simp
    linarith [(abs_le.mp h).2]

theorem inner_ball {E : Set Plane} (hv : Convex ℝ E)
    {x y z : Plane} (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    {s : ℝ} (hs : 0 < s) (hD : cross (y-x) (z-x) = s^2) :
    ∃ T : Transform, (lin T).det = 1 ∧ closedBall (0:Plane) (s/4) ⊆ T '' E := by
  let W := axes (y-x) (z-x)
  let q : Plane := !₂[1/4,1/4]
  have hd : (s⁻¹ • W).det = 1 := by
    rw [LinearMap.det_smul,finrank_euclideanSpace_fin,inv_pow,show W.det = s^2 from
      (axes_det _ _).trans hD,inv_mul_cancel₀ (by positivity)]
  obtain ⟨T,ht,he⟩ := inverse_affine hd (W q + x)
  refine ⟨T,ht,?_⟩
  intro u hu
  have h₀ := box_bound hs hu 0
  have h₁ := box_bound hs hu 1
  refine ⟨W (q + s⁻¹ • u) + x,axes_mem hv hx hy hz h₀.1 h₁.1 ?_,?_⟩
  · exact (add_le_add h₀.2 h₁.2).trans (by norm_num)
  · rw [map_add W,map_smul W,add_right_comm]
    exact he u

end Frame

/-- Maximum-area triangle normalization for the overlap set. In normalized
coordinates the triangle is right isosceles, with a square of half the leg
length inside. This gives the explicit estimate |E| ≤ 64r². -/
theorem normalize64 {E : Set Plane} (hc : IsCompact E) (hv : Convex ℝ E)
    (hp : 0 < volume.real E) :
    ∃ T : Transform, (lin T).det = 1 ∧ ∃ r : ℝ, 0 < r ∧ volume.real E ≤ 64*r^2 ∧
      closedBall (0:Plane) r ⊆ T '' E := by
  obtain ⟨x,hx,y,hy,z,hz,hm,hd⟩ := Frame.maximal_exists hc hv hp
  have hs := Real.sqrt_pos.mpr hd
  obtain ⟨T,ht,hh⟩ := Frame.inner_ball hv hx hy hz hs (Real.sq_sqrt hd.le).symm
  refine ⟨T,ht,_,by positivity,?_,hh⟩
  exact (hm.volume_le hx hy hz hd).trans_eq (by rw [div_pow,Real.sq_sqrt hd.le]; ring)

theorem normalize {E : Set Plane} (hc : IsCompact E) (hv : Convex ℝ E)
    (hp : 0 < volume.real E) :
    ∃ T : Transform, (lin T).det = 1 ∧ ∃ r : ℝ, 0 < r ∧ volume.real E ≤ 1000*r^2 ∧
      closedBall (0:Plane) r ⊆ T '' E := by
  obtain ⟨T,ht,r,hr,hv,hh⟩ := normalize64 hc hv hp
  exact ⟨T,ht,r,hr,hv.trans (by nlinarith [sq_nonneg r]),hh⟩

end
end PoissonPolygons.Pardon
