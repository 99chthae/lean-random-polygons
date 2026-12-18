module
public import PoissonPolygons.Preliminaries.Depth

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

open Body

theorem mirror_det : mirror.toAffineEquiv.linear.toLinearMap.det = -1 := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, PiLp.basisFun_repr]
  change ((PiLp.basisFun 2 ℝ (Fin 2)) 0) 0 *
    (-((PiLp.basisFun 2 ℝ (Fin 2)) 1) 1) -
    ((PiLp.basisFun 2 ℝ (Fin 2)) 1) 0 * (-((PiLp.basisFun 2 ℝ (Fin 2)) 0) 1) = _
  simp [PiLp.basisFun_apply]

theorem mirror_normal (a : Angle) : Carries mirror a (-a) := by
  have eq (x : Plane) : proj (-a) (mirror x) = proj a x := by
    change proj _ (!₂[x 0, -x 1] : Plane) = _
    simp [proj_eq, EuclideanSpace.inner_eq_star_dotProduct, normal, dotProduct, Fin.sum_univ_two]
  intro x y
  rw [eq, eq]

theorem mirror_preserves : MeasurePreserving mirror volume volume := mirrorIso.measurePreserving

theorem ell_mirror (K : Body) (hv : 2 ≤ K.V) (hv' : 2 ≤ (imageBody mirror K).V)
    (θ : Angle) : (imageBody mirror K).ell hv' (-θ) = K.ell hv θ := by
  rw [← chordLength_eq, ← chordLength_eq]
  have h (L : Body) (hL : 2 ≤ L.V) : exp (-volume.real L.carrier) < exp (-1) :=
    exp_lt_exp.mpr (neg_lt_neg (show 1 < L.V by linarith))
  rw [chordLength, chordLength, if_pos (h _ hv'), if_pos (h _ hv)]
  have he (r : ℝ) :
      {z ∈ (imageBody mirror K).carrier | areaAt (imageBody mirror K).carrier z (-θ) = r} =
      mirror '' {z ∈ K.carrier | areaAt K.carrier z θ = r} := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hd⟩
      change depth (-θ) (imageBody mirror K) (mirror x) = r at hd
      rw [depth_image mirror_preserves (mirror_normal θ)] at hd
      exact ⟨x,⟨hx,hd⟩,rfl⟩
    · rintro ⟨x,⟨hx,hd⟩,rfl⟩
      refine ⟨mem_image_of_mem mirror hx, ?_⟩
      change depth (-θ) (imageBody mirror K) (mirror x) = r
      rwa [depth_image mirror_preserves (mirror_normal θ)]
  rw [he]
  exact mirrorIso.isometry.diam_image _

/-- Equation (2.3) under reflection across the horizontal axis, including all
Borel arcs, endpoints and the total mass. -/
theorem mu_mirror (K : Body) (hv : 2 ≤ K.V) (hv' : 2 ≤ (imageBody mirror K).V) :
    (imageBody mirror K).mu hv' = (K.mu hv).map (fun θ : Angle => -θ) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, mu, mu, withDensity_apply _ hs,
    withDensity_apply _ (measurable_neg hs)]
  have h : (volume.restrict s : Measure Angle) =
      (volume.restrict ((fun θ : Angle => -θ) ⁻¹' s)).map (fun θ : Angle => -θ) := by
    rw [← Measure.restrict_map measurable_neg hs, Measure.map_neg_eq_self]
  rw [h, measurableEmbedding_neg.lintegral_map]
  simp_rw [ell_mirror K hv hv']

end
end PoissonPolygons.Pardon
