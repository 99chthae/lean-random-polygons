module
public import PoissonPolygons.Preliminaries.Insertion
public import PoissonPolygons.Preliminaries.Depth

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section

namespace Config
open Body
variable (K : Body) (a : Angle)

/-- The nearest depth R, including the empty convention. -/
def minDepth (s : Config) : ℝ := by
  classical
  exact if hs : s.pts.Nonempty then s.pts.inf' hs (depth a K) else K.V

/-- Sublevel presentation of the enlarged cap. The truncation at V is
automatic and is made explicit in localCap_eq. -/
def localCap (H r : ℝ) := {x ∈ K.carrier | depth a K x ≤ H * (1+r)}

def localM (H : ℝ) (s : Config) := count (localCap K a H (minDepth K a s)) s

def localU (H : ℝ) (s : Config) : ℝ := 1 + minDepth K a s + localM K a H s

theorem minDepth_bounds (s : Config) : minDepth K a s ∈ Icc 0 K.V := by
  unfold minDepth
  split
  next h =>
    obtain ⟨x,_,he⟩ := s.pts.exists_mem_eq_inf' h (depth a K)
    rw [he]
    exact depth_bounds a K x
  exact ⟨K.V_pos.le,le_rfl⟩

theorem localU_pos (H : ℝ) (s : Config) : 0 < localU K a H s := by
  unfold localU
  have := (minDepth_bounds K a s).1
  positivity

theorem minDepth_support {s : Config} {p : Plane} (hp : p ∈ s.pts)
    (he : proj a p = support (s.pts : Set Plane) a) :
    minDepth K a s = depth a K p := by
  rw [minDepth,dif_pos (show s.pts.Nonempty from ⟨p,hp⟩)]
  refine le_antisymm (Finset.inf'_le _ hp) (Finset.le_inf' _ _ ?_)
  intro x hx
  have h := (le_support s.pts.finite_toSet.isCompact hx a).trans_eq he.symm
  exact measureReal_mono (fun _ hz => ⟨h.trans hz.1,hz.2⟩) (cut_finite a K (proj a x))

theorem localCap_eq {H r : ℝ} (hH : 1 ≤ H) (hr : 0 ≤ r) :
    localCap K a H r =
      cap a K ⟨min K.V (H*(1+r)),le_min K.V_pos.le (mul_nonneg (zero_le_one.trans hH) (by positivity)),
        min_le_left _ _⟩ := by
  rw [← sublevel_eq_cap]
  ext x
  change x ∈ K.carrier ∧ depth a K x ≤ H*(1+r) ↔
    depth a K x ≤ min K.V (H*(1+r)) ∧ x ∈ K.carrier
  rw [le_min_iff,and_iff_right (depth_bounds a K x).2,and_comm]

theorem localCap_area {H r : ℝ} (hH : 1 ≤ H) (hr : 0 ≤ r) :
    volume.real (localCap K a H r) = min K.V (H*(1+r)) := by
  rw [localCap_eq K a hH hr,cap_area]

theorem localCap_meas (H r : ℝ) : MeasurableSet (localCap K a H r) :=
  K.compact.measurableSet.inter (measurableSet_le (depth_continuous a K).measurable measurable_const)

theorem minDepth_meas : Measurable (minDepth K a) := by
  apply measurable_of_Iic
  intro t
  rcases le_or_gt K.V t with ht|ht
  · have eq : minDepth K a ⁻¹' Iic t = univ :=
      eq_univ_of_forall (fun s => (minDepth_bounds K a s).2.trans ht)
    rw [eq]
    exact MeasurableSet.univ
  let B := depth a K ⁻¹' Iic t
  have eq : minDepth K a ⁻¹' Iic t = {s | 0 < count B s} := by
    ext s
    change minDepth K a s ≤ t ↔ 0 < ((s.pts : Set Plane) ∩ B).ncard
    rw [ncard_pos (s.pts.finite_toSet.inter_of_left _)]
    constructor
    · intro h
      unfold minDepth at h
      split at h
      next hs =>
        obtain ⟨x,hx,he⟩ := s.pts.exists_mem_eq_inf' hs (depth a K)
        exact ⟨x,hx,he.ge.trans h⟩
      exact False.elim (ht.not_ge h)
    · rintro ⟨x,hx,hb⟩
      rw [minDepth,dif_pos (show s.pts.Nonempty from ⟨x,hx⟩)]
      exact (Finset.inf'_le (depth a K) hx).trans hb
  rw [eq]
  exact measurableSet_lt measurable_const
    (count_meas ((depth_continuous a K).measurable measurableSet_Iic))

end Config
end
end PoissonPolygons
