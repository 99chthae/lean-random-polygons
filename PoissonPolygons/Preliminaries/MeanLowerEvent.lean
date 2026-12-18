module
public import PoissonPolygons.Preliminaries.MeanLowerPacking
public import PoissonPolygons.Preliminaries.Strip
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon Config

variable (K : Body) (hv : 2 ≤ K.V)


namespace Slot

def event (B C : Set Plane) (n : ℕ) :=
  {s : K.States | count B s.val = n} ∩ {s | count (C \ B) s.val = 0}

variable {K : Body} {P : Measure K.States} {B C : Set Plane}

theorem measurable (hb : MeasurableSet B) (hc : MeasurableSet C) (n : ℕ) :
    MeasurableSet (event K B C n) :=
  (((count_meas hb).comp measurable_subtype_coe) (measurableSet_singleton n)).inter
    (((count_meas (hc.diff hb)).comp measurable_subtype_coe) (measurableSet_singleton 0))

theorem event_mass (hp : K.IsUnitPoisson P) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hs : B ⊆ C) (hk : C ⊆ K.carrier) (n : ℕ) :
    P.real (event K B C n) = exp (-volume.real C) * volume.real B ^ n / n.factorial := by
  have h := hp.pair_counts hb (hc.diff hb) disjoint_sdiff_right n 0
  rw [Measure.restrict_apply hb,inter_eq_self_of_subset_left (hs.trans hk),
    Measure.restrict_apply (hc.diff hb),inter_eq_self_of_subset_left (diff_subset.trans hk)] at h
  have he := measureReal_diff_add_inter (μ := volume) (s := C) hb
    (measure_ne_top_of_subset hk K.compact.measure_ne_top)
  rw [inter_eq_self_of_subset_right hs] at he
  rw [event,Measure.real,h]
  change (ENNReal.ofReal (poissonPMFReal (volume B).toNNReal n) *
    ENNReal.ofReal (poissonPMFReal (volume (C \ B)).toNNReal 0)).toReal = _
  rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg, ENNReal.toReal_ofReal
    (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)]
  simp only [poissonPMFReal,ENNReal.coe_toNNReal_eq_toReal,pow_zero,mul_one,Nat.factorial_zero,
    Nat.cast_one,div_one]
  rw [← he,neg_add,exp_add]
  unfold Measure.real
  ring

theorem point {s : K.States} {n : ℕ} (h : s ∈ event K B C n) {y : Plane}
    (hy : y ∈ s.val.pts) (hC : y ∈ C) : y ∈ B := by
  by_contra hb
  have ho : 0 < count (C \ B) s.val :=
    (ncard_pos (s.val.pts.finite_toSet.inter_of_left _)).mpr ⟨y,hy,hC,hb⟩
  exact ho.ne' h.2

theorem missed {a : Angle} {r : Icc 0 K.V} {s : K.States}
    (h : s ∈ event K B (cap a K r) 0) :
    cap a K r ⊆ K.carrier \ convexHull ℝ (s.val.pts : Set Plane) := by
  have hall : (s.val.pts : Set Plane) ⊆ {y | proj a y < K.level a r} := by
    intro y hy
    change proj a y < K.level a r
    apply lt_of_not_ge
    intro he
    have hh := point h hy ⟨he,s.property hy⟩
    exact ((ncard_pos (s.val.pts.finite_toSet.inter_of_left B)).mpr ⟨y,hy,hh⟩).ne' h.1
  exact fun y hx => ⟨hx.2,fun hh => (not_lt.mpr (show K.level a r ≤ proj a y from hx.1)) (convexHull_min hall
    (convex_halfSpace_lt (proj a).isLinear _) hh)⟩

theorem vertex {a : Angle} {r : Icc 0 K.V} {s : K.States} (hs : B ⊆ cap a K r)
    (h : s ∈ event K B (cap a K r) 1) :
    ((convexHull ℝ (s.val.pts : Set Plane)).extremePoints ℝ ∩ B).Nonempty := by
  obtain ⟨x,hx⟩ := ncard_eq_one.mp h.1
  have hm : x ∈ (s.val.pts : Set Plane) ∩ B := by rw [hx];exact mem_singleton _
  refine ⟨x,extreme_of_visible (θ := a) hm.1 ?_,hm.2⟩
  intro y hy
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  by_contra! hle
  have hc : y ∈ cap a K r := ⟨(hs hm.2).1.trans hle,s.property hy⟩
  have hh : y ∈ (s.val.pts : Set Plane) ∩ B := ⟨hy,point h hy hc⟩
  rw [hx] at hh
  exact hne hh

end Slot
end
end PoissonPolygons.Body
