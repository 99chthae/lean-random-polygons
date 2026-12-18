module
public import PoissonPolygons.Preliminaries.Rotation
public import PoissonPolygons.Preliminaries.Weights
public import PoissonPolygons.Preliminaries.ArcMass
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

variable (μ : Measure Angle) [IsFiniteMeasure μ] [NoAtoms μ]

def massTo (a b : ℝ) := μ.real (arcSet a b)

omit [NoAtoms μ] in
theorem massTo_mono (a : ℝ) : Monotone (massTo μ a) :=
  fun _ _ h => measureReal_mono (image_mono (Icc_subset_Icc_right h))

theorem massTo_cont (a : ℝ) : Continuous (massTo μ a) := by
  let F (b : ℝ) := (arcSet a b).indicator (1 : Angle → ℝ)
  have he : massTo μ a = fun b => ∫ x, F b x ∂μ := by
    funext b
    exact (integral_indicator_one (μ := μ) (arcSet_meas a b)).symm
  rw [he,continuous_iff_continuousAt]
  intro b
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F b) (fun _ => 1)
  · exact Eventually.of_forall fun t => (stronglyMeasurable_const.indicator
      (arcSet_meas a t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
      by_cases h : x ∈ arcSet a t <;> simp [F,h]
  · exact integrable_const _
  · filter_upwards [show ∀ᵐ x ∂μ, x ≠ (b : Angle) from
      ae_iff.mpr (by simp)] with x hx
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
      (show ∀ᶠ t : ℝ in 𝓝 b, (t : Angle) ≠ x from
        Angle.continuous_coe.continuousAt.eventually (eventually_ne_nhds hx.symm))
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.ball_mem_nhds b hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have eq : x ∈ arcSet a t ↔ x ∈ arcSet a b := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        refine ⟨y,⟨hy.1,?_⟩,rfl⟩
        by_contra! h
        exact he (y := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.2]) rfl
      · rintro ⟨y,hy,rfl⟩
        refine ⟨y,⟨hy.1,?_⟩,rfl⟩
        by_contra! h
        exact he (y := y) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.2]) rfl
    by_cases h : x ∈ arcSet a t
    · simp [F,h,eq.mp h]
    · simp [F,h,mt eq.mpr h]

omit [IsFiniteMeasure μ] in
theorem massTo_self (a : ℝ) : massTo μ a a = 0 := by
  simp [massTo,arcSet,measureReal_def]

theorem massTo_cut {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) (h : r ≤ massTo μ a b) :
    ∃ t ∈ Icc a b, massTo μ a t = r :=
  intermediate_value_Icc hab (massTo_cont μ a).continuousOn
    ⟨by rwa [massTo_self],h⟩

omit [IsFiniteMeasure μ] [NoAtoms μ] in
theorem massTo_diff {a x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    massTo μ a y ≤ massTo μ a x + massTo μ x y := by
  unfold massTo arcSet
  rw [← Icc_union_Icc_eq_Icc hx hxy, image_union]
  exact measureReal_union_le _ _

theorem samples {a b : ℝ} (hab : a ≤ b) :
    ∃ (n : ℕ) (t : Fin n → ℝ), massTo μ a b < n ∧
      (∀ i, t i ∈ Icc a b) ∧ ∀ i j, i ≤ j →
        t i ≤ t j ∧ (rho i j : ℝ) ≤ massTo μ (t i) (t j) := by
  let n := ⌊massTo μ a b⌋₊ + 1
  have hn : massTo μ a b < n := by simpa [n] using Nat.lt_floor_add_one (massTo μ a b)
  have ex (i : Fin n) : ∃ t ∈ Icc a b, massTo μ a t = i.val :=
    massTo_cut μ hab (by positivity)
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le measureReal_nonneg))
  choose t ht he using ex
  refine ⟨n,t,hn,ht,fun i j hij => ?_⟩
  have h : t i ≤ t j := by
    rcases hij.eq_or_lt with rfl|hs
    · exact le_rfl
    by_contra! hb
    have u := massTo_mono μ a hb.le
    rw [he,he] at u
    exact (Nat.not_le_of_lt hs) (Nat.cast_le.mp u)
  have h' := massTo_diff μ (ht i).1 h
  rw [he,he] at h'
  refine ⟨h,?_⟩
  have hh : rho i j + i.val ≤ j.val := by unfold rho Nat.dist; omega
  have he' : (rho i j : ℝ) + i.val ≤ j.val := by exact_mod_cast hh
  linarith

end
end PoissonPolygons.Pardon
