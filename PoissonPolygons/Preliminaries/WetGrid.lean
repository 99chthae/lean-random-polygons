module
public import PoissonPolygons.Preliminaries.Wet
public import PoissonPolygons.Preliminaries.ProjectionCone
public import PoissonPolygons.Preliminaries.Invariance
public import PardonAudit.AreaScale
public import PardonAudit.Normalize
public import PardonAudit.EndpointCaps
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open Pardon
open scoped symmDiff

private theorem angular_grid {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : Fin n → ℝ, ∀ b : Angle,
    ∃ i : Fin n, b.toReal ∈ Icc (a i) (a i + 2*π/n) := by
  let d := 2*π/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by unfold d; positivity
  have he : n*d = 2*π := by unfold d; field_simp
  refine ⟨fun i => (i.val:ℝ)*d-π,fun b => ?_⟩
  let k := ⌈(b.toReal+π)/d⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos (by linarith [b.neg_pi_lt_toReal]) hd)
  have hkn : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (by linarith [b.toReal_le_pi]))
  refine ⟨⟨k-1,by omega⟩,?_⟩
  change b.toReal ∈ Icc (((k-1:ℕ):ℝ)*d-π) (((k-1:ℕ):ℝ)*d-π+d)
  rw [Nat.cast_sub hk,Nat.cast_one]
  have h₁ : b.toReal+π ≤ k*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ) < (b.toReal+π)/d+1 := Nat.ceil_lt_add_one
    (div_nonneg (by linarith [b.neg_pi_lt_toReal]) hd.le)
  have h₃ := (lt_div_iff₀ hd).mp (show (k:ℝ)-1 < (b.toReal+π)/d by linarith)
  exact ⟨by linarith, by linarith⟩

private theorem wet_grid_area (J : Body) (hb : J.carrier ⊆ Metric.closedBall (0:Plane) 32)
    (r : Icc 0 J.V) (hr : 0 < r.val) (hr' : r.val < J.V)
    (a b : ℝ) (hab : a ≤ b) (h : 2048*(b-a) ≤ r.val) :
    r.val/2 ≤ volume.real (cap a J r ∩ cap b J r) := by
  have hm : Sweep.AreaScale.mass J r a b ≤ 4096*(b-a) := by
    have hu (x : ℝ) : ‖Metric.diam (J.chord x r)^2‖ ≤ 4096 := by
      have hh := Metric.diam_le_of_subset_closedBall (by norm_num : (0:ℝ) ≤ 32)
        (show J.chord x r ⊆ Metric.closedBall (0:Plane) 32 from fun _ hz => hb hz.1)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [Metric.diam_nonneg (s := J.chord x r)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (fun x _ => hu x)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hi
    exact (le_abs_self _).trans hi
  have hd := Sweep.AreaScale.quarter J r hr hr' a b hab
  have ht := measureReal_diff_add_inter (μ := volume) (s := cap a J r)
    (cut_meas b J (J.level b r)) (cut_finite a J _)
  have hf : volume (cap a J r ∆ cap b J r) ≠ ⊤ :=
    ne_top_of_le_ne_top J.compact.measure_ne_top (measure_mono (by
      intro x hx
      exact (mem_symmDiff.mp hx).elim (fun h => h.1.2) (fun h => h.1.2)))
  have hl := measureReal_mono (show cap a J r \ cap b J r ⊆ cap a J r ∆ cap b J r
    from fun _ hx => mem_symmDiff.mpr (.inl hx)) hf
  change _ + volume.real (cap a J r ∩ cap b J r) = volume.real (cap a J r) at ht
  change volume.real (cap a J r \ cap b J r) + _ = _ at ht
  rw [cap_area] at ht
  linarith

/-- A deterministic finite obstruction to containment, uniform over unit-area bodies. -/
theorem wet_grid (K : Body) (hv : K.V = 1) {n : ℕ} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hm : 4096*π ≤ n*t) :
    ∃ W : Fin n → Set Plane, (∀ i, MeasurableSet (W i) ∧ W i ⊆ K.carrier ∧
      t/2 ≤ volume.real (W i)) ∧ ∀ s : K.States,
      (∀ i, ∃ w ∈ s.val.pts, w ∈ W i) →
      K.carrier \ K.wet t ⊆ convexHull ℝ (s.val.pts : Set Plane) := by
  obtain ⟨T,hd,r,hr,he,hb⟩ := normalize64 K.compact K.convex (by change 0<K.V;linarith)
  let J := imageBody T K
  have hp := affine_preserving T hd
  have hJ : J.V = 1 := (area_image hp K.carrier).trans hv
  have hj : J.carrier ⊆ Metric.closedBall (0:Plane) 32 := by
    intro x hx
    have hu : volume.real (cut 0 J (min 0 (proj 0 x))) ≤ J.V :=
      measureReal_mono (fun _ hz => hz.2) J.compact.measure_ne_top
    have hh := disk_norm_bound J (a := 0) (min_le_left 0 (proj 0 x)) hr hb
      (hu.trans (by linarith)) (z := x) ⟨min_le_right 0 (proj 0 x),hx⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change K.V ≤ _ at he
    exact hh.trans ((div_le_iff₀ hr).mpr (by nlinarith))
  let u : Icc 0 J.V := ⟨t,ht.le,by linarith⟩
  let d := 2*π/n
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn'' : 0 < (n:ℝ) := by linarith
  have hd' : 0 < d := by unfold d; positivity
  have hd'' : d < π := (div_lt_iff₀ hn'').mpr (by nlinarith [pi_pos])
  obtain ⟨a,ha⟩ := angular_grid hn
  let U (i : Fin n) := cap (a i) J u ∩ cap (a i + d) J u
  refine ⟨fun i => T ⁻¹' U i,fun i => ⟨?_,?_,?_⟩,?_⟩
  · exact T.continuous.measurable ((cut_meas _ _ _).inter (cut_meas _ _ _))
  · intro x hx
    have hx' : T x ∈ T '' K.carrier := hx.1.2
    exact T.injective.mem_set_image.mp hx'
  · rw [← area_image hp,image_preimage_eq _ T.surjective]
    apply wet_grid_area J hj u ht (show t < J.V by linarith) _ _ (by linarith)
    rw [add_sub_cancel_left,show d = _ from rfl,← mul_div_assoc]
    exact (div_le_iff₀ hn'').mpr (by linarith)
  intro s hs p hP
  by_contra h
  obtain ⟨b,hb⟩ := exists_visible h
  let c := direction T b
  obtain ⟨i,hi⟩ := ha c
  obtain ⟨w,hw,hw'⟩ := hs i
  have hle : proj (c.toReal : Angle) (T w) ≤ proj (c.toReal : Angle) (T p) := by
    rw [Angle.coe_toReal]
    exact (carries_direction T b w p).mp (hb w hw).le
  have hF (v : Angle) (hm' : T w ∈ cap v J u) (hv' : proj v (T w) ≤ proj v (T p)) : False := by
    rw [← sublevel_eq_cap] at hm'
    apply hP.2
    refine ⟨hP.1,direction T.symm v,?_⟩
    rw [← depth_image hp (carries_direction T (direction T.symm v)) K p,
      show direction T (direction T.symm v) = v from direction_left T.symm v]
    exact (depth_mono_proj J v hv').trans hm'.1
  rcases proj_endpoint (a := a i) (b := a i+d) (by linarith) (by linarith) hi hle with h'|h'
  · exact hF _ hw'.1 h'
  · exact hF _ hw'.2 h'

end
end PoissonPolygons.Body
