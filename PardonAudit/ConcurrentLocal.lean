module
public import PardonAudit.ConcurrentTriangle
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body Growth

variable (K : Body) (hv : 1 < K.V)


/-- A radial point slightly inside the body gives a uniform lower bound
for the exchange between any two sufficiently close concurrent cuts. -/
theorem concurrent_lower {t c : ℝ} {x p : Plane} (hp : p ∈ interior K.carrier)
    (hx : x ∈ K.carrier) (he : proj (t:Angle) x = proj t p) (hc : c < 4 * dist x p ^ 2) :
    ∃ δ > 0, ∀ u v : ℝ, t-δ < u → u < v → v < t+δ →
      g K hv u p = 0 → g K hv v p = 0 → c*(v-u) < 8 * loss K hv u v := by
  let r := side (t:Angle) x - side (t:Angle) p
  have hh : c < 4 * r ^ 2 := by rw [side_distance he,sq_abs] at hc; exact hc
  have hq : ∀ᶠ q in 𝓝[<] (1:ℝ), c < 4 * (q*r)^2 :=
    eventually_nhdsWithin_of_eventually_nhds ((isOpen_lt continuous_const
      (show Continuous (fun q : ℝ => 4*(q*r)^2) by fun_prop)).mem_nhds (by simpa))
  obtain ⟨q,hq',hq₁,hq₂⟩ := (hq.and ((show ∀ᶠ q in 𝓝[<] (1:ℝ), q < 1 from
    self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)))).exists
  have hi : ray p (q*r) t ∈ interior K.carrier := by
    have h : ray p (q*r) t = (1-q) • p + q • x := by
      conv_rhs => rw [← ray_repr he]
      unfold ray r
      module
    rw [h]
    exact K.convex.combo_interior_self_mem_interior hp hx (by linarith) hq₂.le (by ring)
  have hr : Continuous (ray p (q*r)) := by
    exact continuous_const.add (continuous_const.smul (continuous_normal.comp
      (Angle.continuous_coe.comp (continuous_id.add continuous_const))))
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (hr.continuousAt.eventually (isOpen_interior.eventually_mem hi))
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), c < 4*(q*r)^2 * sinc s :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_sinc)).mem_nhds (by simpa)
  obtain ⟨e,he',he''⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨min d (e/2),by positivity,?_⟩
  intro u v hu huv hv' hg hg'
  have h₁ := min_le_left d (e/2)
  have h₂ := min_le_right d (e/2)
  have hsin := he'' (y := v-u) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
  have ht := concurrent_triangle K hv (interior_subset hp) hg hg'
    (interior_subset (hd' (y := u) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)))
    (interior_subset (hd' (y := v) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)))
  have hp' := sub_pos.mpr huv
  rw [sinc_of_ne_zero hp'.ne',← mul_div_assoc,lt_div_iff₀ hp'] at hsin
  linarith

theorem mass_local_upper {t c : ℝ} (hc : length K hv t ^ 2 < c) :
    ∃ δ > 0, ∀ u v : ℝ, t-δ < u → u < v → v < t+δ → massI K hv u v ≤ c*(v-u) := by
  have hL : length K hv t < √c := (lt_sqrt (length_pos K hv _).le).mpr hc
  have hl := continuous_section K.level K.continuous_level (unit K hv)
  have hcl : IsClosed {a : Angle | √c ≤ length K hv a} :=
    fiber_diam_closed K.carrier K.compact (fun a x => proj a x)
      continuous_proj _ hl (fun a => K.chord_nonempty a (unit K hv)) _
  have hn : ∀ᶠ u : ℝ in 𝓝 t, length K hv u < √c := by
    filter_upwards [Angle.continuous_coe.continuousAt (x := t)
      (hcl.isOpen_compl.mem_nhds hL.not_ge)] with u hu using lt_of_not_ge hu
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨d,hd,?_⟩
  intro u v hu huv hv'
  have hi := intervalIntegral.integral_mono_on huv.le (integrable K hv u v)
    (intervalIntegrable_const (c := c)) (fun s hs =>
      ((lt_sqrt (length_pos K hv s).le).mp (hd' (y := s)
        (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hs.1,hs.2]))).le)
  simpa [massI,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hi

end
end PoissonPolygons.Pardon.Sweep
