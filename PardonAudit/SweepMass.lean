module
public import PardonAudit.SweepLocal
public import PardonAudit.SweepDifference
public import PardonAudit.LiftIntegral
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

variable (K : Body) (hv : 1 < K.V)

theorem length_pos (a : Angle) : 0 < length K hv a := by
  obtain ⟨hu,he⟩ := K.level_spec a (unit K hv)
  exact Growth.slice_pos hu (he.symm ▸ (show 0 < (unit K hv).val from zero_lt_one))
    (he.symm ▸ (show (unit K hv).val < K.V from hv))

theorem integrable (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => length K hv t ^ 2) volume a b := by
  have hm : Measurable (length K hv) := by
    have hl := continuous_section K.level K.continuous_level (unit K hv)
    apply measurable_of_Ici
    intro t
    exact (fiber_diam_closed K.carrier K.compact (fun a x => proj a x)
      continuous_proj _ hl (fun a => K.chord_nonempty a (unit K hv)) t).measurableSet
  rw [intervalIntegrable_iff, uIoc]
  apply Integrable.mono' (integrable_const (Metric.diam K.carrier ^ 2))
    ((hm.comp Angle.continuous_coe.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_mono (fun _ hx => hx.1) K.compact.isBounded) _

theorem mass_lower {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (h : ∀ t ∈ Icc a b, d < length K hv (t : Angle)) :
    d^2 * (b-a) ≤ massI K hv a b := by
  have hi := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := d^2)) (integrable K hv a b)
    (fun t ht => pow_le_pow_left₀ hd.le (h t ht).le 2)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm,massI] using hi

theorem slack {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ c d : ℝ, L < c ∧ 0 < d ∧ d < L ∧ c^2 < d^2 + ε := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), (L+t)^2 < (L-t)^2+ε :=
    (isOpen_lt (by fun_prop : Continuous (fun t : ℝ => (L+t)^2))
      (by fun_prop : Continuous (fun t : ℝ => (L-t)^2+ε))).mem_nhds (by simpa)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (L+t)^2 < (L-t)^2+ε :=
    eventually_nhdsWithin_of_eventually_nhds hh
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < L :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hL)
  obtain ⟨t,h₁,h₂,h₃⟩ := (ht.and (hu.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin))).exists
  exact ⟨L+t,L-t,by linarith,by linarith,by linarith,h₁⟩

theorem local_loss (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] a, 8 * loss K hv a b ≤ massI K hv a b + ε * (b-a) := by
  obtain ⟨c,d,hc,hd,hd',he⟩ := slack (length_pos K hv a) hε
  have h₁ := nearby K hv a hc
  have h₂ := ell_lower K hv a hd'
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp h₂
  have h₃ : ∀ᶠ b in 𝓝 a, c^2 < (d^2+ε) * sinc (b-a) := by
    have hh : Continuous (fun b => (d^2+ε) * sinc (b-a)) :=
      continuous_const.mul (continuous_sinc.comp (continuous_id.sub continuous_const))
    exact hh.continuousAt.eventually (lt_mem_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h₁,
    eventually_nhdsWithin_of_eventually_nhds h₃,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show a < a+π by linarith [pi_pos])),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show a < a+r by linarith))] with b hab hn hs hb hbr
  change a < b at hab
  change b < a+π at hb
  change b < a+r at hbr
  have hm := mass_lower K hv hab.le hd (fun t ht =>
    hR (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [ht.1,ht.2]))
  have hp := sub_pos.mpr hab
  have hsi : 0 < sinc (b-a) := by
    rw [sinc_of_ne_zero hp.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi hp (by linarith)) hp
  apply (mul_le_mul_iff_left₀ hsi).mp
  have hl := loss_bound K hv hab hb ((length_pos K hv a).trans hc) hn
  linarith [mul_lt_mul_of_pos_right hs hp,mul_le_mul_of_nonneg_right hm hsi.le]
end
end PoissonPolygons.Pardon.Sweep
