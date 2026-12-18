module
public import PardonAudit.ConcurrentMidpoint
public import PardonAudit.ConcurAdd
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body Growth

variable (K : Body) (hv : 1 < K.V)


variable {a b : ℝ} (hab : a < b) (hπ : b ≤ a+π)
  (p : Plane) (hp : p ∈ interior K.carrier) (hc : ∀ t ∈ Icc a b, g K hv t p = 0)
include hab hp hc

private theorem local_sharp (t : ℝ) (ht : t ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : ℝ, t < v → v < t+δ → v ≤ b →
      massI K hv t v ≤ 8 * loss K hv t v + ε*(v-t) := by
  obtain ⟨x,hx,y,hy,_,he⟩ := diam_attained (K.chord_compact t (unit K hv))
    (K.chord_nonempty t (unit K hv))
  change length K hv t = dist x y at he
  have hh : length K hv t = 2 * dist x p := by
    linarith [dist_triangle x p y,dist_comm p y,
      concurrent_half_length K hv hab p hp hc t ht x hx,
      concurrent_half_length K hv hab p hp hc t ht y hy]
  let L := length K hv t ^ 2
  obtain ⟨d,hd,h₁⟩ := mass_local_upper K hv (t := t) (c := L + ε/2) (by unfold L; linarith)
  have he' : proj (t:Angle) x = proj t p := hx.2.trans (sub_eq_zero.mp (hc t ht)).symm
  obtain ⟨e,he'',h₂⟩ := concurrent_lower K hv hp hx.1 he' (c := L - ε/2)
    (by unfold L; rw [hh]; linarith)
  refine ⟨min d e,by positivity,?_⟩
  intro v hv' hv'' hb
  have hi := h₁ t v (by linarith) hv' (by linarith [min_le_left d e])
  have hj := h₂ t v (by linarith) hv' (by linarith [min_le_right d e]) (hc t ht)
    (hc v ⟨ht.1.trans hv'.le,hb⟩)
  linarith

include hπ

theorem concurrent_eq : 8 * loss K hv a b = massI K hv a b := by
  apply le_antisymm (loss_global K hv hab.le)
  have H (ε : ℝ) (he : 0 < ε) : massI K hv a b ≤ 8 * loss K hv a b + ε*(b-a) := by
    let S := {t : ℝ | massI K hv a t ≤ 8 * loss K hv a t + ε*(t-a)}
    have hc' : Continuous (loss K hv a) := by
      simp only [show loss K hv a = fun t => 1 - volume.real (U K hv a ∩ U K hv t) from
        funext (loss_eq K hv a)]
      exact continuous_const.sub (overlap_cont K hv a)
    have hm : Continuous (massI K hv a) := intervalIntegral.continuous_primitive (integrable K hv) a
    have hs : IsClosed S := isClosed_le hm
      ((continuous_const.mul hc').add (continuous_const.mul (continuous_id.sub continuous_const)))
    have ha : a ∈ S := by simp [S,loss,massI]
    suffices Icc a b ⊆ S from this (right_mem_Icc.mpr hab.le)
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_exists_gt ha
    rintro x ⟨hx,hax,hxb⟩ y hy
    change x < y at hy
    obtain ⟨d,hd,h⟩ := local_sharp K hv hab p hp hc x ⟨hax,hxb.le⟩ he
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hy (lt_min hxb (show x < x+d by linarith)))
    obtain ⟨hty,htb,htd⟩ := (lt_min_iff.mp ht').imp_right lt_min_iff.mp
    refine ⟨t,?_,ht,hty.le⟩
    change massI K hv a x ≤ 8 * loss K hv a x + ε*(x-a) at hx
    change massI K hv a t ≤ 8 * loss K hv a t + ε*(t-a)
    have heq : massI K hv a x + massI K hv x t = massI K hv a t :=
      intervalIntegral.integral_add_adjacent_intervals (integrable K hv a x) (integrable K hv x t)
    have hadd := loss_add_concurrent K hv hax ht.le (by linarith : t ≤ a+π) p
      (fun z hz => hc z ⟨hz.1,hz.2.trans htb.le⟩)
    linarith [h t ht htd htb.le]
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), massI K hv a b ≤ 8 * loss K hv a b + ε*(b-a) :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).mono H
  have ht : Continuous (fun ε : ℝ => 8 * loss K hv a b + ε*(b-a)) := by fun_prop
  simpa using ge_of_tendsto ht.continuousWithinAt.tendsto h
end
end PoissonPolygons.Pardon.Sweep
