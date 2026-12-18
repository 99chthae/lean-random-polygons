module
public import PardonAudit.RigidCross

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
public section
open Body
variable (K : Body) (hv : 1 < K.V)

/-- The diagonal has a neighborhood in which all pairs of distinct
cuts intersect inside the body. -/
theorem small_loss (x : ℝ) :
    ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝 x, v < u+π ∧ loss K hv u v < min 1 (K.V - 1) := by
  have hc : Continuous (loss K hv x) := by
    rw [show loss K hv x = fun t => 1 - volume.real (U K hv x ∩ U K hv t) from
        funext (loss_eq K hv x)]
    exact continuous_const.sub (overlap_cont K hv x)
  let c := min 1 (K.V - 1)
  have hc' : 0 < c := lt_min zero_lt_one (sub_pos.mpr hv)
  have hh : ∀ᶠ y in 𝓝 x, loss K hv x y < c/2 :=
    hc.continuousAt (Iio_mem_nhds (by simpa [loss] using half_pos hc'))
  filter_upwards [hh,Ioi_mem_nhds (show x-π < x by linarith [pi_pos])] with u hu hu'
  change x-π < u at hu'
  filter_upwards [hh,Iio_mem_nhds (show x < u+π by linarith)] with v h' hv'
  refine ⟨hv',?_⟩
  apply (loss_triangle K hv u x v).trans_lt
  rw [loss_swap K hv u x]
  change _ < c
  linarith

theorem choose_right {b : ℝ} (x : ℝ) (hx : x < b) (u : ℝ)
    (hu : ∀ᶠ v in 𝓝 x, v < u+π ∧ loss K hv u v < min 1 (K.V - 1)) :
    ∃ v, x < v ∧ v < b ∧ v < u+π ∧ loss K hv u v < min 1 (K.V - 1) := by
  have H := hu.and (show ∀ᶠ v in 𝓝 x, v < b from gt_mem_nhds hx)
  obtain ⟨v,hv',⟨h₁,h₂⟩,h₃⟩ := ((show ∀ᶠ v in 𝓝[>] x, x < v from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds H)).exists
  exact ⟨v,hv',h₃,h₁,h₂⟩

theorem concurrent_inside {a b : ℝ} (hab : a < b) (p : Plane)
    (hc : ∀ t ∈ Icc a b, g K hv t p = 0) : p ∈ interior K.carrier := by
  obtain ⟨v,hv₁,hv₂,hv₃,hv₄⟩ := choose_right K hv a hab a (small_loss K hv a).self_of_nhds
  exact cross_inside K hv hv₁ hv₃ hv₄ (hc a ⟨le_rfl,hab.le⟩) (hc v ⟨hv₁.le,hv₂.le⟩)

theorem extend_cross {a b t : ℝ} (hat : a < t) (htb : t < b) (p : Plane)
    (h : ∀ {u t v : ℝ}, a ≤ u → u ≤ t → t ≤ v → v ≤ b → ∀ {p : Plane},
      p ∈ interior K.carrier → g K hv u p = 0 → g K hv v p = 0 →
      u < v → v < u+π → g K hv t p = 0)
    (hi : ∀ u ∈ Icc a t, g K hv u p = 0) :
    ∃ w > t, ∀ z ∈ Icc t w, g K hv z p = 0 := by
  have H := (small_loss K hv t).and (show ∀ᶠ u in 𝓝 t, a < u from lt_mem_nhds hat)
  obtain ⟨u,hut,hu,hau⟩ := ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds H)).exists
  obtain ⟨w,htw,hwb,hπ,hl⟩ := choose_right K hv t htb u hu
  have huw := hut.trans htw
  obtain ⟨q,hq,hqu,hqw⟩ := cross_exists K hv (positive_loss K hv huw hπ) hl
  have hqt := h hau.le hut.le htw.le hwb.le hq hqu hqw huw hπ
  have he : p = q := unique_cross K hv hut (htw.trans hπ)
    (hi u ⟨hau.le,hut.le⟩) (hi t ⟨hat.le,le_rfl⟩) hqu hqt
  refine ⟨w,htw,?_⟩
  rintro z ⟨hz,hz'⟩
  rw [he]
  exact h hau.le (hut.le.trans hz) hz' hwb.le hq hqu hqw huw hπ

theorem propagate {a b v : ℝ} (f : ℝ → ℝ) (hc : Continuous f)
    (hv : a < v) (h : ∀ t ∈ Icc a v, f t = 0)
    (step : ∀ t, a < t → t < b → (∀ u ∈ Icc a t, f u = 0) →
      ∃ w > t, ∀ z ∈ Icc t w, f z = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  let S := {t : ℝ | f t = 0}
  have hs : IsClosed S := isClosed_eq hc continuous_const
  suffices Icc a b ⊆ S from fun _ ht => this ht
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (s:=S) (a:=a) (b:=b) (hs.inter isClosed_Icc)
    (h a ⟨le_rfl,hv.le⟩) ?_
  rintro t ⟨hat,htb⟩ hi
  rcases hat.eq_or_lt with he|hat
  · rw [← he]
    exact mem_of_superset (Ioc_mem_nhdsGT hv) (fun w hw => h w ⟨hw.1.le,hw.2⟩)
  obtain ⟨w,htw,hw⟩ := step t hat htb (fun u hu => hi hu)
  exact mem_of_superset (Ioc_mem_nhdsGT htw) (fun z hz => hw z ⟨hz.1.le,hz.2⟩)

theorem rigid_glue {a b : ℝ} (hab : a < b)
    (h : ∀ {u t v : ℝ}, a ≤ u → u ≤ t → t ≤ v → v ≤ b → ∀ {p : Plane},
      p ∈ interior K.carrier → g K hv u p = 0 → g K hv v p = 0 →
      u < v → v < u+π → g K hv t p = 0) :
    ∃ p ∈ interior K.carrier, ∀ t ∈ Icc a b, g K hv t p = 0 := by
  obtain ⟨v,hv₁,hv₂,hv₃,hv₄⟩ := choose_right K hv a hab a (small_loss K hv a).self_of_nhds
  obtain ⟨p,hp,hpa,hpv⟩ := cross_exists K hv (positive_loss K hv hv₁ hv₃) hv₄
  have hcont := (g_cont K hv).comp
    ((continuous_id (X := ℝ)).prodMk (continuous_const (y := p)))
  refine ⟨p,hp,propagate (a:=a) (b:=b) (v:=v) (fun t => g K hv t p) hcont hv₁ ?_ ?_⟩
  · intro t ht
    exact h (u:=a) (t:=t) (v:=v) le_rfl ht.1 ht.2 hv₂.le hp hpa hpv hv₁ hv₃
  · intro t h₁ h₂ hi
    exact extend_cross K hv (a:=a) (b:=b) (t:=t) h₁ h₂ p (fun {_ _ _} => @h _ _ _) hi

end
end PoissonPolygons.Pardon.Sweep
