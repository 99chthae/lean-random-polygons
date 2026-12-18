module
public import PardonAudit.Subdivision
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem no_return {a b u t v : ℝ} (he : 8 * loss K hv a b = massI K hv a b)
    (hu : a ≤ u) (ht : u ≤ t) (ht' : t ≤ v) (hv' : v ≤ b) {p : Plane}
    (hp : p ∈ interior K.carrier) (h1 : g K hv u p = 0) (h2 : g K hv v p = 0)
    (huv : u < v) (hπ : v < u+π) : g K hv t p = 0 := by
  have heq : loss K hv u t + loss K hv t v = loss K hv u v := by
    linarith [sub_eq K hv he hu ht (ht'.trans hv'),sub_eq K hv he (hu.trans ht) ht' hv',
      sub_eq K hv he hu huv.le hv', mass_add K hv u t v]
  have avoid {x : Plane} (hx : x ∈ interior K.carrier)
      (bad : ∀ᶠ y in 𝓝 x, y ∈ K.carrier → y ∈ pathSet K hv u t v ∧ y ∉ U K hv u \ U K hv v) :
      False := by
    have H := (Measure.dense_of_ae (path_ae K hv heq)) x
    obtain ⟨y,⟨hy,hy'⟩,hm⟩ := (mem_closure_iff_nhds.mp H _ (inter_mem bad
      (mem_interior_iff_mem_nhds.mp hx)))
    exact (hy hy').2 (hm (hy hy').1)
  let m := (u+v)/2
  let n := normal (m : Angle)
  have hn (r : ℝ) (hr : u ≤ r) (hr' : r ≤ v) : 0 < proj r n := by
    have h : proj r n = cos (r-m) := by
      simp [VisibleArc.proj_real,n,normal,cos_sub]
    rw [h]
    apply cos_pos_of_mem_Ioo
    unfold m
    constructor <;> linarith
  have hc (r : ℝ) : Continuous (g K hv r) := (proj _).continuous.sub continuous_const
  have near (d : Plane) (S : Set Plane) (hS : S ∈ 𝓝 p) :
      ∃ r : ℝ, 0 < r ∧ p + r • d ∈ interior K.carrier ∩ S := by
    have H : Continuous (fun r : ℝ => p + r • d) := by fun_prop
    have htend : Tendsto (fun r : ℝ => p + r • d) (𝓝[>] 0) (𝓝 p) := by
      simpa using (H.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (htend (inter_mem (isOpen_interior.mem_nhds hp) hS))).exists
  have mem (r : ℝ) (x : Plane) (hx : x ∈ K.carrier) :
      x ∈ U K hv r ↔ 0 ≤ g K hv r x :=
    ⟨fun h => sub_nonneg.mpr h.1,fun h => ⟨sub_nonneg.mp h,hx⟩⟩
  have shift (r s : ℝ) (d : Plane) :
      g K hv s (p + r • d) = g K hv s p + r * proj s d := by
    simp [g]; ring
  rcases lt_trichotomy (g K hv t p) 0 with h|h|h
  · obtain ⟨r,hr,hx,htx⟩ := near n {y | g K hv t y < 0} ((hc t).continuousAt.eventually (gt_mem_nhds h))
    have hu' : 0 < g K hv u (p+r • n) := by
      rw [shift,h1,zero_add]; exact mul_pos hr (hn u le_rfl huv.le)
    have hv'' : 0 < g K hv v (p+r • n) := by
      rw [shift,h2,zero_add]; exact mul_pos hr (hn v huv.le le_rfl)
    apply False.elim (avoid hx ?_)
    filter_upwards [(hc u).continuousAt.eventually (lt_mem_nhds hu'),
      (hc v).continuousAt.eventually (lt_mem_nhds hv''),
      (hc t).continuousAt.eventually (gt_mem_nhds (show g K hv t (p+r • n) < 0 from htx))]
      with y hy hz hw hK
    exact ⟨Or.inl ⟨(mem _ _ hK).mpr hy.le,fun h => hw.not_ge ((mem _ _ hK).mp h)⟩,
      fun h => h.2 ((mem _ _ hK).mpr hz.le)⟩
  · exact h
  · obtain ⟨r,hr,hx,htx⟩ := near (-n) {y | 0 < g K hv t y} ((hc t).continuousAt.eventually (lt_mem_nhds h))
    have hu' : g K hv u (p+r • -n) < 0 := by
      rw [shift,h1,zero_add,map_neg]; exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos (hn u le_rfl huv.le))
    have hv'' : g K hv v (p+r • -n) < 0 := by
      rw [shift,h2,zero_add,map_neg]; exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos (hn v huv.le le_rfl))
    apply False.elim (avoid hx ?_)
    filter_upwards [(hc u).continuousAt.eventually (gt_mem_nhds hu'),
      (hc v).continuousAt.eventually (gt_mem_nhds hv''),
      (hc t).continuousAt.eventually (lt_mem_nhds (show 0 < g K hv t (p+r • -n) from htx))]
      with y hy hz hw hK
    exact ⟨Or.inr ⟨(mem _ _ hK).mpr hw.le,fun h => hz.not_ge ((mem _ _ hK).mp h)⟩,
      fun h => hy.not_ge ((mem _ _ hK).mp h.1)⟩
end
end PoissonPolygons.Pardon.Sweep
