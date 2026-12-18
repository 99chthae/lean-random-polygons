module
public import PoissonPolygons.Preliminaries.AffineMeasure
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

/-- For a closed relation on compact spaces with nonempty fibers,
the diameter of a fiber is upper semicontinuous. -/
theorem fiber_diam_closed {A X : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [MetricSpace X] (B : Set X) (hc : IsCompact B) (F : A → X → ℝ)
    (hF : Continuous (fun p : A × X => F p.1 p.2)) (g : A → ℝ) (hg : Continuous g)
    (hn : ∀ a, {x ∈ B | F a x = g a}.Nonempty) (t : ℝ) :
    IsClosed {a | t ≤ Metric.diam {x ∈ B | F a x = g a}} := by
  let pairs : Set (A × X × X) :=
    (univ ×ˢ B ×ˢ B) ∩ {p | F p.1 p.2.1 = g p.1 ∧ F p.1 p.2.2 = g p.1 ∧ t ≤ dist p.2.1 p.2.2}
  have cg : Continuous (fun p : A × X × X => g p.1) := hg.comp continuous_fst
  have cx : Continuous (fun p : A × X × X => F p.1 p.2.1) :=
    hF.comp (continuous_fst.prodMk continuous_snd.fst)
  have cy : Continuous (fun p : A × X × X => F p.1 p.2.2) :=
    hF.comp (continuous_fst.prodMk continuous_snd.snd)
  have hp : IsCompact pairs :=
    (isCompact_univ.prod (hc.prod hc)).inter_right
      ((isClosed_eq cx cg).inter ((isClosed_eq cy cg).inter
        (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd))))
  have compact (a : A) : IsCompact {x ∈ B | F a x = g a} :=
    hc.inter_right (isClosed_eq (hF.comp (continuous_const.prodMk continuous_id)) continuous_const)
  suffices {a | t ≤ Metric.diam {x ∈ B | F a x = g a}} = Prod.fst '' pairs by
    rw [this]
    exact (hp.image continuous_fst).isClosed
  ext a
  constructor
  · intro ht
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ := ((compact a).prod (compact a)).exists_isMaxOn
      ((hn a).prod (hn a)) (continuous_fst.dist continuous_snd).continuousOn
    have hm : Metric.diam {x ∈ B | F a x = g a} ≤ dist x y :=
      Metric.diam_le_of_forall_dist_le dist_nonneg fun u hu v hv =>
        hmax (show (u,v) ∈ {x ∈ B | F a x = g a} ×ˢ {x ∈ B | F a x = g a} from ⟨hu,hv⟩)
    exact ⟨(a,x,y), ⟨⟨mem_univ _,hx.1,hy.1⟩,hx.2,hy.2,le_trans ht hm⟩,rfl⟩
  · rintro ⟨⟨b,x,y⟩,⟨⟨_,hx,hy⟩,h1,h2,ht⟩,rfl⟩
    exact ht.trans (Metric.dist_le_diam_of_mem (compact b).isBounded
      ⟨hx,h1⟩ ⟨hy,h2⟩)

theorem continuous_section {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (F : A → B → ℝ) (hf : Continuous (fun p : A × B => F p.1 p.2)) (b : B) :
    Continuous (fun a => F a b) :=
  hf.comp (continuous_id.prodMk (continuous_const (y := b)))

variable (K : Body) (hV : 2 ≤ K.V)

theorem ell_closed (t : ℝ) : IsClosed {θ | t ≤ K.ell hV θ} := by
  have hl : Continuous (fun a => K.level a (K.oneArea hV)) :=
    continuous_section K.level K.continuous_level (K.oneArea hV)
  exact fiber_diam_closed K.carrier K.compact (fun a x => proj a x)
    continuous_proj _ hl (fun a => K.chord_nonempty a (K.oneArea hV)) t

theorem ell_measurable : Measurable (K.ell hV) :=
  measurable_of_Ici fun t => (K.ell_closed hV t).measurableSet

theorem chord_meets_interior (a : Real.Angle) (r : Icc 0 K.V)
    (hr : 0 < (r : ℝ)) (hr' : (r : ℝ) < K.V) :
    ∃ z ∈ interior K.carrier, proj a z = K.level a r := by
  obtain ⟨hl,he⟩ := K.level_spec a r
  obtain ⟨⟨x,hx,h0⟩,y,hy,hV'⟩ := depth_endpoints a K
  have ha := tail_strict a K
  have hleft := mem_image_of_mem (proj a) hy
  have hright := mem_image_of_mem (proj a) hx
  have left : proj a y < K.level a r :=
    (ha.lt_iff_gt hl hleft).mp (by rw [he]; exact hr'.trans_eq hV'.symm)
  have right : K.level a r < proj a x :=
    (ha.lt_iff_gt hright hl).mp (by rw [he]; exact h0.trans_lt hr)
  obtain ⟨u,hu,hu'⟩ := strip_nonempty a K hleft hl left
  obtain ⟨v,hv,hv'⟩ := strip_nonempty a K hl hright right
  exact K.convex.interior.isPreconnected.intermediate_value hu' hv'
    (proj a).continuous.continuousOn ⟨hu.2.le,hv.1.le⟩

theorem ell_pos (a : Real.Angle) : 0 < K.ell hV a := by
  let r := K.oneArea hV
  obtain ⟨z,hz,hz'⟩ := K.chord_meets_interior a r zero_lt_one
    (show (1 : ℝ) < K.V by linarith)
  have hker : LinearMap.ker (proj a).toLinearMap ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Plane])
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv0 : proj a v = 0 := hv
  have hcont : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,ht,ht'⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.mp hz)).and
    self_mem_nhdsWithin).exists
  have hne : z ≠ z + t • v := by
    exact fun h => smul_ne_zero (show 0 < t from ht').ne' hv' (add_left_cancel
      ((add_zero z).trans h).symm)
  have hm : z + t • v ∈ K.chord a r := ⟨ht,by simp [hz', hv0]⟩
  exact lt_of_lt_of_le (dist_pos.mpr hne)
    (Metric.dist_le_diam_of_mem (K.chord_compact a r).isBounded
      ⟨interior_subset hz,hz'⟩ hm)

end
end PoissonPolygons.Body
