module
public import PardonAudit.SweepWedge
public import PardonAudit.Endpoint
public import PoissonPolygons.Preliminaries.Chord
public import PardonAudit.GrowthSlice
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

variable (K : Body) (hv : 1 < K.V)

theorem g_cont : Continuous (fun p : ℝ × Plane => g K hv p.1 p.2) :=
  (continuous_proj.comp ((Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd)).sub
    ((cutting_cont K hv).snd.comp continuous_fst)

theorem nearby_aux (S : Set Plane) (hS : IsCompact S) (f : ℝ → Plane → ℝ)
    (hg : Continuous (fun t : ℝ × Plane => f t.1 t.2)) (a c : ℝ)
    (hc : ∀ x ∈ S, ∀ y ∈ S, f a x = 0 → f a y = 0 → dist x y < c) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ S, ∀ y ∈ S, 0 ≤ f a x → f b x ≤ 0 → 0 ≤ f b y → f a y ≤ 0 → dist x y < c := by
  let X := ℝ × Plane × Plane
  let p : X → Plane := fun t => t.2.1
  let q : X → Plane := fun t => t.2.2
  have hp : Continuous p := continuous_snd.fst
  have hq : Continuous q := continuous_snd.snd
  let B : Set X := {t | c ≤ dist (p t) (q t)} ∩
    ({t | 0 ≤ f a (p t)} ∩ ({t | f t.1 (p t) ≤ 0} ∩
    ({t | 0 ≤ f t.1 (q t)} ∩ {t | f a (q t) ≤ 0})))

  have hB : IsClosed B := (isClosed_le continuous_const (hp.dist hq)).inter
    ((isClosed_le continuous_const (hg.comp (continuous_const.prodMk hp))).inter
    ((isClosed_le (hg.comp (continuous_fst.prodMk hp)) continuous_const).inter
    ((isClosed_le continuous_const (hg.comp (continuous_fst.prodMk hq))).inter
    (isClosed_le (hg.comp (continuous_const.prodMk hq)) continuous_const))))
  have hn : ({a} : Set ℝ) ×ˢ (S ×ˢ S) ⊆ Bᶜ := by
    rintro ⟨b,x,y⟩ ⟨he,hx,hy⟩ ⟨hd,h₁,h₂,h₃,h₄⟩
    change b = a at he
    subst b
    exact (hc x hx y hy (le_antisymm h₂ h₁) (le_antisymm h₄ h₃)).not_ge hd
  obtain ⟨U,V,ho,_,ha,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (hS.prod hS) hB.isOpen_compl hn
  filter_upwards [ho.mem_nhds (singleton_subset_iff.mp ha)] with b hb
  intro x hx y hy h₁ h₂ h₃ h₄
  have hh : (b,x,y) ∈ Bᶜ := hsub ⟨hb,hv ⟨hx,hy⟩⟩
  exact lt_of_not_ge (fun he => hh ⟨he,h₁,h₂,h₃,h₄⟩)

theorem nearby (a : ℝ) {c : ℝ} (hc : length K hv a < c) :
    ∀ᶠ b : ℝ in 𝓝 a, ∀ x ∈ U K hv a \ U K hv b, ∀ y ∈ U K hv b \ U K hv a, dist x y < c := by
  have h (x : Plane) (hx : x ∈ K.carrier) (y : Plane) (hy : y ∈ K.carrier)
      (hx' : g K hv a x = 0) (hy' : g K hv a y = 0) : dist x y < c :=
    lt_of_le_of_lt (Metric.dist_le_diam_of_mem (K.chord_compact a (unit K hv)).isBounded
      (show x ∈ K.chord a (unit K hv) from ⟨hx,sub_eq_zero.mp hx'⟩)
      (show y ∈ K.chord a (unit K hv) from ⟨hy,sub_eq_zero.mp hy'⟩)) hc
  filter_upwards [nearby_aux K.carrier K.compact (g K hv) (g_cont K hv) a c h] with b hb
  intro x hx y hy
  obtain ⟨h₁,h₂,h₃⟩ := signs K hv hx
  obtain ⟨h₄,h₅,h₆⟩ := signs K hv hy
  exact hb x h₁ y h₄ h₂ h₃.le h₅ h₆.le

theorem interior_pair (a : Angle) {d : ℝ} (hd : d < length K hv a) :
    ∃ x ∈ interior K.carrier, ∃ y ∈ interior K.carrier,
      proj a x = K.level a (unit K hv) ∧ proj a y = K.level a (unit K hv) ∧ d < dist x y := by
  let r := unit K hv
  obtain ⟨z,hz,hz'⟩ := K.chord_meets_interior a r zero_lt_one
    (show (1:ℝ) < K.V by linarith)
  obtain ⟨x,hx,y,hy,_,he⟩ := diam_attained (K.chord_compact a r) (K.chord_nonempty a r)
  let f (p : Plane) (t : ℝ) := t • z + (1-t) • p
  have h : Continuous (fun t => dist (f x t) (f y t)) := by unfold f; fun_prop
  have h₀ : d < dist (f x 0) (f y 0) := by simpa [f] using hd.trans_eq he
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), d < dist (f x t) (f y t) :=
    (h.continuousWithinAt.tendsto).eventually (lt_mem_nhds h₀)
  obtain ⟨t,ht,ht',ht''⟩ := (H.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  change 0 < t at ht'
  change t < 1 at ht''
  have hh (p : Plane) (hp : p ∈ K.chord a r) :
      f p t ∈ interior K.carrier ∧ proj a (f p t) = K.level a r := by
    refine ⟨K.convex.combo_interior_self_mem_interior hz hp.1 ht' (by linarith) (by ring),?_⟩
    simp [f,map_add,hz',hp.2]
    ring
  exact ⟨_,(hh x hx).1,_,(hh y hy).1,(hh x hx).2,(hh y hy).2,ht⟩

theorem ell_lower (a : ℝ) {d : ℝ} (hd : d < length K hv a) :
    ∀ᶠ b : ℝ in 𝓝 a, d < length K hv b := by
  obtain ⟨x,hx,y,hy,h₁,h₂,hxy⟩ := interior_pair K hv a hd
  let f (p : Plane) (b : ℝ) := p - g K hv b p • normal b
  have cf (p : Plane) : Continuous (f p) :=
    continuous_const.sub (((g_cont K hv).comp (continuous_id.prodMk continuous_const)).smul
      (continuous_normal.comp Angle.continuous_coe))
  have fx : f x a = x := by simp [f,g,h₁]
  have fy : f y a = y := by simp [f,g,h₂]
  have ht := ((cf x).dist (cf y)).continuousAt (x := a)
  have he : d < dist (f x a) (f y a) := by rwa [fx,fy]
  filter_upwards [(cf x).continuousAt (x := a) (isOpen_interior.mem_nhds (fx.symm ▸ hx)),
    (cf y).continuousAt (x := a) (isOpen_interior.mem_nhds (fy.symm ▸ hy)),
    ht (Ioi_mem_nhds he)] with b bx by' hb
  have hf (p : Plane) (hp : f p b ∈ interior K.carrier) : f p b ∈ K.chord b (unit K hv) := by
    refine ⟨interior_subset hp,?_⟩
    simp [f,g,proj_normal]
  exact lt_of_lt_of_le (show d < dist (f x b) (f y b) from hb)
    (Metric.dist_le_diam_of_mem (K.chord_compact _ _).isBounded (hf x bx) (hf y by'))
end
end PoissonPolygons.Pardon.Sweep
