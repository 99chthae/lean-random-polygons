module
public import PoissonPolygons.Preliminaries.NormalPoisson
public import PoissonPolygons.Preliminaries.Comparison
public import PoissonPolygons.Preliminaries.Moments

/-! # The uniform rate for unit intensity -/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

/-- Two steps each spanning less than π cannot reach a full turn. -/
theorem Division.three_le_count {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv) :
    3 ≤ d.m := by
  by_contra! h
  have hm := d.mono.monotone (show d.m ≤ 2 by omega)
  have h₀ : d.a 1 < d.a 0 + π := (d.step 0).2.1
  have h₁ : d.a 2 < d.a 1 + π := (d.step 1).2.1
  linarith [d.stop, d.start]

/-- At least two thirds of the steps are complete, even if the last is truncated. -/
theorem Division.size_without_cutoff {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv)
    {b B : ℝ} (hb : 0 < b) (bounds : Pardon.MassBounds b B) :
    0 < K.L hv ∧ (d.m : ℝ) ≤ (3 / (2*b)) * K.L hv := by
  have hm : (3 : ℝ) ≤ d.m := by exact_mod_cast d.three_le_count
  have h := (d.counts hb bounds).1
  constructor
  · exact lt_of_lt_of_le (mul_pos hb (by linarith)) h
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*b)]
    nlinarith [mul_le_mul_of_nonneg_left hm hb.le]

/-- Final two comparisons in the proof of Theorem 1.1. -/
theorem rate_arithmetic {m L E V D c C B : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hB : 0 < B)
    (hsize : m ≤ D*L) (hE : E ∈ Icc (c*L) (C*L)) (hV : c*L ≤ V) :
    B * √m / V ≤ (B * √(D*C) / c) / √E := by
  have hE' := (mul_pos hc hL).trans_le hE.1
  have hV' := (mul_pos hc hL).trans_le hV
  have hs : √m * √E ≤ √(D*C) * L := by
    rw [← sqrt_mul hm, ← sqrt_sq hL.le, ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt ((mul_le_mul hsize hE.2 hE'.le (by positivity)).trans_eq (by ring))
  rw [div_le_div_iff₀ hV' (sqrt_pos.mpr hE'),mul_assoc B]
  refine (mul_le_mul_of_nonneg_left hs hB.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (by positivity))
  exact le_of_eq (by field_simp)

/-- Unit-intensity version, with the nondegeneracy needed for standardization. -/
def UnitRate : Prop :=
  ∃ C V₀ : ℝ, 0 < C ∧ 2 ≤ V₀ ∧ ∀ (K : Body), V₀ ≤ K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
    ∀ F : K.States → ℝ, F = K.vertices ∨ F = K.areaMissed →
      0 < variance F P ∧ normalDistance P (standardized P F) ≤
        C / √(∫ s, K.vertices s ∂P)

/-- The three process facts still separated in the reduction of Lemma 3.1. -/
def LocalProcessFacts : Prop :=
  ∀ (K : Body) (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
    (∀ a H, 1 ≤ H → K.ArrivalLaw P a H) ∧
    (∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full) ∧
    (∀ a, ∀ᵐ s ∂P, InjOn (proj a) (s.val.pts : Set Plane))

set_option maxHeartbeats 600000 in
theorem main_unit_reduction
    (hdepth : ∃ H₀ : ℝ, 0 < H₀ ∧ DepthComparison H₀)
    (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    (h9 : Pardon.Section9.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) (hloc : LocalProcessFacts) : UnitRate := by
  obtain ⟨ε,M,he,hM,hl⟩ := Division.lemma3_1_reduction hdepth
  obtain ⟨B,hB,hp⟩ := proposition3_3 h52 h74 hTY he.1 he.2.le hM
  obtain ⟨c,C,v,hc,hC,_,H9⟩ := h9
  obtain ⟨b,_,hb,_,bounds⟩ := Pardon.adjacent_mass h52
  let D := 3 / (2*b)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B * √(D*C) / c,max 2 v,by positivity,le_max_left _ _,?_⟩
  intro K hV P _ hP F hF
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hV
  obtain ⟨d⟩ := K.division_exists hv h52
  obtain ⟨hL,hcount⟩ := d.size_without_cutoff hb bounds
  have hstats := H9 K.carrier ⟨K.compact.isBounded,K.convex⟩ hv'
    K.States P Subtype.val hP.polygonProcess
  simp only [Pardon.tangent_total K hv] at hstats
  have hE := (hstats K.vertices (Or.inl rfl)).1
  have hvar := (hstats F hF).2
  have hpos := (mul_pos hc hL).trans_le hvar
  refine ⟨hpos,le_trans ?_ (rate_arithmetic (Nat.cast_nonneg d.m) hL hD hc hC hB
    hcount hE hvar)⟩
  obtain ⟨har,hfull,hinj⟩ := hloc K P hP
  have hbound := hl K hv d P hP har hfull hinj
  have hsum : ∃ H : Fin d.m → K.States → ℝ, (∀ i, H i = d.N i ∨ H i = d.A i) ∧
      (∀ i, Measurable (H i)) ∧ (∀ i, MemLp (H i) 2 P) ∧ ∑ i, H i = F := by
    rcases hF with rfl|rfl
    · refine ⟨d.N,fun _ => Or.inl rfl,d.N_meas,d.N_sq hP.card_sq,?_⟩
      funext s
      rw [Finset.sum_apply]
      exact (d.decompose s).1
    · refine ⟨d.A,fun _ => Or.inr rfl,d.A_meas,d.A_sq P,?_⟩
      funext s
      rw [Finset.sum_apply]
      exact (d.decompose s).2
  obtain ⟨H,hH,hm,hi,rfl⟩ := hsum
  obtain ⟨h₁,h₂⟩ := hbound H hH
  exact hp K hv d P H hP hm hi h₁ h₂ hpos

end
end PoissonPolygons.Body
