module
public import PoissonPolygons.Preliminaries.AffineMeasure

/-! # Arc mass in real lifts, including the seam of the circle -/

open Real MeasureTheory Set
namespace PoissonPolygons.Body

public section

variable (K : Body) (hV : 2 ≤ K.V)

theorem arcMass_self (a : ℝ) : K.arcMass hV a a = 0 := by
  simp [arcMass, measureReal_def]

theorem arcMass_zero : K.arcMass hV 0 0 = 0 := K.arcMass_self hV 0

theorem arcMass_turn (a : ℝ) : K.arcMass hV a (a + 2*π) = K.L hV := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have he : (fun t : ℝ => (t : Angle)) '' Icc a (a + 2*π) = univ :=
    AddCircle.coe_image_Icc_eq (2*π) a
  rw [arcMass, he, L]

theorem arcMass_full : K.arcMass hV 0 (2*π) = K.L hV := by
  simpa using K.arcMass_turn hV 0

theorem arcMass_mono : Monotone (K.arcMass hV 0) := by
  intro a b hab
  exact measureReal_mono (image_mono (Icc_subset_Icc_right hab))

/-- Adjacent closed arcs within one turn are disjoint up to the common endpoint
and, for a full turn, the shared seam. This includes degenerate singleton arcs. -/
theorem arcMass_add {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ a + 2*π) :
    K.arcMass hV a d = K.arcMass hV a b + K.arcMass hV b d := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  let f := fun t : ℝ => (t : Angle)
  have hc : Continuous f := AddCircle.continuous_mk' (2*π)
  have hs : f '' Icc a b ∩ f '' Icc b d ⊆ {f b, f d} := by
    rintro z ⟨⟨x,hx,rfl⟩,⟨y,hy,hyx⟩⟩
    rcases hy.2.eq_or_lt with he|he
    · exact Or.inr (hyx.symm.trans (congrArg f he))
    have hx' : x ∈ Ico a (a + 2 * π) :=
      ⟨hx.1, lt_of_le_of_lt (hx.2.trans hy.1) (he.trans_le hd)⟩
    have hy' : y ∈ Ico a (a + 2 * π) := ⟨hab.trans hy.1, he.trans_le hd⟩
    have heq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hx').mp hyx
    exact Or.inl (congrArg f (hx.2.antisymm (hy.1.trans_eq heq)))
  have ht : MeasurableSet (f '' Icc b d) := (isCompact_Icc.image hc).measurableSet
  have hdis : AEDisjoint (K.mu hV) (f '' Icc a b) (f '' Icc b d) :=
    measure_mono_null hs (((finite_singleton (f d)).insert (f b)).measure_zero _)
  unfold arcMass
  rw [← Icc_union_Icc_eq_Icc hab hbd, image_union, measureReal_union₀ ht.nullMeasurableSet hdis]

theorem arcMass_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π) :
    K.arcMass hV 0 b - K.arcMass hV 0 a = K.arcMass hV a b := by
  rw [K.arcMass_add hV ha hab (by simpa using hb), add_sub_cancel_left]

theorem arcMass_compl {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*π) :
    K.L hV - (K.arcMass hV 0 b - K.arcMass hV 0 a) = K.arcMass hV b (a+2*π) := by
  rw [K.arcMass_sub hV ha hab hb, ← K.arcMass_turn hV a,
    K.arcMass_add hV hab (show b ≤ a + 2*π by linarith) le_rfl, add_sub_cancel_left]

end
end PoissonPolygons.Body
