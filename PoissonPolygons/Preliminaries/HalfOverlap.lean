module
public import PoissonPolygons.Preliminaries.AffineMeasure
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable (K : Body) (hv : 2 ≤ K.V)

def unitCap (θ : Real.Angle) := cap θ K (K.oneArea hv)

theorem unit_area (θ : Real.Angle) : volume.real (K.unitCap hv θ) = 1 :=
  cap_area θ K (K.oneArea hv)

theorem unit_sub (θ : Real.Angle) : K.unitCap hv θ ⊆ K.carrier :=
  fun _ hx => hx.2

theorem unit_meas (θ : Real.Angle) : MeasurableSet (K.unitCap hv θ) :=
  cut_meas θ K (K.level θ (K.oneArea hv))

def cuttingPair (b : ℝ) : Real.Angle × ℝ :=
  (b,K.level b (K.oneArea hv))

theorem cutting_cont : Continuous (K.cuttingPair hv) := by
  let f : ℝ → Real.Angle × Icc 0 K.V := fun b => (b,K.oneArea hv)
  have hc : Continuous f := Real.Angle.continuous_coe.prodMk continuous_const
  have hc2 := K.continuous_level.comp hc
  have hc3 := Real.Angle.continuous_coe.prodMk hc2
  exact hc3

theorem clip_eq (a : Real.Angle) (b : ℝ) :
    K.unitCap hv a ∩ K.unitCap hv b =
    {x | K.level b (K.oneArea hv) ≤ proj b x} ∩ K.unitCap hv a := by
  ext x
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,(K.unit_sub hv a h.2)⟩⟩

theorem inter_continuous (a : Real.Angle) :
    Continuous (fun b : ℝ => volume.real (K.unitCap hv a ∩ K.unitCap hv b)) := by
  have hc := (K.continuous_clipped (K.unit_sub hv a)).comp (K.cutting_cont hv)
  refine hc.congr (fun b => ?_)
  exact congrArg volume.real (K.clip_eq hv a b).symm

theorem proj_opposite (a : ℝ) (x : Plane) :
    proj (↑(a+π) : Real.Angle) x = -proj (a : Real.Angle) x := by
  have he : normal (↑(a+π) : Real.Angle) = -normal a := by
    ext i
    fin_cases i <;> simp [normal, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]
  rw [proj_eq, he, inner_neg_right, proj_eq]

/-- At V=2 there can be a whole common chord. Only its area must vanish. -/
theorem inter_opposite (a : ℝ) :
    volume.real (K.unitCap hv a ∩ K.unitCap hv (↑(a+π) : Real.Angle)) = 0 := by
  let b := (↑(a+π) : Real.Angle)
  let A := K.unitCap hv a
  let B := K.unitCap hv b
  by_cases hn : (A ∩ B).Nonempty
  · obtain ⟨x,hx,hy⟩ := hn
    have hu : A ∪ B = K.carrier := by
      refine Subset.antisymm (union_subset (K.unit_sub hv a) (K.unit_sub hv b)) ?_
      intro y h
      by_cases hg : proj (a : Real.Angle) x ≤ proj (a : Real.Angle) y
      · exact Or.inl ⟨hx.1.trans hg,h⟩
      · have hb : proj b x ≤ proj b y := by
          unfold b
          rw [proj_opposite,proj_opposite]
          exact neg_le_neg (le_of_not_ge hg)
        exact Or.inr ⟨hy.1.trans hb,h⟩
    have eq := measureReal_union_add_inter (μ := volume) (s := A) (t := B)
      (K.unit_meas hv b) (cut_finite _ _ _) (cut_finite _ _ _)
    rw [hu,K.unit_area hv a,K.unit_area hv b] at eq
    change volume.real (A ∩ B) = 0
    change 2 ≤ volume.real K.carrier at hv
    exact le_antisymm (by linarith) measureReal_nonneg
  · change volume.real (A ∩ B) = 0
    rw [not_nonempty_iff_eq_empty.mp hn,measureReal_empty]

theorem half_exists (a : ℝ) : ∃ b : ℝ, a < b ∧ b < a + π ∧
    volume.real (K.unitCap hv a ∩ K.unitCap hv b) = 1/2 := by
  have h := intermediate_value_Icc' (show a ≤ a+π by linarith [Real.pi_pos])
    (K.inter_continuous hv a).continuousOn
  have h0 := K.inter_opposite hv a
  have h1 : volume.real (K.unitCap hv a ∩ K.unitCap hv a) = 1 := by
    rw [inter_self, K.unit_area]
  obtain ⟨b,⟨hl,hu⟩,he⟩ := h (show (1:ℝ)/2 ∈ _ from ⟨by linarith, by linarith⟩)
  refine ⟨b,hl.lt_of_ne ?_,hu.lt_of_ne ?_,he⟩
  · intro hEq; rw [← hEq] at he; linarith
  · intro hEq; rw [hEq] at he; linarith

end
end PoissonPolygons.Body
