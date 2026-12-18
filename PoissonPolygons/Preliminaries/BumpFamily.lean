module
public import PoissonPolygons.Preliminaries.Shield
public import PoissonPolygons.Preliminaries.BumpGain
public import PoissonPolygons.Preliminaries.MeanUpper
public import PoissonPolygons.Preliminaries.MainScaling

open MeasureTheory Set Real ProbabilityTheory
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

theorem protected_family :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (K : Body) (hv : 2 ≤ K.V),
    ∃ d : Angle → TestData K c, (∀ a, Bump.Protected (d a)) ∧
      ∀ a b, volume.real (K.unitCap hv a ∩ K.unitCap hv b) < c →
        Disjoint (d a).D (d b).U := by
  obtain ⟨r,hr,H⟩ := shield
  let c := min 1 (r/8)
  have hc : c ≤ r/8 := min_le_right _ _
  have hcr : c ≤ r := by linarith
  refine ⟨c,lt_min one_pos (by positivity),min_le_left _ _,?_⟩
  intro K hv
  have aux (a : Angle) : ∃ d : TestData K c, d.U = K.unitCap hv a ∧ Bump.Protected d ∧
      ∀ b, volume.real (K.unitCap hv a ∩ K.unitCap hv b) < c → Disjoint d.D (K.unitCap hv b) := by
    obtain ⟨A,B,D,mA,mB,mD,aU,bU,dU,ab,ad,bd,va,vb,vd,hit,prot⟩ := H K hv a
    refine ⟨⟨K.unitCap hv a,A,B,D,K.unit_meas hv a,mA,mB,mD,K.unit_sub hv a,aU,bU,dU,
      ab,ad,bd,K.unit_area hv a,hcr.trans va,hcr.trans vb,hcr.trans vd⟩,rfl,?_,?_⟩
    · intro x hx y hy z hz
      obtain ⟨hdet,out⟩ := prot x hx y hy z hz
      refine ⟨(show 8*c ≤ r by linarith).trans hdet,?_⟩
      intro w hw
      obtain ⟨h₁,h₂,h₃⟩ := out w hw
      exact ⟨h₁,by rw [Bump.side_cyclic];exact h₂,h₃⟩
    intro b hb
    exact disjoint_left.mpr fun w hw hw' => hb.not_ge (hcr.trans (hit b ⟨w,hw,hw'⟩))
  choose d hd using aux
  exact ⟨d,fun a => (hd a).2.1,fun a b h => by rw [(hd b).1];exact (hd a).2.2 b h⟩

theorem score_moments (K : Body) (hv : 2 ≤ K.V) {P : Measure K.States}
    [IsProbabilityMeasure P] (hp : K.IsUnitPoisson P) :
    (Measurable K.vertices ∧ MemLp K.vertices 2 P) ∧
    (Measurable K.areaMissed ∧ MemLp K.areaMissed 2 P) := by
  obtain ⟨d⟩ := K.division_exists hv Pardon.equation52
  obtain ⟨hn,ha⟩ := K.global_measurable d
  refine ⟨⟨hn,?_⟩,ha,?_⟩
  · rw [show K.vertices = fun s => ∑ i, d.N i s from funext fun s => (d.decompose s).1.symm]
    exact memLp_finset_sum _ (fun i _ => d.N_sq hp.card_sq i)
  rw [show K.areaMissed = fun s => ∑ i, d.A i s from funext fun s => (d.decompose s).2.symm]
  exact memLp_finset_sum _ (fun i _ => d.A_sq P i)
end
end PoissonPolygons.Body
