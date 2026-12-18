module
public import PoissonPolygons.Preliminaries.BinDraw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def jointDraw (z : Plane × K.States × K.States) :=
  (K.insertAt z.1 z.2.1,K.insertAt z.1 z.2.2)

theorem jointDraw_meas : Measurable K.jointDraw :=
  (K.insertAt_meas.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (K.insertAt_meas.comp (measurable_fst.prodMk measurable_snd.snd))

def joint (μ : Measure Plane) (P Q : Measure K.States) : ℕ → Measure (K.States × K.States)
  | 0 => P.prod Q
  | k+1 => (μ.prod (joint μ P Q k)).map K.jointDraw

variable (μ : Measure Plane) (P Q : Measure K.States) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

instance joint_prob (k : ℕ) : IsProbabilityMeasure (K.joint μ P Q k) := by
  induction k with
  | zero => rw [joint]; infer_instance
  | succ k ih => rw [joint]; exact Measure.isProbabilityMeasure_map K.jointDraw_meas.aemeasurable

theorem joint_fst (k : ℕ) : (K.joint μ P Q k).map Prod.fst = K.repeatDraw μ k P := by
  induction k with
  | zero => rw [joint,Measure.map_fst_prod,measure_univ,one_smul,repeatDraw]
  | succ k ih =>
    rw [joint,Measure.map_map measurable_fst K.jointDraw_meas,repeatDraw,← ih,draw]
    have H := Measure.map_prod_map μ (K.joint μ P Q k) measurable_id measurable_fst
    rw [Measure.map_id] at H
    rw [H,Measure.map_map K.insertAt_meas (measurable_id.prodMap measurable_fst)]
    rfl

theorem joint_snd (k : ℕ) : (K.joint μ P Q k).map Prod.snd = K.repeatDraw μ k Q := by
  induction k with
  | zero => rw [joint,Measure.map_snd_prod,measure_univ,one_smul,repeatDraw]
  | succ k ih =>
    rw [joint,Measure.map_map measurable_snd K.jointDraw_meas,repeatDraw,← ih,draw]
    have H := Measure.map_prod_map μ (K.joint μ P Q k) measurable_id measurable_snd
    rw [Measure.map_id] at H
    rw [H,Measure.map_map K.insertAt_meas (measurable_id.prodMap measurable_snd)]
    rfl

def wetAgree (W : Set Plane) (s : K.States × K.States) :=
  ∀ x ∈ W, x ∈ s.1.val.pts ↔ x ∈ s.2.val.pts

theorem jointDraw_agree {W : Set Plane} (z : Plane × K.States × K.States)
    (h : K.wetAgree W z.2) : K.wetAgree W (K.jointDraw z) := by
  intro x hx
  by_cases hz : z.1 ∈ K.carrier
  · simp only [jointDraw,K.insertAt_pts _ hz, Finset.mem_insert,h x hx]
  simp [jointDraw,insertAt,hz,h x hx]

def dry (W : Set Plane) (s : K.States) := ∀ x ∈ W, x ∉ s.val.pts

theorem joint_agree {W : Set Plane} (hp : ∀ᵐ s ∂P, K.dry W s)
    (hq : ∀ᵐ s ∂Q, K.dry W s) (k : ℕ) {S : Set (K.States × K.States)}
    (hm : MeasurableSet S) (hs : ∀ z, K.wetAgree W z → z ∉ S) :
    K.joint μ P Q k S = 0 := by
  induction k generalizing S with
  | zero =>
    rw [joint,Measure.prod_apply hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hp] with x hx
    suffices ∀ᵐ y ∂Q, (x,y) ∉ S from by simpa [preimage] using ae_iff.mp this
    filter_upwards [hq] with y hy
    exact hs _ (fun z hz => iff_of_false (hx z hz) (hy z hz))
  | succ k ih =>
    rw [joint,Measure.map_apply K.jointDraw_meas hm,Measure.prod_apply (K.jointDraw_meas hm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    exact Filter.Eventually.of_forall fun x =>
      ih (measurable_prodMk_left (K.jointDraw_meas hm)) (fun z hz =>
        hs _ (K.jointDraw_agree (x,z) hz))
end
end PoissonPolygons.Body
