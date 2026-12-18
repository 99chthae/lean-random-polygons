module
public import PoissonPolygons.Preliminaries.ExtremalShape
public import PoissonPolygons.Preliminaries.RateAssembly
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

def vertexError (K : Body) (P : Measure K.States) :=
  normalDistance P (standardized P K.vertices)

def vertexRange (P : ∀ K : Body, Measure K.States) : Set ℝ :=
  (fun K : Body => K.vertexError (P K)) '' {K | K.V = 1}

theorem upper_sqrt_ratio {x y a C : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hC : 0 < C) (h : a*y ≤ x) :
    C/√x ≤ C/√a/√y := by
  rw [← div_mul_eq_div_div,← sqrt_mul ha.le]
  exact div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_sqrt h)

theorem lower_sqrt_ratio {x y A c : ℝ} (ha : 0 < A) (hx : 0 < x)
    (hc : 0 < c) (h : x ≤ A*y) :
    c/√A/√y ≤ c/√x := by
  rw [← div_mul_eq_div_div,← sqrt_mul ha.le]
  exact div_le_div_of_nonneg_left hc.le (by positivity) (sqrt_le_sqrt h)

/-- Both directions for the two extrema, without asserting attainment. -/
theorem vertex_extrema {r c C a A b B : ℝ} (hr : 1 < r)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (P : ∀ K : Body, Measure K.States) (ν : Body → ℝ)
    (H : ∀ K : Body, K.V = 1 → ν K ∈ Icc (a*log r) (A*r^(1/3:ℝ)) ∧
      K.vertexError (P K) ∈ Icc (c/√(ν K)) (C/√(ν K)))
    (hs : ∃ K : Body, K.V = 1 ∧ b*r^(1/3:ℝ) ≤ ν K)
    (hp : ∃ K : Body, K.V = 1 ∧ ν K ≤ B*log r) :
    sInf (vertexRange P) ∈ Icc (c/√A/r^(1/6:ℝ)) (C/√b/r^(1/6:ℝ)) ∧
    sSup (vertexRange P) ∈ Icc (c/√B/√(log r)) (C/√a/√(log r)) := by
  have hr' := zero_lt_one.trans hr
  have hl := log_pos hr
  rw [show r^(1/6:ℝ) = √(r^(1/3:ℝ)) by
    rw [sqrt_eq_rpow,← rpow_mul hr'.le];norm_num]
  obtain ⟨S,hS,hs⟩ := hs
  obtain ⟨T,hT,hp⟩ := hp
  have hpos (K : Body) (hK : K.V = 1) := (mul_pos ha hl).trans_le (H K hK).1.1
  have hsm : S.vertexError (P S) ∈ vertexRange P := ⟨S,hS,rfl⟩
  have htm : T.vertexError (P T) ∈ vertexRange P := ⟨T,hT,rfl⟩
  have lv : ∀ x ∈ vertexRange P, c/√A/√(r^(1/3:ℝ)) ≤ x := by
    rintro _ ⟨K,hK,rfl⟩
    exact (lower_sqrt_ratio hA (hpos K hK) hc (H K hK).1.2).trans (H K hK).2.1
  have uv : ∀ x ∈ vertexRange P, x ≤ C/√a/√(log r) := by
    rintro _ ⟨K,hK,rfl⟩
    exact (H K hK).2.2.trans (upper_sqrt_ratio ha hl hC (H K hK).1.1)
  exact ⟨⟨le_csInf ⟨_,hsm⟩ lv,(csInf_le ⟨_,lv⟩ hsm).trans
    ((H S hS).2.2.trans (upper_sqrt_ratio hb (by positivity) hC hs))⟩,
    (lower_sqrt_ratio hB (hpos T hT) hc hp).trans
      ((H T hT).2.1.trans (le_csSup ⟨_,uv⟩ htm)),csSup_le ⟨_,htm⟩ uv⟩

end
end PoissonPolygons.Body
