module
public import PardonAudit.EndpointCaps
public import PardonAudit.LiftBase
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body.Shield
@[expose] public section
open Pardon


/-- A horizontal offset dominates the error from the nearly level base.
The same strict inequality handles the two sides from the apex. -/
theorem positive {dx dy wx wy : ℝ} (hd : 1/20 ≤ dx)
    (hy : |dy| ≤ 1/8000) (hw : 0 < wy) (hx : |wx| ≤ 300 * wy) :
    0 < dx * wy - dy * wx := by
  have h := mul_le_mul hy hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith [le_abs_self (dy*wx),mul_le_mul_of_nonneg_right hd hw.le]

theorem outside {x y u v : ℝ} (hv : v ≤ -(1/8))
    (hu : |u| ≤ 256 * -v) (hx : |x| ≤ 1/10) (hy : |y| ≤ 1/1000) :
    0 < y-v ∧ |u-x| ≤ 300 * (y-v) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hy
  exact ⟨by linarith,(abs_sub _ _).trans (by linarith)⟩

theorem apex_bound {x y u v : ℝ} (hu : 1/10 ≤ u) (hv : 1/12000 ≤ v)
    (hx : |x| ≤ 1/10) (hy : |y| ≤ 1/100000) :
    1/200000 ≤ u * v - x * y := by
  have h := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith [le_abs_self (x*y),mul_le_mul hu hv (by norm_num) (by linarith)]

def near (x a : ℝ) : Prop := |x-a| ≤ 1/1000000

theorem signs {x y m n p q u v : ℝ}
    (hx : near x (-1/16)) (hy : near y 0) (hm : near m (1/16)) (hn : near n 0)
    (hp : near p 0) (hq : near q (1/10000)) (hu : |u| ≤ 256 * -v) (hv : v ≤ -(1/8)) :
    1/200000 ≤ (m-x)*(q-y) - (p-x)*(n-y) ∧
    0 < (x-p)*(v-q) - (u-p)*(y-q) ∧
    0 < (u-p)*(n-q) - (m-p)*(v-q) ∧
    (m-x)*(v-y) - (u-x)*(n-y) < 0 := by
  simp only [near,abs_le] at hx hy hm hn hp hq
  have ha := outside (x:=p) (y:=q) hv hu (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith)
  have hb := outside (x:=x) (y:=y) hv hu (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith)
  refine ⟨apex_bound (by linarith) (by linarith) (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith),?_,?_,?_⟩
  · linarith [positive (dx:=p-x) (dy:=y-q) (by linarith)
      (by rw [abs_le];constructor <;> linarith) ha.1 ha.2]
  · linarith [positive (dx:=m-p) (dy:=q-n) (by linarith)
      (by rw [abs_le];constructor <;> linarith) ha.1 ha.2]
  · linarith [positive (dx:=m-x) (dy:=y-n) (by linarith)
      (by rw [abs_le];constructor <;> linarith) hb.1 hb.2]

end
end PoissonPolygons.Body.Shield
