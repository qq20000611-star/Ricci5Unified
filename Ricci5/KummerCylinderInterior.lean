import Ricci5.KummerCylinderSelect

/-! # Whole-space heat estimate on a shrinking neighborhood -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

theorem WindowData.par (p : WindowData l T α f z R ε) (t : 0 < T) (s : T ≤ 1)
    (k : Fraction α) (v : 0 < ε) (m : Mask z r R) :
    ∀ᶠ n in l, Par T (tower T (m.u * f n)) 2 α (cost₂ α * (3*ε)) := by
  have e := masked m t k p.small p.first p.sup v p.osc
    (p.classicalAt.mono fun _ b _ a => (b _ a).1)
  filter_upwards [p.classicalAt,e] with n h w
  have a := trial m (F:=f n) (fun y b => ⟨(h y b).1,(h y b).2.1⟩)
    (fun y b => (h y b).2.2) t
  exact (trial_heat a).estimate (extend_rough k (by positivity) w.sup w.osc) (by simpa)

theorem tower_local (h : F =ᶠ[𝓝 y] G) (T : ℝ) (w : Word) : tower T F w y = tower T G w y := by
  have a (i) := (same_ds h i).eq_of_nhds
  have b (i j) := (same_ds (same_ds h j) i).eq_of_nhds
  unfold tower
  split <;> first | rfl | exact h.eq_of_nhds | exact (same_rate (T:=T) h).eq_of_nhds | apply a | apply b

theorem local_whole (p : Par T (tower T F) 2 α M)
    (d : D ⊆ slab T) (h : ∀ y ∈ D, F =ᶠ[𝓝 y] G) : Whole D (tower T G) 2 α M := by
  have e (y) (b : y ∈ D) := tower_local (h y b) T
  constructor
  · intro w v y b
    rw [←e y b]; exact p.estimates.sup w v y (d b)
  · intro w v x a y b r c u
    rw [←e y b,←e x a]; exact p.estimates.top w v (d a) (d b) c u
  intro w v x a y b r c u j
  rw [←e y b,←e x a]; exact p.estimates.time w v (d a) (d b) c u j

def Vanishing (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∀ ε > 0, ∃ D ∈ 𝓝[slab T] z, ∀ᶠ n in l, Whole D (tower T (f n)) 2 α ε

theorem Input.interior (p : Input l T α f z) (t : 0 < T) (s : T ≤ 1)
    (k : Fraction α) : Vanishing l T α f z := by
  intro ε w
  have u : 0 < cost₂ α := zero_lt_one.trans_le (roughCost_one zero_lt_one k)
  have v : 0 < ε / (cost₂ α * 3) := by positivity
  obtain ⟨R,b⟩ := p.select v
  have g := b.pos
  let m := mask z (r:=R/2) (s:=R) (by linarith) (by linarith)
  have a := b.par t s k v m
  rw [show cost₂ α * (3*(ε / (cost₂ α * 3))) = ε by field_simp] at a
  refine ⟨_,disk_nhds (show 0 < R/4 by positivity),?_⟩
  filter_upwards [a] with n j
  apply local_whole j inter_subset_right
  intro y h
  have d : y ∈ ball z (R/2) := closedBall_subset_ball (by linarith : R/4 < R/2) h.1
  filter_upwards [isOpen_ball.mem_nhds d] with x c
  rw [Pi.mul_apply,m.one _ (ball_subset_closedBall c),one_mul]

end Ricci5.Cylinder
