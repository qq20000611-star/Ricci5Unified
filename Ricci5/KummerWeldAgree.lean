import Ricci5.KummerWeldBridge
import Ricci5.KummerWeldMatches

/-! # Periodic agreement of the geometric state on every overlap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {v : Room} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

variable (s₀ : Solution L l)

open ProductAtlas.Site (step)
theorem signal (r : t ∈ Ioo 0 (stop L)) (m : Good patch A P) :
    line s₀ (t,A.chart P) = Rhythm.path L l s₀.X (t+stop L) P.2 := by
  have k : (t,A.chart P) ∈ region L A := ⟨r,BaseMetric.domain_mem m⟩
  have e : Circle.exp (height (A.chart P)) = P.2 := by
    have d := congrArg Prod.snd (A.chart.left_inv m.1)
    rw [A.back] at d
    exact d
  exact (Rhythm.read s₀.mem (Epoch.active k) (height (A.chart P))).symm.trans
    (congrArg _ e)

theorem transport (m : P ∈ A.chart.source) (n : P ∈ B.chart.source) :
    (step m n).Transports (perturb s₀ A) (perturb s₀ B) := by
  filter_upwards [Site.transports m n s₀.U] with y k b using k (b+stop L)

theorem agree (r : t ∈ Ioo 0 (stop L)) (m : Good patch A P) (n : Good patch B P) :
    let e₀ := Canvas.charts m.1 n.1
    let k := Canvas.plates fits m n (Epoch.band s₀ (z:=(t,A.chart P)) ⟨r,BaseMetric.domain_mem m⟩)
    (state s₀ A (t,A.chart P)).Carries (state s₀ B (t,B.chart P))
      (Residual.change (k.regular 1) (Canvas.recast (step m.1 n.1).L) e₀.jac) := by
  have d := Epoch.ready s₀ (z:=(t,A.chart P)) ⟨r,BaseMetric.domain_mem m⟩
  have e := Epoch.ready s₀ (z:=(t,B.chart P)) ⟨r,BaseMetric.domain_mem n⟩
  have b := Epoch.band s₀ (z:=(t,A.chart P)) ⟨r,BaseMetric.domain_mem m⟩
  have l₀ := (signal s₀ r n).trans (signal s₀ r m).symm
  rw [l₀,← Canvas.step_at m.1 n.1] at e
  have g := link (Canvas.charts m.1 n.1) (transport s₀ m.1 n.1) (Canvas.plates fits m n b)
    (by rw [Mount.turn_one]; exact d) e
  rw [Canvas.step_at,Mount.turn_one] at g
  unfold state Epoch.input
  rw [l₀]
  exact g

end Ricci5.Weld
