import Ricci5.KummerEpochChart

/-! # Vanishing of the covariant evolution operator on the whole open chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

variable (s₀ : Solution L l)

open Kummer.Residual (Shift)
omit [FlatShape] in
theorem split (G : Input C2) (J : Jet Room) (d : Form Room) (p q : Room) :
    G.shift.operator frame 1 G.base G.ref (G.base+J) (G.inv J) (G.dt+d) G.twist G.motion
      G.slope 0 0 p q = d p q + G.flow frame J p q := by
  rw [G.flow_eq]
  simp only [Shift.operator,Shift.evolution,add_apply]
  abel

theorem operator (m : z ∈ region L A) (p q : Room) :
    (chart s₀ A).op (stop L) z p q = 0 := by
  have r := (ready s₀ m).sound.regular
  unfold Render.Chart.op
  rw [pulse s₀ m]
  dsimp only
  rw [Sheet.shear_eq r,Sheet.pulse_time r,Sheet.velocity,Sheet.velocity_d r]
  exact (split (input s₀ A z) (sample (perturb s₀ A) z)
    (decode (timeRate (stop L) (perturb s₀ A) z)) p q).trans (flow s₀ m p q)

end Ricci5.Epoch
