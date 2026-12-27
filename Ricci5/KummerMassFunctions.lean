import Ricci5.KummerMassBody
import Ricci5.KummerAreaCoordinate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint smoothness of the volume factor and the individual cap scales.
The strict positivity estimates hold also on the boundary of the closed
parameter ball, so the derivatives here are ambient derivatives. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

abbrev MassData := (ℝ × (Tip → ℝ)) × (Tip → ℝ)

def massInput (x : MassData) : Tip → ℝ := x.1.1⁻¹ • x.2

def massRoot (x : MassData) : ℝ := Real.sqrt (massRad x.1.2 (massInput x))

def massFactor (x : MassData) : ℝ := massRoot x * x.1.1

def massScales (x : MassData) (b : Tip) : ℝ :=
  Real.sqrt ((1 + massInput x b / Real.pi) / massRoot x)

theorem mass_smooth {x : MassData} (hc : 0 < x.1.1) (hw : x.1.2 ∈ massBody)
    (hv : massInput x ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    ContDiffAt ℝ (⊤ : ℕ∞) massFactor x ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (massFactor z)⁻¹) x ∧
    ContDiffAt ℝ (⊤ : ℕ∞) massScales x := by
  have c : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MassData => z.1.1) x :=
    contDiffAt_fst.fst
  have w : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MassData => z.1.2) x :=
    contDiffAt_fst.snd
  have v : ContDiffAt ℝ (⊤ : ℕ∞) massInput x :=
    (c.inv hc.ne').smul contDiffAt_snd
  have a (b : Tip) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => 1 + massInput z b / Real.pi) x :=
    contDiffAt_const.add ((contDiffAt_pi.mp v b).div_const _)
  have r : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : MassData => massRad z.1.2 (massInput z)) x := by
    unfold massRad
    exact contDiffAt_const.add (ContDiffAt.sum (s:=Finset.univ) fun b _ =>
      (((a b).pow 2).sub contDiffAt_const).mul (contDiffAt_pi.mp w b))
  have hp := massRad_pos hw hv
  have hr : 0 < massRoot x := Real.sqrt_pos.mpr hp
  have root : ContDiffAt ℝ (⊤ : ℕ∞) massRoot x := r.sqrt hp.ne'
  have factor : ContDiffAt ℝ (⊤ : ℕ∞) massFactor x := root.mul c
  refine ⟨factor, factor.inv (mul_pos hr hc).ne', contDiffAt_pi.mpr fun b => ?_⟩
  have low : 0 < 1 + massInput x b / Real.pi :=
    lt_of_lt_of_le (by norm_num) (balance_ratio_bounds hv b).1
  exact ((a b).div root hr.ne').sqrt (div_pos low hr).ne'

end Ricci5.Kummer.RealGeometry
