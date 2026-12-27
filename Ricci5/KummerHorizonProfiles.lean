import Ricci5.KummerHorizonRead

/-! # Smooth scaled Cartesian profiles up to the collapsed end -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : V → ℝ} {D : V → Spin} {Q : V → C2} {p : V}

theorem profiles (h : Band (D p)) (k : 0 < flatNorm (Q p)) (e : 0 ≤ B p)
    (l : ContDiffAt ℝ ∞ A p) (m : ContDiffAt ℝ ∞ B p) (n : ContDiffAt ℝ ∞ D p)
    (g : ContDiffAt ℝ ∞ Q p) :
    ContDiffAt ℝ ∞ (fun y => profile (A y) (B y) (D y) (Q y)) p := by
  have a : ContDiffAt ℝ ∞ (fun y => Radial.cutoff (A y * flatNorm (Q y))) p :=
    Radial.cutoff_smooth.contDiffAt.comp _ (f:=fun y => A y * flatNorm (Q y))
      (by unfold flatNorm; fun_prop)
  have d (w : C2) : ContDiffAt ℝ ∞ (fun y => metricTail (D y) (B y) (Q y) w) p :=
    (tail_smooth (g:=fun _ => 0) (B:=fun _ => w) h k e n g contDiffAt_const
      contDiffAt_const m).fst
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_const.add (m.mul (a.mul ((((d _).sub (d _)).sub (d _)).div_const 2)))

theorem center (A₀ : ℝ) (h : v ∈ directions) (g : 0 < flatNorm q) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Spin × C2 => profile z.1 z.2.1 z.2.2.1 z.2.2.2)
      (A₀,0,v,q) :=
  profiles (D:=fun z : ℝ × ℝ × Spin × C2 => z.2.2.1) (B:=fun z => z.2.1)
    (Q:=fun z => z.2.2.2) (A:=Prod.fst) (allowed h) g le_rfl (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)

end Ricci5.Horizon
