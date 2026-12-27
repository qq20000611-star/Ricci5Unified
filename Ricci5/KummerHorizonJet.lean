import Ricci5.KummerHorizonProfiles

/-! # Spatial metric jets with arbitrary finite or Banach parameter -/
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

open Kummer.Residual (Jet Sharp spatial Form)
open HeatGauge (eu)
open Spatial (sharp)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → E → Fibre} {c : V} {U : J → Field}

omit [FlatShape] in
theorem partial_regular {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : V → X → Z} {p : V × X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry G) p) :
    ContDiffAt ℝ ∞ (fun r : V × X => fderiv ℝ (G r.1) r.2) p := by
  apply ContDiffAt.fderiv (f:=fun r : V × X => G r.1) (g:=Prod.snd) _ contDiffAt_snd
    (n:=∞) (by simp)
  exact h.comp (p,p.2) (g:=Function.uncurry G) (f:=fun q => (q.1.1,q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

def tensor (f : E → Fibre) (x : Space5) := build (f (eu x))
def jet (f : E → Fibre) (x : E) := spatial (tensor f) (eu.symm x)
def dual (f : E → Fibre) (x : E) := sharp (ProductAtlas.sq (f x))

omit [FlatShape] in
theorem jet_smooth (h : ContDiffAt ℝ ∞ (Function.uncurry g) (c,x)) :
    ContDiffAt ℝ ∞ (fun p : V × E => jet (g p.1) p.2) (c,x) := by
  have r : ContDiffAt ℝ ∞ (Function.uncurry (fun c => tensor (g c))) (c,eu.symm x) := by
    have l : ContDiffAt ℝ ∞ (fun p : V × Space5 => g p.1 (eu p.2)) (c,eu.symm x) := by
      have n : ContDiffAt ℝ ∞ (Function.uncurry g) (c,eu (eu.symm x)) := by simpa
      exact n.comp (c,eu.symm x) (g:=Function.uncurry g) (f:=fun p => (p.1,eu p.2))
        (contDiffAt_fst.prodMk (eu.contDiff.contDiffAt.comp _ contDiffAt_snd))
    exact Spatial.smooth (G:=fun p : V × Space5 => ProductAtlas.sq (g p.1 (eu p.2)))
      (fun i j => contDiffAt_pi.mp l (key i j))
  have d := partial_regular r
  have e := partial_regular (G:=fun w => fderiv ℝ (tensor (g w))) d
  exact (r.prodMk (d.prodMk e)).comp (c,x) (f:=fun p => (p.1,eu.symm p.2))
    (contDiffAt_fst.prodMk (eu.symm.contDiff.contDiffAt.comp _ contDiffAt_snd))

end Ricci5.Horizon
