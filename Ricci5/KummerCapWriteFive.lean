import Ricci5.KummerCapWriteDescent

/-! # A linear vertical insertion with zero axial and mixed components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

variable [FlatShape]

open Kummer.Forms Kummer.AxisHeat
variable {U V : Tip → Spin}

open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack value_stack)
open Collar (Fits)
variable {M : Form C2} {x y : E} {T α t : ℝ} {z : Y} {P Q : FiveManifold}
  {A B : Site} {c : J}

def embed : Form C2 →L[ℝ] Fibre :=
  Kummer.Residual.bundle (fun M => stack M - stack 0)
    (by intro M N; funext c; simp [stack,ProductAtlas.read,BaseMetric.block_eval] )
    (by intro r M; funext c; simp [stack,ProductAtlas.read,BaseMetric.block_eval])

omit [FlatShape] in
theorem embed_value (h : Mark.Symm M) (x y : E) :
    value (embed M) x y = M (lateral x) (lateral y) := by
  change value (stack M - stack 0) x y = _
  have l (U W : Fibre) : value (U-W) x y = value U x y - value W x y := by
    simp [value_sum,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [l,value_stack h,value_stack (M:=0) (fun _ _ => rfl)]
  simp

omit [FlatShape] in
theorem retrieve (h : Mark.Symm M) : CapRead.block (embed M) = M := by
  apply ContinuousLinearMap.ext
  intro i
  apply ContinuousLinearMap.ext
  intro j
  simp only [CapRead.block_eq,embed_value h,CapRead.embed_eq,lateral,flat.symm_apply_apply]

end Ricci5.CapWrite
