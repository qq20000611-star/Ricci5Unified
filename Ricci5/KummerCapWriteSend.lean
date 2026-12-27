import Ricci5.KummerCapWriteInstall

/-! # Global time-dependent insertions indexed by the exceptional divisors -/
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

open ProductAtlas.Site
open BaseMetric (Good exists_good split_jac lateral_at Path period domain)
variable {f : BaseMetric.Path} {H K : Tip → BaseMetric.Path} {W : Tensor}

def assignment (v : Spin) (p : C2) : ChartIndex → (Tip → Spin) →ₗ[ℝ] Form C2
  | .cap b d => (insert v d p).comp (LinearMap.proj b)
  | .window _ => 0

theorem assignment_eq (v : Spin) (U : Tip → Spin) (p : C2) (i : ChartIndex) :
    assignment v p i U = localPart v U i p := by cases i <;> rfl

def injection (s : Fits S) (v : Spin) (P : FiveManifold) : (Tip → Spin) →ₗ[ℝ] Fibre :=
  let A := (exists_good s P).choose
  ((A.pick P).symm.toLinearMap.comp embed.toLinearMap).comp (assignment v (A.plane P.1) A.index)

theorem injection_eq (s : Fits S) (v : Spin) (P : FiveManifold) (U : Tip → Spin) :
    injection s v P U = install s v U P := by
  unfold injection install raw
  simp only [LinearMap.comp_apply,assignment_eq]
  rfl

def send (s : Fits S) (f : BaseMetric.Path) (H : Tip → BaseMetric.Path) : Tensor :=
  fun q => injection s (f q.1 q.2.2) q.2 (fun b => H b q.1 q.2.2)

theorem read_send (s : Fits S) (H : Tip → BaseMetric.Path)
    (h : Small S (period f z)) (m : z.2 ∈ domain S A) :
    live (A.take (send s f H)) z =
      raw A (period f z) (fun b => period (H b) z) (lateral z.2) := by
  have e : (A.chart.symm z.2).2 = Circle.exp (height z.2) := by rw [A.back]; rfl
  have n : A.plane (A.chart.symm z.2).1 = lateral z.2 := by
    rw [←lateral_at A (A.chart.symm z.2),A.chart.right_inv m.1]
  let P := A.chart.symm z.2
  change A.pick P (injection s (f z.1 P.2) P (fun b => H b z.1 P.2)) = _
  rw [injection_eq,show P.2 = _ from e]
  exact (extract s h _ m.2).trans (congrArg _ n)

end Ricci5.CapWrite
