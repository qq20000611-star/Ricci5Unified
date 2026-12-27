import Ricci5.KummerCapWriteSymmetry
import Ricci5.KummerProductAtlasEquivariance

/-! # The exact moving-moment feedback, with its compensating sign -/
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

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {D : ι → Tensor} {R : ι → Tip → BaseMetric.Path}

def shifts (f : BaseMetric.Path) (T S : ℝ) (W : Tensor) : Tip → BaseMetric.Path :=
  -CapRead.moment f T S W

def reaction (s : Fits S) (f : BaseMetric.Path) (T : ℝ) (W : Tensor) :=
  send s f (shifts f T S W)

theorem commutes (s : Fits S) (h : Ready S T α f) (g : G) (W : Tensor) :
    act g (reaction s f T W) = reaction s f T (act g W) := by
  have e : shifts f T S (act g W) = transport g (shifts f T S W) := by
    funext b t x
    simp only [shifts,Pi.neg_apply,CapRead.covariance s h.toThin,transport]
  rw [reaction,reaction,e,action s h]

theorem respects (s : Fits S) (h : Ready S T α f) : Respects T α (reaction s f T) :=
  fun W _ g _ _ => congrFun (commutes s h g W) _

theorem bounded (s : Fits S) (h : Ready S T α f) (k : Fraction α) (p : 0 < T)
    (b : CapRead.FirstData L α D) : Bounded L α (fun i => shifts f T S (D i)) := by
  intro z m a c
  simpa only [shifts,period,Pi.neg_apply,neg_one_mul] using!
    (b.bound h.toThin s k p m a c).mul (Local.const (-1))

end Ricci5.CapWrite
