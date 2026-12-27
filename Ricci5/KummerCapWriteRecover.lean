import Ricci5.KummerCapWriteSend

/-! # Reading an inserted tensor recovers the exact compact ALE test -/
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

theorem read_back (s : Fits S) (H : Tip → BaseMetric.Path) (b : Tip)
    (h : Small S (f t (Circle.exp r))) :
    CapRead.field S b (send s f H) t r = put (f t (Circle.exp r)) (H b t (Circle.exp r)) := by
  funext d p
  by_cases m : p ∈ affineDomain
  · obtain ⟨a,k⟩ := arc_at r
    have l := CapRead.place b d m k
    have n : flat (p,r) ∈ domain S (CapRead.site b d a) :=
      ⟨l,(CapRead.site b d a).chart.map_target l,mem_univ _⟩
    have e : Small S (period f (t,flat (p,r))) := by
      simpa only [period,height,flat.symm_apply_apply] using h
    rw [CapRead.at_site m k,read_send s H e n,raw,retrieve (symm _ _ _ _)]
    simp only [period,lateral,height,flat.symm_apply_apply]
    exact keep s h.toBand h.tight _ _ _
  have e := lt_of_not_ge (mt (CapRead.inside s (p:=p)) m)
  rw [CapRead.outside s m,outside h.toBand (h.tight.trans (by linarith [s.pos] : S ≤ radiusSq p))]

theorem exact_insertion (s : Fits S) (H : Tip → BaseMetric.Path) (b : Tip)
    (h : Small S (f t (Circle.exp r))) {x : EguchiHanson.Space4} (m : x ∈ EguchiHanson.chart 0) :
    BoltFrame.material (CapRead.field S b (send s f H) t r) x =
    ALE.inject (f t (Circle.exp r)) (H b t (Circle.exp r)) x := by
  rw [read_back s H b h,realize h.toBand _ m]

end Ricci5.CapWrite
