import Ricci5.KummerCapWriteCoefficient

/-! # Boundedness for the full family, including every adjusted frame -/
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

structure Ready (S T α : ℝ) (f : BaseMetric.Path) : Prop extends Transverse.Thin T α f where
  tight : ∀ t u, 36*magnitude (f t u) ≤ S

omit [FlatShape] in
theorem Ready.atTime (h : Ready S T α f) (t : ℝ) (u : Circle) : Small S (f t u) :=
  ⟨h.band _ _,h.tight _ _⟩

def Bounded (L : Prefixes ι T) (α : ℝ) (R : ι → Tip → BaseMetric.Path) :=
  ∀ z ∈ slab T, ∀ b, Transverse.Vector L α (fun a => period (R a b)) z

theorem active_bound (s : Fits S) (h : Ready S T α f) (k : Fraction α)
    (b : Bounded L α R) (A : Site) (z : Y) (m : z.2 ∈ domain S A) (e : z ∈ slab T) (c : J) :
    Uniform L α (fun i => A.take (send s f (R i)) c) z := by
  have l : Uniform L α (fun i y => raw A (period f y) (fun a => period (R i a) y) (lateral y.2) c) z := by
    unfold raw
    cases A.index with
    | cap a d => exact cap_bound h.toThin k e (b z e a) d c
    | window => simpa only [localPart,map_zero,Pi.zero_apply] using! Uniform.zero L α z
  refine l.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually
    ((BaseMetric.domain_open S A).mem_nhds m))] with y a i
  exact (congrFun (read_send (z:=y) (f:=f) s (R i) (h.atTime _ _) a) c).symm

theorem output (s : Fits S) (h : Ready S T α f) (k : Fraction α)
    (b : Bounded L α R) (l : Admissible T α W) :
    Output L l.atlas.atlas (fun i => send s f (R i)) := by
  rintro _ ⟨_,⟨A,rfl⟩,M,rfl⟩ z m e c
  have p := ((localFrame W A).target_adjust M).mp m
  exact (transfer (D:=fun i => send s f (R i)) s k (active_bound s h k b)
    ((localFrame W A).target.mp p) (z:=change M.symm z) e c).comp M.symm.contDiff.contDiffAt

end Ricci5.CapWrite
