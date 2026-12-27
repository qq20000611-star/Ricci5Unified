import Ricci5.KummerCapWriteOutput

/-! # The global insertion is equivariant under all group elements -/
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

omit [FlatShape] in
theorem unturn (g : G) (h : Mark.Symm M) : sign g (embed M) = embed M := by
  change sign g (stack M - stack 0) = stack M - stack 0
  rw [map_sub,BaseMetric.unturn g h,BaseMetric.unturn g (M:=0) (fun _ _ => rfl)]

def transport (g : G) (H : Tip → BaseMetric.Path) : Tip → BaseMetric.Path :=
  fun b t x => H (g.toAdd.1+b) t (mirror g x)

theorem shifted (g : G) (v : Spin) (U : Tip → Spin) (A : Site) (p : C2) :
    raw (A.moved g) v U p = raw A v (fun b => U (g.toAdd.1+b)) p := by
  unfold raw
  change embed (localPart v U (A.index.shifted _) p) = _
  cases A.index <;> rfl

theorem action (s : Fits S) (h : Ready S T α f) (g : G) (H : Tip → BaseMetric.Path) :
    act g (send s f H) = send s f (transport g H) := by
  funext y
  obtain ⟨t,p⟩ := y
  obtain ⟨A,m⟩ := exists_good s p
  have e : f t (travel g p).2 = f t p.2 := by
    by_cases n : g.toAdd.2 = 0 <;> simp [travel,mirror,n,h.even]
  apply (A.pick p).injective
  rw [act_at g m.1]
  simp only [send,injection_eq]
  rw [extract s (h.atTime _ _) _ (m.travel g),extract s (h.atTime _ _) _ m,e,shifted]
  have l := (match_plane g ((A.source _).mp m.1).1).2
  change sign g (raw A _ _ ((A.moved g).plane (resolvedShift _ _))) = _
  rw [l]
  exact unturn g (symm _ _ _ _)

end Ricci5.CapWrite
