import Ricci5.KummerShelterShell

/-! # Joint smoothness of the normalized moving connection -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Twisted
open Ribbon (flow pad push)

variable {m : E → ℝ} {P : E → Pair}

theorem forward_d (h : Band (P p).1) (j : ContDiffAt ℝ ∞ m p) (l : ContDiffAt ℝ ∞ P p) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (forward (m y)) (P y)) p := by
  apply ContDiffAt.fderiv (f:=fun y => forward (m y)) _ l (n:=∞) (by simp)
  exact (Twisted.regular (f:=fun y : E × Pair => (y.2.1,m y.1)) (l:=(p,P p))
    (A:=fun y => y.2.2) h (contDiffAt_snd.fst.prodMk (j.comp _ contDiffAt_fst))
    contDiffAt_snd.snd).2

theorem pole_smooth (h : Band (f p)) (k : 0 < flatNorm (A p))
    (u : ContDiffAt ℝ ∞ f p) (j : ContDiffAt ℝ ∞ m p) (l : ContDiffAt ℝ ∞ c p)
    (g : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (fun y => pole (m y) (c y) (f y,A y)) p := by
  let B := fun y => unwind (f y,m y) (A y)
  have a : ContDiffAt ℝ ∞ B p :=
    (Twisted.regular (f:=fun y => (f y,m y)) h (u.prodMk j) g).1
  have r : 0 < flatNorm (B p) := by
    unfold B
    rwa [(stable (p:=(f p,m p)) h _).1]
  have d := forward_d (P:=fun y => (f y,B y)) h j (u.prodMk a)
  have v := lift_smooth h r l u a
  apply linear_smooth
  intro w
  exact d.clm_apply (contDiffAt_const.prodMk (v.clm_apply (contDiffAt_const (c:=w))))

theorem family (h : Band v) (k : 0 < flatNorm q) (η b : ℝ) :
    Sheet.Moving (fun z : ℝ × ℝ => modelAt z.1 z.2) (η,b) v q := by
  constructor
  · refine Twisted.smooth (f:=fun z : (ℝ × ℝ) × Pair => (z.2.1,z.1.1))
      (c:=fun z => z.1.2*magnitude z.2.1) (A:=fun z => z.2.2)
      (l:=((η,b),v,q)) h k (contDiffAt_snd.fst.prodMk contDiffAt_fst.fst) contDiffAt_snd.snd ?_
    exact contDiffAt_fst.snd.mul ((ALE.regular.area h.1).comp ((η,b),v,q)
      (f:=fun z : (ℝ × ℝ) × Pair => z.2.1) contDiffAt_snd.fst)
  exact pole_smooth (p:=((η,b),v,q)) (f:=fun z => z.2.1)
    (A:=fun z => z.2.2) (m:=fun z => z.1.1) (c:=fun z => z.1.2) h k
    contDiffAt_snd.fst contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.snd

end Ricci5.Shelter
