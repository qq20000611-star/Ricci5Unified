import Ricci5.KummerUntwistMetric

/-! # Pulling symmetric tensors through a static spatial map -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

def map (P : Rotation) (z : Y) : Y := (z.1,extend (wind P) z.2)
def jacobian (P : Rotation) (x : E) := fderiv ℝ (extend (wind P)) x
def field (P : Rotation) (U : J → Field) (j : J) (z : Y) :=
  assign (jacobian P z.2) (live U (map P z)) j
def point (P : Rotation) (z : Y) := Twisted.fixed (P,0,0) z

omit [FlatShape] in
theorem smooth_assign (D : End) (H : Fibre) (j : J) :
    ContDiffAt ℝ ∞ (fun x : End × Fibre => assign x.1 x.2 j) (D,H) :=
  assign_smooth (L:=Prod.fst) (M:=Prod.snd) contDiffAt_fst contDiffAt_snd j

structure Classical (F : Field) (z : Y) : Prop where
  space : ContDiffAt ℝ 2 (slice F z.1) z.2
  time : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1

omit [FlatShape] in
theorem Classical.mark {F : Field} (q : Classical F z) :
    Smooth 1 (Puncture.window z F) (Puncture.mark z) := by
  have e : (Puncture.mark z).1 + Puncture.bias z = z.1 := congrArg Prod.fst (Puncture.middle z)
  constructor
  · change ContDiffAt ℝ 2 (slice F ((Puncture.mark z).1 + Puncture.bias z)) z.2
    rw [e]; exact q.space
  have d : DifferentiableAt ℝ (fun t => F (t,z.2)) ((Puncture.mark z).1 + Puncture.bias z) :=
    e.symm ▸ q.time
  exact (d.comp (Puncture.mark z).1 (f:=fun t => t+Puncture.bias z) (differentiableAt_id.add_const _)).differentiableWithinAt

omit [FlatShape] in
theorem Classical.heated {F : Field} (q : Classical F z)
    (a : Puncture.deficit F z = 0) : Outer.Heated F z := by
  refine ⟨fun i => ds i (ds i F) z,fun i => ?_,?_⟩
  · refine ⟨fun t => ds i F (z.1,z.2+t • e i),?_,spatial_direction (z:=z) (F:=ds i F)
      (dx_diff q.space i) i⟩
    have j : Tendsto (fun t : ℝ => z.2+t • e i) (𝓝 0) (𝓝 z.2) := by
      simpa using ((show Continuous (fun t : ℝ => z.2+t • e i) by fun_prop).tendsto (0:ℝ))
    filter_upwards [j.eventually (q.space.eventually (by simp))] with t b
    exact line_dx (f:=slice F z.1) (b.differentiableAt (by simp))
  rw [←sub_eq_zero.mp a]
  exact q.time.hasDerivAt

end Ricci5.Untwist
