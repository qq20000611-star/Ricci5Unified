import Ricci5.KummerUntwistBound

/-! # The product chart preserves the entire time interval and its punctured interior -/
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

variable (h : Mark.Band P.1)
include h

theorem maps (a : z ∈ Pipe.area b T) : map P z ∈ Pipe.area b T :=
  ⟨a.1,a.2.1,by change 0 < ‖off (extend (wind P) z.2)‖; rw [radius h]; exact a.2.2⟩

theorem interior (a : z ∈ Pipe.inside b T) : map P z ∈ Pipe.inside b T :=
  ⟨a.1,a.2.1,by change 0 < ‖off (extend (wind P) z.2)‖; rw [radius h]; exact a.2.2⟩

theorem onto (a : z ∈ Pipe.area b T) : ∃ y ∈ Pipe.area b T, map P y = z := by
  let x := extend (unwind P) z.2
  have m : extend (wind P) x = z.2 := by
    unfold x extend
    simp only [lateral,height,flat.symm_apply_apply,(Twisted.inverse h _).2]
    exact flat.apply_symm_apply _
  have p : 0 < ‖off x‖ := by rw [←radius h,m]; exact a.2.2
  refine ⟨(z.1,x),⟨a.1,a.2.1,p⟩,Prod.ext rfl m⟩

theorem continuity (d : ∀ i, ContinuousOn (U i) (Pipe.area b T)) (j : J) :
    ContinuousOn (field P U j) (Pipe.area b T) := by
  have a : Continuous (map P) := continuous_fst.prodMk
    ((continuous_iff_continuousAt.mpr fun x => (regular h x).continuousAt).comp continuous_snd)
  have k : ContinuousOn (fun z => live U (map P z)) (Pipe.area b T) :=
    continuousOn_pi.mpr fun i => (d i).comp a.continuousOn (fun _ => maps h)
  intro z v
  have u := (smooth_assign (jacobian P z.2) (live U (map P z)) j).continuousAt
  exact u.comp_continuousWithinAt (f:=fun y : Y => (jacobian P y.2,live U (map P y)))
    ((jet h z.2).continuousAt.comp continuousAt_snd |>.continuousWithinAt.prodMk_nhds (k z v))

end Ricci5.Untwist
