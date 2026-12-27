import Ricci5.KummerB4Dilate

/-! # The spatial Ricci–DeTurck operator has weight two -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (s : ℝ) (a : Frame V ι) (f : Jet V) (r : Sharp V) (g : Jet V) (b : Sharp V)

theorem dilate_vector :
    vector a (f.dilate s) r (g.dilate s) b = s • vector a f r g b := by
  simp only [vector,Frame.trace,sub_apply,Jet.dilate_d,christ_scale,←smul_sub,←Finset.smul_sum]

theorem dilate_vectorD (x : V) :
    vectorD a (f.dilate s) r (g.dilate s) b x = s^2 • vectorD a f r g b x := by
  simp only [vectorD,Frame.trace,sub_apply,dilate_dc,Jet.dilate_d,christ_scale,derivInv_apply,
    smul_apply,map_smul,←smul_neg,←smul_sub,←Finset.smul_sum]
  module

omit [FiniteDimensional ℝ V] in
theorem dilate_lie (u : V) (du : V → V) (x y : V) :
    lie (g.dilate s) (s • u) (fun z => s^2 • du z) x y = s^2 * lie g u du x y := by
  simp only [lie,Jet.dilate_val,Jet.dilate_d,smul_apply,map_smul,smul_eq_mul]
  ring

theorem dilate_modified (x y : V) :
    modified a (f.dilate s) r (g.dilate s) b x y = s^2 * modified a f r g b x y := by
  rw [modified,modified,dilate_vector,dilate_ricci,
    show vectorD a (f.dilate s) r (g.dilate s) b = fun z => s^2 • vectorD a f r g b z from
      funext (dilate_vectorD _ _ _ _ _ _),dilate_lie]
  ring

end Ricci5.Kummer.Residual
