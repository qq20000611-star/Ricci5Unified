import Ricci5.KummerB4Leaf

/-! # Positivity and the inverse of the axial reference -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
namespace Jet
variable {G : Jet (Space X)} {g : Jet X} {k : ℝ} {b : Sharp X}
namespace Orthogonal
variable (h : G.Orthogonal k) (m : G.leaf.Metric b) (hp : 0 < k)
include h m hp

theorem pos (x : Space X) (e : x ≠ 0) : 0 < G.val x x := by
  rw [h.full, mul_assoc,←sq]
  by_cases v0 : v x = 0
  · have q0 : q x ≠ 0 := fun eq => e (space_ext (eq.trans (map_zero q).symm)
        (v0.trans (map_zero v).symm))
    simpa [v0] using mul_pos hp (sq_pos_of_ne_zero q0)
  exact add_pos_of_nonneg_of_pos (by positivity) (m.positive _ v0)

theorem inverse (f : Dual (Space X)) : G.val (sharpBlock k b f) = f := by
  apply ContinuousLinearMap.ext; intro x
  rw [h.full]
  have e := congrArg f (decompose x)
  rw [map_add,map_smul,smul_eq_mul] at e
  simp only [sharpBlock_apply,map_add,map_smul,q_up,v_up,q_axis,v_axis,smul_zero,
    add_zero,zero_add,smul_eq_mul,mul_one,m.right,ContinuousLinearMap.comp_apply,up_v]
  rw [mul_inv_cancel_left₀ hp.ne',mul_comm]
  exact e.symm

theorem metric : G.Metric (sharpBlock k b) := by
  refine ⟨h.toSym,h.pos m hp,h.inverse m hp,?_⟩
  intro x
  apply space_ext
  · simp only [sharpBlock_apply,map_add,map_smul,q_up,q_axis,smul_eq_mul,mul_one,
      add_zero,h.pairing,inv_mul_cancel_left₀ hp.ne']
  · have e : (G.val x).comp up = G.leaf.val (v x) :=
      ContinuousLinearMap.ext (h.vert x)
    simp only [sharpBlock_apply,map_add,map_smul,v_axis,smul_zero,zero_add,v_up,e,m.left]

theorem ricci_split (a : Frame X ι) (x y : Space X) :
    ricci a.axial G (sharpBlock k b) x y =
    k⁻¹ * G.val (riem G (sharpBlock k b) x y axis) axis +
    ∑ i, G.val (riem G (sharpBlock k b) x y (up (a.e i))) (up (b (a.l i))) := by
  rw [ricci,Frame.tr_axial,h.pairing,inv_mul_cancel_left₀ hp.ne']
  simp only [h.vert,m.right,m.base (b _) _ |>.symm]

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
