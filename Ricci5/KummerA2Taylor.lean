import Ricci5.KummerA2Jets

/-! # A quantitative finite difference estimate along a spatial line -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F G : Field} {i : Ix} {x : E} {h a t M : ℝ}

theorem spatial_step (x : E) (i : Ix) (u : ℝ) : ‖x+u • e i-x‖ = |u| := by
  rw [add_sub_cancel_left,norm_smul,norm_e,mul_one,Real.norm_eq_abs]

theorem close_step (i : Ix) {u : ℝ} (d : |u| ≤ h) (t : ℝ) (x : E) :
    Near (t,x) (t,x+u • e i) h :=
  ⟨(spatial_step _ _ _).trans_le d,by simp [sq_nonneg]⟩

theorem Spatial.taylor (d : Spatial i F G t) (g : Osc univ G a M) (p : 0 < h) (x : E) :
    |F (t,x+h • e i) - F (t,x) - h * G (t,x)| ≤ M * h^a * h := by
  let k := fun u : ℝ => F (t,x+u • e i) - u * G (t,x)
  have j (u : ℝ) : HasDerivAt k (G (t,x+u • e i) - G (t,x)) u := by
    simpa only [k,one_mul] using! (d.slide x u).sub ((hasDerivAt_id' u).mul_const (G (t,x)))
  have e := real_segment j (u:=0) (v:=h) (C:=M*h^a) (fun s r => by
    rw [uIcc_of_le p.le] at r
    exact g (mem_univ _) (mem_univ _) p (close_step i
      ((abs_of_nonneg r.1).trans_le r.2) t x))
  simp only [k,zero_smul,add_zero,zero_mul,sub_zero,abs_of_pos p] at e
  rwa [sub_right_comm] at e

theorem Spatial.interp (d : Spatial i F G t) (g : Osc univ G a M) (p : 0 < h) (x : E) :
    h * |G (t,x)| ≤ |F (t,x+h • e i)| + |F (t,x)| + M * h^a * h := by
  rw [←show |h * G (t,x)| = h * |G (t,x)| by rw [abs_mul,abs_of_pos p]]
  have j := d.taylor g p x
  rw [abs_sub_comm] at j
  have q := (abs_sub_abs_le_abs_sub _ _).trans j
  linarith [abs_sub (F (t,x+h • e i)) (F (t,x))]

end Ricci5.Kummer.AxisHeat
