import Ricci5.KummerA1Finite

/-! # Second derivatives of scalar products, sums, and multiples -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


theorem Smooth.pscale (f : Smooth D F) (c : ℝ) (i : Dir) (e : z ∈ D) :
    pd i (fun y => c * F y) z = c * pd i F z :=
  ((Smooth.const D c).mul f).read _ e ((f.along i e).const_mul c)

variable [OpenD D]

theorem Smooth.mul2 (f : Smooth D F) (g : Smooth D G) (i j : Dir) (e : z ∈ D) :
    pd i (pd j (F*G)) z =
      pd i (pd j F) z * G z + pd j F z * pd i G z +
      (pd i F z * pd j G z + F z * pd i (pd j G) z) := by
  rw [pd_congr (f.pmul g j) _ e,
    ((f.partial j).mul g).padd (f.mul (g.partial j)) _ e,Pi.add_apply,
    (f.partial j).pmul g _ e,f.pmul (g.partial j) _ e]
  rfl

theorem Smooth.sub2 (f : Smooth D F) (g : Smooth D G) (i j : Dir) (e : z ∈ D) :
    pd i (pd j (F-G)) z = pd i (pd j F) z - pd i (pd j G) z := by
  rw [pd_congr (f.psub g j) _ e,(f.partial j).psub (g.partial j) _ e]
  rfl

theorem Smooth.add2 (f : Smooth D F) (g : Smooth D G) (i j : Dir) (e : z ∈ D) :
    pd i (pd j (F+G)) z = pd i (pd j F) z + pd i (pd j G) z := by
  rw [pd_congr (f.padd g j) _ e,(f.partial j).padd (g.partial j) _ e]
  rfl

theorem Smooth.scale2 (f : Smooth D F) (c : ℝ) (i j : Dir) (e : z ∈ D) :
    pd i (pd j (fun y => c * F y)) z = c * pd i (pd j F) z := by
  have g : EqOn (pd j (fun y => c*F y)) (fun y => c * pd j F y) D :=
    fun _ p => f.pscale c j p
  rw [pd_congr g _ e,(f.partial j).pscale _ _ e]

theorem pd2_sum {ι : Type*} {A : ι → Scalar} (s : Finset ι)
    (f : ∀ i ∈ s, Smooth D (A i)) (i j : Dir) (e : z ∈ D) :
    pd i (pd j (fun y => ∑ k ∈ s, A k y)) z = ∑ k ∈ s, pd i (pd j (A k)) z := by
  have g : EqOn (pd j (fun y => ∑ k ∈ s, A k y)) (fun y => ∑ k ∈ s, pd j (A k) y) D :=
    fun _ p => pd_sum s f j p
  rw [pd_congr g _ e,pd_sum s (fun i p => (f i p).partial j) _ e]

end Ricci5.Kummer.AxisChart
