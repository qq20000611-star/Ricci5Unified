import Ricci5.KummerA2Uniqueness

/-! # Quadratic localization for the full Euclidean heat equation -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

def penalty (K ε : ℝ) (z : Y) := (K + 11*ε)*z.1 + ε*‖z.2‖^2
def corrected (F : Field) (K ε : ℝ) := F - penalty K ε

theorem line_cost (K ε t s : ℝ) (x : E) (i : Ix) :
    HasDerivAt (fun r : ℝ => penalty K ε (t,x+r • e i))
      (ε*(2*⟪x,e i⟫+2*s)) s := by
  have l : (fun r : ℝ => penalty K ε (t,x+r • e i)) =
      fun r : ℝ => (K+11*ε)*t + ε*(‖x‖^2 + 2*⟪x,e i⟫*r + r^2) := by
    funext r
    simp [penalty,norm_add_sq_real,real_inner_smul_right,norm_smul,sq_abs]
    ring_nf
    simp
  rw [l]
  convert (((((hasDerivAt_id' s).const_mul (2*⟪x,e i⟫)).const_add (‖x‖^2)).add
    ((hasDerivAt_id' s).pow 2)).const_mul ε).const_add ((K + 11*ε)*t) using 1
  norm_num

theorem maximum_spatial (d : Jets (Icc 0 T) V 2) (x : z ∈ slab T)
    (m : ∀ y ∈ slab T, corrected (V []) K ε y ≤ corrected (V []) K ε z) (i : Ix) :
    V (second i) z ≤ 2*ε := by
  let f (s : ℝ) := corrected (V []) K ε (z.1,z.2+s • e i)
  let u (s : ℝ) := V [some i] (z.1,z.2+s • e i) - ε*(2*⟪z.2,e i⟫+2*s)
  have q (s) : f s ≤ f 0 := by simpa [f] using m (z.1,z.2+s • e i) x
  have k (s) : HasDerivAt f (u s) s :=
    ((d.space [] (by decide) i z.1 x).slide z.2 s).sub (line_cost K ε _ s _ i)
  have l : HasDerivAt u (V (second i) z - 2*ε) 0 := by
    convert (d.space [some i] (by simp [cost]) i z.1 x z.2).sub
      ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*⟪z.2,e i⟫)).const_mul ε) using 1
    simp [second,mul_comm]
  exact sub_nonpos.mp (maximum_second q k l)

theorem maximum_rate (d : Jets (Icc 0 T) V 2) (x : z ∈ slab T) (g : 0 < z.1)
    (m : ∀ y ∈ slab T, corrected (V []) K ε y ≤ corrected (V []) K ε z) :
    K + ε ≤ P V z := by
  have k : 0 ≤ V dt z - (K+11*ε) := by
    apply maximum_time (f:=fun s => corrected (V []) K ε (s,z.2)) g x.2
      (fun s p => m _ p)
    exact (d.time [] (by decide) z.2 z.1 x).sub
      (by simpa only [mul_one,penalty] using ((((hasDerivAt_id' z.1).const_mul (K+11*ε)).add_const
          (ε*‖z.2‖^2)).hasDerivWithinAt (s:=Icc 0 T)))
  have e : ∑ i, V (second i) z ≤ ∑ _i : Ix, 2*ε :=
    Finset.sum_le_sum fun i _ => maximum_spatial d x m i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Ix] at e
  unfold P
  push_cast at e
  linarith

end Ricci5.Parametrix
