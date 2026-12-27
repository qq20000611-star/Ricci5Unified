import Ricci5.KummerCylinderJet

/-! # Local mean value estimates in a product of a time interval and a ball -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

def segment (T : ℝ) (z : Y) (R : ℝ) := closedBall z.1 R ∩ Icc 0 T

theorem disk_iff : y ∈ disk T z R ↔ y.1 ∈ segment T z R ∧ y.2 ∈ closedBall z.2 R := by
  simp only [disk,segment,mem_inter_iff,mem_closedBall,Prod.dist_eq,max_le_iff]
  change ((_ ∧ _) ∧ _ ∈ Icc 0 T) ↔ _
  tauto

theorem op_bound {A : E →L[ℝ] ℝ} (p : 0 ≤ M) (c : ∀ i, |A (e i)| ≤ M) :
    ‖A‖ ≤ 5*M := by
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  rw [Real.norm_eq_abs,vec_expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (abs_mul (A (e i)) (x i)).trans_le
      (mul_le_mul (c i) (coord_le x i) (abs_nonneg _) p))
  simpa [Ix,mul_assoc] using u

theorem space_distance (p : 0 ≤ M) (a : ∀ y ∈ disk T z R, SpatialAt F y)
    (b : ∀ i, Bdd (disk T z R) (ds i F) M)
    (t : s ∈ segment T z R) {u v : E}
    (i : u ∈ closedBall z.2 R) (j : v ∈ closedBall z.2 R) :
    |F (s,v) - F (s,u)| ≤ 5*M*‖v-u‖ := by
  rw [←Real.norm_eq_abs]
  apply (convex_closedBall z.2 R).norm_image_sub_le_of_norm_fderiv_le
    (f:=slice F s) (𝕜:=ℝ) _ _ i j
  · exact fun x h => a (s,x) (disk_iff.mpr ⟨t,h⟩)
  exact fun x h => op_bound p fun k => b k (s,x) (disk_iff.mpr ⟨t,h⟩)

theorem time_distance (p : 0 ≤ M) (a : ∀ y ∈ disk T z R, Smooth T F y)
    (b : Bdd (disk T z R) (rate T F) M) : Tick (disk T z R) F 2 M := by
  intro u i v j r q n w
  obtain ⟨h,x⟩ := disk_iff.mp i
  have k := (disk_iff.mp j).1
  have c : Convex ℝ (segment T z R) := (convex_closedBall _ _).inter (convex_Icc _ _)
  have l := c.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun t => F (t,u.2))
    (f':=fun s => rate T F (s,u.2)) (C:=M)
    (fun s e => (a (s,u.2) (disk_iff.mpr ⟨e,x⟩)).time.hasDerivWithinAt.mono inter_subset_right)
    (fun s e => (Real.norm_eq_abs _).trans_le (b (s,u.2) (disk_iff.mpr ⟨e,x⟩))) h k
  rw [←w,Prod.mk.eta,w,Prod.mk.eta,Real.norm_eq_abs,Real.norm_eq_abs] at l
  rw [Real.rpow_two]
  exact l.trans (mul_le_mul_of_nonneg_left n.time p)

end Ricci5.Cylinder
