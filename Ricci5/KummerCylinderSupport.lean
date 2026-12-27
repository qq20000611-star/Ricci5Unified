import Ricci5.KummerCylinderNorm

/-! # Extension by a smooth cutoff with control of the principal coefficient -/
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

theorem supported_mul (b : Active T F D) (m : 0 ≤ M) (v : 0 ≤ N) (u : 0 ≤ K)
    (k : 0 ≤ C) (s : Bdd (slab T) F M) (d : Osc (slab T) F α K)
    (q : Bdd D G N) (g : Osc D G α C) :
    Bdd (slab T) (F*G) (M*N) ∧ Osc (slab T) (F*G) α (M*C+K*N) := by
  have out (x) (t : x ∈ slab T) (w : x ∉ D) : F x = 0 := by
    by_contra r
    exact w (b.2 x t r)
  have one (x) (a : x ∈ slab T) (w : x ∉ D) (y) (l : y ∈ slab T) (h : y ∈ D)
      (r : ℝ) (j : 0 < r) (e : Near x y r) :
      |(F*G) y - (F*G) x| ≤ (M*C+K*N)*r^α := by
    have z := d a l j e
    rw [out x a w,sub_zero] at z
    rw [Pi.mul_apply,Pi.mul_apply,out x a w,zero_mul,sub_zero,abs_mul]
    exact (mul_le_mul z (q _ h) (abs_nonneg _) (by positivity)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  constructor
  · intro x l
    by_cases p : x ∈ D
    · exact sup_mul m (s.restrict b.1) q x p
    rw [Pi.mul_apply,out x l p,zero_mul,abs_zero]
    positivity
  intro x a y l r j e
  by_cases w : x ∈ D
  · by_cases h : y ∈ D
    · exact osc_mul m v (s.restrict b.1) q (d.restrict b.1) g w h j e
    rw [abs_sub_comm]
    exact one y l h x a w r j e.symm
  by_cases h : y ∈ D
  · exact one x a w y l h r j e
  simp only [Pi.mul_apply,out x a w,out y l h,zero_mul,sub_zero,abs_zero]
  positivity

theorem Shrinks.cut (h : Shrinks l α f D) (a : Active T F D) (c : IsCompact D)
    (k : Fraction α) (u : ∀ y ∈ D, Local T α F y) : Shrinks l α (fun n => F*f n) (slab T) := by
  have b : Good T α F := ⟨_,a,c,fun y m => ⟨u y m,contDiffAt_id⟩⟩
  obtain ⟨M,p,d,e⟩ := Ready.bounded b k
  intro ε q
  obtain ⟨r,w,j,i⟩ := margin p q
  filter_upwards [h _ w] with n v
  have z := supported_mul a p w.le p w.le d e v.sup v.osc
  exact ⟨z.1.mono i,z.2.mono (by linarith only [j,mul_comm M r])⟩

end Ricci5.Cylinder
