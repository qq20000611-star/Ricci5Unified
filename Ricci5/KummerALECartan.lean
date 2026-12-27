import Ricci5.KummerALEAngular
import Ricci5.SliceHorizontalResidual

/-! # Cartan's identity in coordinates for the moving link -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

def rowLie (V Y : Space4 → Space4) (x : Space4) (i : Fin 4) :=
  ∑ j, (V x j * ∂ (fun y => Y y i) j x + ∂ (fun y => V y j) i x * Y x j)

theorem cartan (l : ∀ j, DifferentiableAt ℝ (fun y => V y j) x)
    (e : ∀ j, DifferentiableAt ℝ (fun y => Y y j) x) (i : Fin 4) :
    rowLie V Y x i =
      ∂ (fun y => ∑ j, V y j * Y y j) i x + ∑ j, V x j * exterior Y x j i := by
  rw [partial_sum_at (f:=fun j y => V y j * Y y j) (fun j => (l j).mul (e j)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_mul_at (l j) (e j),exterior]
  ring

theorem row_product (df : DifferentiableAt ℝ f x)
    (e : ∀ j, DifferentiableAt ℝ (fun y => Y y j) x) (i : Fin 4) :
    rowLie V (fun y => f y • Y y) x i =
      (∑ j, V x j * ∂ f j x) * Y x i + f x * rowLie V Y x i := by
  rw [rowLie,rowLie,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,partial_mul_at df (e i)]
  ring

theorem link_rate (h : 0 < b) (p : x ∈ chart 0) (u : Spin) (n : Fin 3) (i : Fin 4) :
    rowLie (beta b u) (fun y => link y n) x i =
    ∂ (fun y => rates b u y n) i x -
      rates b u x (next n) * link x (next (next n)) i +
      rates b u x (next (next n)) * link x (next n) i := by
  have d := differentiableAt_pi.mp ((beta_smooth h p u).differentiableAt (by simp))
  have e (j) := (link_smooth n j).differentiable (by simp) x
  rw [cartan d e i,partial_germ_eq (((isOpen_chart _).eventually_mem p).mono
    fun _ l => beta_link l b u n) i]
  simp_rw [maurer_cartan]
  rw [←beta_link p b u (next n),←beta_link p b u (next (next n)),
    Finset.sum_mul,Finset.sum_mul,sub_add_eq_add_sub,add_sub_assoc]
  rw [←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold wedge
  ring

end Ricci5.ALE
