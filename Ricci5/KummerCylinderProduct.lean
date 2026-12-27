import Ricci5.KummerCylinderAlgebra

/-! # Products in the local Hölder ideal and freezing at a single base point -/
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

theorem sup_mul (m : 0 ≤ M) (a : Bdd D F M) (b : Bdd D G N) : Bdd D (F*G) (M*N) := by
  intro z k
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (a _ k) (b _ k) (abs_nonneg _) m

theorem osc_mul (m : 0 ≤ M) (n : 0 ≤ N) (a : Bdd D F M) (b : Bdd D G N)
    (e : Osc D F α K) (d : Osc D G α C) : Osc D (F*G) α (M*C + K*N) := by
  intro x i y j r t u
  have A := mul_le_mul (a y j) (d i j t u) (abs_nonneg _) m
  have B := mul_le_mul (b x i) (e i j t u) (abs_nonneg _) n
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (F y*G x) _).trans
  simp only [Pi.mul_apply,←mul_sub,←sub_mul]
  rw [mul_comm _ (G x)]
  exact (add_le_add A B).trans_eq (by ring)

theorem margin (m : 0 ≤ M) (e : 0 < ε) : ∃ k : ℝ, 0 < k ∧ M*k+k*M ≤ ε ∧ M*k ≤ ε := by
  let k := ε/(2*M+1)
  have p : 0 < k := by unfold k; positivity
  have u : k * (2*M+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact ⟨k,p,by linarith,by nlinarith⟩

theorem Fades.mul (p : Controlled l T α f z) (q : Fades l T g z) :
    Fades l T (fun n y => f n y * g n y) z := by
  obtain ⟨D,d,M,m,a⟩ := p
  obtain ⟨S,s,b⟩ := q
  refine ⟨_,inter_mem d s,fun ε e => ?_⟩
  obtain ⟨h,t,_,j⟩ := margin m e
  filter_upwards [a,b _ t] with n u v
  exact (sup_mul m (u.1.restrict inter_subset_left) (v.restrict inter_subset_right)).mono j

theorem Decays.mul (q : Decays l T α g z) (p : Controlled l T α f z) :
    Decays l T α (fun n y => f n y * g n y) z := by
  refine ⟨q.fade.mul p,fun ε e => ?_⟩
  obtain ⟨D,d,M,m,a⟩ := p
  obtain ⟨h,t,j,_⟩ := margin m e
  obtain ⟨S,s,b⟩ := q.bound t
  refine ⟨_,inter_mem d s,?_⟩
  filter_upwards [a,b] with n u v
  exact (osc_mul m t.le (u.1.restrict inter_subset_left) (v.1.restrict inter_subset_right)
    (u.2.restrict inter_subset_left) (v.2.restrict inter_subset_right)).mono
      (by linarith only [j,mul_comm h M])

end Ricci5.Cylinder
