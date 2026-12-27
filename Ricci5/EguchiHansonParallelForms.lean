import Ricci5.EguchiHansonFrameConnection

/-! Parallelism of the three actual exterior derivatives of the
Eguchi--Hanson primitives for the Levi-Civita connection on the Euler chart. -/
noncomputable section
open Filter Function Matrix Set Topology
namespace Ricci5.EguchiHanson.AngularForms
open LocalMetric PeriodForm

def covOne (g : Space4 → CoordinateMatrix 4) (u : Space4 → Space4)
    (x : Space4) (i j : Fin 4) :=
  partialDeriv (fun y => u y j) i x-∑ l,u x l*christoffel g x l i j

def covTwo (g : Space4 → CoordinateMatrix 4) (u : Space4 → Fin 4 → Space4)
    (x : Space4) (i j k : Fin 4) :=
  partialDeriv (fun y => u y j k) i x-∑ l,u x l k*christoffel g x l i j
    -∑ l,u x j l*christoffel g x l i k

private theorem dsub {u v : Space4 → ℝ} {x : Space4} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    partialDeriv (fun y => u y-v y) i x=partialDeriv u i x-partialDeriv v i x := by
  simp only [partialDeriv,fderiv_fun_sub hu hv,ContinuousLinearMap.sub_apply]

private theorem dwedge {u v : Space4 → Space4} {x : Space4} (hu : ∀ j,DifferentiableAt ℝ (fun y => u y j) x)
    (hv : ∀ j,DifferentiableAt ℝ (fun y => v y j) x) (j k : Fin 4) :
    DifferentiableAt ℝ (fun y => wedge (u y) (v y) j k) x :=
  ((hu j).mul (hv k)).sub ((hu k).mul (hv j))

theorem cov_wedge (g : Space4 → CoordinateMatrix 4) {u v : Space4 → Space4} {x : Space4}
    (hu : ∀ j,DifferentiableAt ℝ (fun y => u y j) x) (hv : ∀ j,DifferentiableAt ℝ (fun y => v y j) x)
    (i j k : Fin 4) :
    covTwo g (fun y => wedge (u y) (v y)) x i j k=
      wedge (covOne g u x i) (v x) j k+wedge (u x) (covOne g v x i) j k := by
  unfold covTwo covOne wedge
  dsimp only
  rw [dsub (u:=fun y => u y j*v y k) (v:=fun y => u y k*v y j) ((hu j).mul (hv k)) ((hu k).mul (hv j)),partial_mul_at (hu j) (hv k),partial_mul_at (hu k) (hv j)]
  simp only [Fin.sum_univ_four]
  ring

private theorem cov_sub (g : Space4 → CoordinateMatrix 4) {u v : Space4 → Fin 4 → Space4} {x : Space4}
    (i j k : Fin 4) (hu : DifferentiableAt ℝ (fun y => u y j k) x)
    (hv : DifferentiableAt ℝ (fun y => v y j k) x) :
    covTwo g (fun y e f => u y e f-v y e f) x i j k=covTwo g u x i j k-covTwo g v x i j k := by
  unfold covTwo
  rw [dsub hu hv]
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

theorem cov_adapted {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (p i j : Fin 4) :
    covOne (metric a) (fun y => adaptedForm a y p) x i j=
      -∑ l,connectionForms a x p l i*adaptedForm a x l j := by
  unfold covOne
  rw [adapted_christoffel ha hx]
  ring

theorem adaptedTwo_parallel {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (n : Fin 3) (i j k : Fin 4) :
    covTwo (metric a) (fun y => adaptedTwo a y n) x i j k=0 := by
  have d := adapted_differentiable ha hx.1
  unfold adaptedTwo
  rw [cov_sub _ i j k (dwedge (d 0) (d n.succ) j k)
    (dwedge (d (next n).succ) (d (next (next n)).succ) j k),
    cov_wedge _ (d _) (d _),cov_wedge _ (d _) (d _)]
  unfold wedge
  simp only [cov_adapted ha hx]
  fin_cases n <;> simp [Fin.sum_univ_four,connectionForms,next,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

/-- All three exterior derivatives have zero covariant derivative, computed
with the Christoffel symbols of the metric in the original coordinates. -/
theorem primitive_parallel {a : ℝ} {x : Space4} (ha : 0<a) (hx : x∈chart a) (n : Fin 3) (i j k : Fin 4) :
    covTwo (metric a) (exterior (primitive a n)) x i j k=0 := by
  have eqn : (fun y => exterior (primitive a n) y j k)=ᶠ[𝓝 x](fun y => adaptedTwo a y n j k) := by
    filter_upwards [(isOpen_chart a).mem_nhds hx] with y hy
    exact primitive_adapted ha hy.1 n j k
  have h := adaptedTwo_parallel ha hx n i j k
  unfold covTwo at h ⊢
  simp only [partial_germ_eq eqn i,primitive_adapted ha hx.1]
  exact h

end Ricci5.EguchiHanson.AngularForms
