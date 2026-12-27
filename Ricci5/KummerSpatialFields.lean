import Ricci5.KummerSpatialInverse

/-! # Genuine C² fields and identification of their first spatial derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : X → Mat n}
  {m : WithTop ℕ∞} {x₀ : X}

theorem smooth (h : ∀ i j, ContDiffAt ℝ m (fun z => G z i j) x₀) :
    ContDiffAt ℝ m (form ∘ G) x₀ := by
  apply Mark.linear_smooth
  intro x
  apply Mark.linear_smooth
  intro y
  simp only [Function.comp_apply,apply,mulVec,dotProduct]
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (h i j).mul contDiffAt_const)

theorem regular (d : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) p)
    (m : ∀ᶠ z in 𝓝 p, (g z).PosDef) : Regular (form ∘ g) (sharp ∘ g) p :=
  ⟨smooth d,m.mono fun _ h => dual h,m.mono fun _ h => symm h,positive m.self_of_nhds⟩

theorem derivative (h : DifferentiableAt ℝ (form ∘ g) p) (x : R n) (i j : Fin n) :
    fderiv ℝ (form ∘ g) p x (unit i) (unit j) = fderiv ℝ (fun z => g z i j) p x := by
  have d : DifferentiableAt ℝ (fun z => g z i j) p := by
    simp_rw [←entry (g _) i j]
    exact (h.clm_apply (differentiableAt_const (unit i))).clm_apply (differentiableAt_const (unit j))
  have e := evald (evald (line h x) (unit i)) (unit j)
  simp only [Function.comp_apply,entry] at e
  exact e.unique (line d x)

theorem gamma (m : Regular (form ∘ g) (sharp ∘ g) p) (k i j : Fin n) :
    lc (form ∘ g) (sharp ∘ g) p (unit i) (unit j) k = LocalMetric.christoffel g p k i j := by
  have d := m.smooth.differentiableAt (by norm_num)
  rw [lc,christ_apply,LocalMetric.christoffel,Finset.mul_sum]
  change sharp (g p) _ k = _
  rw [sharp_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp only [koszul_apply,derivative d]
  unfold LocalMetric.partialDeriv unit
  ring

end Ricci5.Spatial
