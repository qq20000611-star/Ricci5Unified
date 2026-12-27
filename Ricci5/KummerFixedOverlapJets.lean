import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A fixed coordinate transition acts on *all* mixed parameter jets.
Tensor jets are taken entry by entry, matching the spatial estimates.
No invertibility of the matrix or division by scale factors is needed. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {u : X} {n : ℕ} {k : ℕ} {J : Matrix (Fin k) (Fin k) ℝ}

theorem fixed_vector_jets {f g : X → Fin k → ℝ}
    (df : ContDiffAt ℝ n f u) (e : ∀ᶠ v in 𝓝 u, J *ᵥ f v = g v) (d : Fin n → X) :
    J *ᵥ iteratedFDeriv ℝ n f u d = iteratedFDeriv ℝ n g u d := by
  let L := (Matrix.toLin' J).toContinuousLinearMap
  have eq : L ∘ f =ᶠ[𝓝 u] g := e
  rw [← (eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds, L.iteratedFDeriv_comp_left df le_rfl]
  rfl

private abbrev Rows (k : ℕ) := Fin k → Fin k → ℝ

private def congruenceMap (a : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    Rows k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) {
    toFun := fun v => (Aᵀ * (a • Matrix.of v) * A) i j
    map_add' := by
      intro v w
      have h : Matrix.of (v+w) = Matrix.of v + Matrix.of w := rfl
      rw [h, smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    map_smul' := by
      intro r v
      have h : Matrix.of (r • v) = r • Matrix.of v := rfl
      rw [h, smul_comm a r, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
      rfl
  }

private theorem entry_jets {f : X → Matrix (Fin k) (Fin k) ℝ}
    (hf : ∀ i j, ContDiffAt ℝ n (fun v => f v i j) u)
    (L : Rows k →L[ℝ] ℝ) (d : Fin n → X) :
    iteratedFDeriv ℝ n (fun v => L (fun i j => f v i j)) u d =
      L (fun i j => iteratedFDeriv ℝ n (fun v => f v i j) u d) := by
  let F : X → Rows k := fun v i j => f v i j
  have hF : ContDiffAt ℝ n F u := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hf i)
  have eval (T : Rows k →L[ℝ] ℝ) :
      iteratedFDeriv ℝ n (T ∘ F) u d = T (iteratedFDeriv ℝ n F u d) := by
    rw [T.iteratedFDeriv_comp_left hF le_rfl]
    rfl
  refine (eval L).trans (congrArg L ?_)
  funext i j
  exact (eval ((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i))).symm

theorem fixed_congruence_jets {f g : X → Matrix (Fin k) (Fin k) ℝ} {a b : ℝ}
    (df : ∀ i j, ContDiffAt ℝ n (fun v => f v i j) u)
    (dg : ∀ i j, ContDiffAt ℝ n (fun v => g v i j) u)
    (e : ∀ᶠ v in 𝓝 u, a • f v = Jᵀ * (b • g v) * J) (d : Fin n → X) :
    a • (Matrix.of fun i j => iteratedFDeriv ℝ n (fun v => f v i j) u d) =
      Jᵀ * (b • (Matrix.of fun i j => iteratedFDeriv ℝ n (fun v => g v i j) u d)) * J := by
  ext i j
  let L := a • ((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Rows k →L[ℝ] (Fin k → ℝ)))
  let R := congruenceMap b J i j
  have eq : (fun v => L (fun l q => f v l q)) =ᶠ[𝓝 u]
      (fun v => R (fun l q => g v l q)) := by
    filter_upwards [e] with v hv using congrArg (fun A : Matrix (Fin k) (Fin k) ℝ => A i j) hv
  exact (entry_jets df L d).symm.trans
    ((congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ => T d)
      ((eq.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)).trans (entry_jets dg R d))

end Ricci5.Kummer.RealGeometry
