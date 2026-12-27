import Ricci5.CoframeConnection

/-! Curvature of a coordinate connection after changing to a differentiable
coframe. All derivatives are the actual coordinate Fréchet derivatives. -/
noncomputable section
open Filter Matrix Topology
namespace Ricci5.LocalMetric
variable {d : ℕ}
local notation "S" => CoordinateSpace d
local notation "Mat" => CoordinateMatrix d

def matPartial (A : S → Mat) (i : Fin d) (x : S) : Mat :=
  Matrix.of fun b k => partialDeriv (fun y => A y b k) i x

def gammaMatrix (g : S → Mat) (i : Fin d) (x : S) : Mat :=
  Matrix.of fun l k => christoffel g x l i k

def connectionCurvatureMatrix (W : Fin d → S → Mat) (x : S) (i j : Fin d) : Mat :=
  matPartial (W j) i x-matPartial (W i) j x+W i x*W j x-W j x*W i x

theorem connectionCurvatureMatrix_gamma (g : S → Mat) (x : S) (i j l k : Fin d) :
    connectionCurvatureMatrix (gammaMatrix g) x i j l k=riemann g x l k i j := by
  simp only [connectionCurvatureMatrix,gammaMatrix,matPartial,riemann,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.of_apply,Finset.sum_sub_distrib]
  simp_rw [mul_comm (christoffel g x l i _),mul_comm (christoffel g x l j _)]
  ring

private theorem matPartial_germ {A B : S → Mat} {x : S} (h : A=ᶠ[𝓝 x] B) (i : Fin d) :
    matPartial A i x=matPartial B i x := by
  funext b k
  exact partial_germ_eq (h.mono fun y hy => congrArg (fun M : Mat => M b k) hy) i

private theorem matPartial_add {A B : S → Mat} {x : S}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (i : Fin d) :
    matPartial (fun y => A y+B y) i x=matPartial A i x+matPartial B i x := by
  funext b k
  simp only [matPartial,Matrix.of_apply,Matrix.add_apply,partialDeriv,
    fderiv_fun_add (hA b k) (hB b k),ContinuousLinearMap.add_apply]

private theorem matProd_diff {A B : S → Mat} {x : S}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (b k : Fin d) :
    DifferentiableAt ℝ (fun y => (A y*B y) b k) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun m _ => (hA b m).mul (hB m k))

private theorem matPartial_mul {A B : S → Mat} {x : S}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (i : Fin d) :
    matPartial (fun y => A y*B y) i x=matPartial A i x*B x+A x*matPartial B i x := by
  funext b k
  simp only [matPartial,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [partial_sum_at (f:=fun m y => A y b m*B y m k) (fun m => (hA b m).mul (hB m k))]
  simp_rw [partial_mul_at (hA b _) (hB _ k)]
  rw [Finset.sum_add_distrib]

theorem curvature_of_coframe {E : S → Mat} {G W : Fin d → S → Mat} {x : S}
    (hE : ∀ b k,ContDiffAt ℝ 2 (fun y => E y b k) x)
    (hG : ∀ i b k,DifferentiableAt ℝ (fun y => G i y b k) x)
    (hW : ∀ i b k,DifferentiableAt ℝ (fun y => W i y b k) x)
    (connection : ∀ i, ∀ᶠ y in 𝓝 x,E y*G i y=matPartial E i y+W i y*E y)
    (i j : Fin d) :
    E x*connectionCurvatureMatrix G x i j=connectionCurvatureMatrix W x i j*E x := by
  have dE (b k) := (hE b k).differentiableAt (by norm_num)
  have dP (b k l) : DifferentiableAt ℝ (fun y => matPartial E l y b k) x :=
    SpatialJet.partial_differentiable (hE b k) l
  have order : matPartial (matPartial E j) i x=matPartial (matPartial E i) j x :=
    funext fun b => funext fun k => partials_commute (hE b k) i j
  have v (l) : matPartial E l x=E x*G l x-W l x*E x := by
    rw [(connection l).self_of_nhds,add_sub_cancel_right]
  have jet (l m : Fin d) :
      matPartial E l x*G m x+E x*matPartial (G m) l x=
        matPartial (matPartial E m) l x+(matPartial (W m) l x*E x+W m x*matPartial E l x) := by
    have H := matPartial_germ (connection m) l
    rwa [matPartial_mul dE (hG m),matPartial_add (fun b k => dP b k m) (matProd_diff (hW m) dE),
      matPartial_mul (hW m) dE] at H
  have I := jet i j
  have J := jet j i
  rw [v i,order] at I
  rw [v j] at J
  unfold connectionCurvatureMatrix
  linear_combination (norm := noncomm_ring) I-J

end Ricci5.LocalMetric
