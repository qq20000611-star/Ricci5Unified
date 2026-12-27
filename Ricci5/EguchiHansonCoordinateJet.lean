import Ricci5.EguchiHansonFrameLaplacian

/-! Commutator of covariant coordinate derivatives on endomorphisms.
Products and differentials are entrywise in the same coordinate
convention as CoframeCurvature. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric

abbrev Field := Space4 → Mat4
abbrev FD (H : Field) (x : Space4) := ∀ k l, DifferentiableAt ℝ (fun y => H y k l) x
abbrev C2 (H : Field) (x : Space4) := ∀ k l, ContDiffAt ℝ 2 (fun y => H y k l) x

theorem matPartial_germ {A B : Space4 → Mat4} {x : Space4} (h : A=ᶠ[𝓝 x] B) (i : Fin 4) :
    matPartial A i x=matPartial B i x := by
  funext b k
  exact partial_germ_eq (h.mono fun y hy => congrArg (fun M : Mat4 => M b k) hy) i

theorem matPartial_add {A B : Space4 → Mat4} {x : Space4}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (i : Fin 4) :
    matPartial (fun y => A y+B y) i x=matPartial A i x+matPartial B i x := by
  funext b k
  simp only [matPartial,Matrix.of_apply,Matrix.add_apply,partialDeriv,
    fderiv_fun_add (hA b k) (hB b k),ContinuousLinearMap.add_apply]

theorem matProd_diff {A B : Space4 → Mat4} {x : Space4}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (b k : Fin 4) :
    DifferentiableAt ℝ (fun y => (A y*B y) b k) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun m _ => (hA b m).mul (hB m k))

theorem matPartial_mul {A B : Space4 → Mat4} {x : Space4}
    (hA : ∀ b k,DifferentiableAt ℝ (fun y => A y b k) x)
    (hB : ∀ b k,DifferentiableAt ℝ (fun y => B y b k) x) (i : Fin 4) :
    matPartial (fun y => A y*B y) i x=matPartial A i x*B x+A x*matPartial B i x := by
  funext b k
  simp only [matPartial,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [partial_sum_at (f:=fun m y => A y b m*B y m k) (fun m => (hA b m).mul (hB m k))]
  simp_rw [partial_mul_at (hA b _) (hB _ k)]
  rw [Finset.sum_add_distrib]


theorem matPartial_sub {A B : Field} {x : Space4} (hA : FD A x) (hB : FD B x) (i : Fin 4) :
    matPartial (fun y => A y-B y) i x=matPartial A i x-matPartial B i x := by
  funext b k
  simp only [matPartial,Matrix.of_apply,Matrix.sub_apply,partialDeriv,
    fderiv_fun_sub (hA b k) (hB b k),ContinuousLinearMap.sub_apply]

def cov (W : Fin 4 → Field) (H : Field) (i : Fin 4) (x : Space4) :=
  matPartial H i x+W i x*H x-H x*W i x

theorem expand {W : Fin 4 → Field} {H : Field} {x : Space4} (h : C2 H x)
    (w : ∀ i, FD (W i) x) (p q : Fin 4) :
    cov W (cov W H q) p x=
      matPartial (matPartial H q) p x+
      (matPartial (W q) p x*H x+W q x*matPartial H p x)-
      (matPartial H p x*W q x+H x*matPartial (W q) p x)+
      W p x*cov W H q x-cov W H q x*W p x := by
  have hd : FD H x := fun i j => (h i j).differentiableAt (by norm_num)
  have pd : FD (matPartial H q) x := fun i j => SpatialJet.partial_differentiable (h i j) q
  have prod : FD (fun y => W q y*H y) x := matProd_diff (w q) hd
  have dr : FD (fun y => H y*W q y) x := matProd_diff hd (w q)
  have dl : FD (fun y => matPartial H q y+W q y*H y) x := fun i j => (pd i j).add (prod i j)
  unfold cov
  rw [matPartial_sub dl dr,matPartial_add pd prod,matPartial_mul (w q) hd,matPartial_mul hd (w q)]

theorem coordinate_ricci {W : Fin 4 → Field} {H : Field} {x : Space4} (h : C2 H x)
    (w : ∀ i, FD (W i) x) (p q : Fin 4) :
    cov W (cov W H q) p x-cov W (cov W H p) q x=
      connectionCurvatureMatrix W x p q*H x-H x*connectionCurvatureMatrix W x p q := by
  have pair : matPartial (matPartial H q) p x=matPartial (matPartial H p) q x :=
    funext fun i => funext fun j => partials_commute (h i j) p q
  rw [expand h w,expand h w,pair]
  unfold cov connectionCurvatureMatrix
  noncomm_ring

end Ricci5.EguchiHanson.AngularForms.FrameJet
