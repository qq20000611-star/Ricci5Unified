import Ricci5.KummerPatchConnection
import Ricci5.FibreGaugedFamily

/-! # Tensoriality of four-dimensional Ricci curvature under local coordinates

Specialization of the matrix argument of CurvatureChange and RicciChange
to the four-dimensional metric changes of the Kummer atlas. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open Ricci5.LocalMetric (partialDeriv riemann christoffel partial_sum_at partial_mul_at
  partials_commute gamma_diff)
open Ricci5.LocalMetric.OrthogonalSlice (fibreRicci)

def curvatureMatrix (g : MetricField) (i j : I) (x : E) : Square :=
  fun l k => riemann g x l k i j

theorem curvatureMatrix_formula (g : MetricField) (i j : I) (x : E) :
    curvatureMatrix g i j x = matD (connectionMatrix g j) i x - matD (connectionMatrix g i) j x +
      connectionMatrix g i x * connectionMatrix g j x - connectionMatrix g j x * connectionMatrix g i x := by
  ext k l
  simp only [curvatureMatrix, riemann, matD, connectionMatrix, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_sub_distrib]
  simp only [mul_comm (christoffel g x _ j l), mul_comm (christoffel g x _ i l)]
  ring

variable {g h : MetricField} {F : E → E} {x : E}

variable [flatShapeData : Ricci5.Kummer.FlatShape]

def twoAlong (F : E → E) (B : I → I → MetricField)
    (i j : I) (x : E) : Square :=
  ∑ a, ∑ b, (jac F x a i * jac F x b j) • B a b (F x)

private theorem along_diff (c : MetricChangeAt g h F x) (B : I → MetricField)
    (hd : ∀ a, EntryDiff (B a) (F x)) (j : I) : EntryDiff (along F B j) x := by
  intro k l
  simp only [along_apply]
  apply DifferentiableAt.fun_sum
  intro a _
  exact ((jac_smooth c.smooth a j).differentiableAt (by norm_num)).mul
    ((hd a k l).comp x (c.smooth.differentiableAt (by norm_num)))

private theorem along_deriv (c : MetricChangeAt g h F x) (B : I → MetricField)
    (hd : ∀ a, EntryDiff (B a) (F x)) (i j : I) :
    matD (along F B j) i x = (∑ a, (matD (jac F) i x a j) • B a (F x)) +
      twoAlong F (fun a b => matD (B b) a) i j x := by
  have hJ (a : I) := (jac_smooth c.smooth a j).differentiableAt (by norm_num)
  have hF := c.smooth.differentiableAt (by norm_num)
  ext k l
  simp only [matD, along_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, twoAlong]
  rw [partial_sum_at (f := fun a y => jac F y a j * B a (F y) k l)
    (fun a => (hJ a).mul ((hd a k l).comp x hF))]
  have ht (a : I) :
      partialDeriv (fun y => jac F y a j * B a (F y) k l) i x =
        partialDeriv (fun y => jac F y a j) i x * B a (F x) k l +
        jac F x a j * partialDeriv (fun y => B a (F y) k l) i x :=
    partial_mul_at (hJ a) ((hd a k l).comp x hF) i
  simp_rw [ht, Finset.sum_add_distrib]
  congr 1
  have hc (a : I) := partial_comp (f := fun y => B a y k l) (hd a k l) hF i
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl fun b _ => by ring

omit flatShapeData in
private theorem along_product (F : E → E) (B : I → MetricField) (x : E) (i j : I) :
    along F B i x * along F B j x = twoAlong F (fun a b y => B a y * B b y) i j x := by
  simp only [along, twoAlong, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

omit flatShapeData in
private theorem twoAlong_swap (F : E → E) (B : I → I → MetricField)
    (i j : I) (x : E) :
    twoAlong F B j i x = twoAlong F (fun a b => B b a) i j x := by
  unfold twoAlong
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

private theorem pulled_curvature (c : MetricChangeAt g h F x) (i j : I) :
    matD (pulledConnection F h j) i x - matD (pulledConnection F h i) j x +
      pulledConnection F h i x * pulledConnection F h j x -
      pulledConnection F h j x * pulledConnection F h i x = twoAlong F (curvatureMatrix h) i j x := by
  have hd (a : I) : EntryDiff (connectionMatrix h a) (F x) := fun k l => gamma_diff c.target k a l
  have hh (a : I) : matD (jac F) i x a j = matD (jac F) j x a i :=
    partials_commute ((contDiffAt_pi.mp c.smooth a).of_le (by norm_num)) i j
  simp only [pulledConnection, along_deriv c _ hd, along_product, hh]
  rw [twoAlong_swap F (fun a b => matD (connectionMatrix h b) a) i j,
    twoAlong_swap F (fun a b y => connectionMatrix h a y * connectionMatrix h b y) i j]
  simp only [twoAlong, curvatureMatrix_formula, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

private theorem differentiate_connection (c : MetricChangeAt g h F x) (i j : I) :
    matD (jac F) i x * connectionMatrix g j x + jac F x * matD (connectionMatrix g j) i x =
      matD (matD (jac F) j) i x + (matD (pulledConnection F h j) i x * jac F x +
        pulledConnection F h j x * matD (jac F) i x) := by
  have hJ : EntryDiff (jac F) x := fun k l => (jac_smooth c.smooth k l).differentiableAt (by norm_num)
  have hJ' : EntryDiff (matD (jac F) j) x := fun k l => (partial_contDiff (m:=1) (n:=2) (jac_smooth c.smooth k l) le_rfl j).differentiableAt (by norm_num)
  have hg : EntryDiff (connectionMatrix g j) x := fun k l => gamma_diff c.source k j l
  have ha : EntryDiff (pulledConnection F h j) x :=
    along_diff c _ (fun a k l => gamma_diff c.target k a l) j
  have he := matD_congr (c.near.mono fun _ cy => cy.connection j) i
  change matD (fun y => jac F y * connectionMatrix g j y) i x =
    matD (fun y => matD (jac F) j y + pulledConnection F h j y * jac F y) i x at he
  rwa [matD_mul hJ hg, matD_add hJ' (ha.mul hJ), matD_mul ha hJ] at he

/-- The matrix acting on the curvature vector changes by the Jacobian, and
the two differentiating indices each acquire one Jacobian factor. -/
theorem MetricChangeAt.curvature (c : MetricChangeAt g h F x) (i j : I) :
    jac F x * curvatureMatrix g i j x = twoAlong F (curvatureMatrix h) i j x * jac F x := by
  have he : matD (matD (jac F) j) i x = matD (matD (jac F) i) j x := by
    ext k l
    exact partials_commute (jac_smooth c.smooth k l) i j
  have hij := differentiate_connection c i j
  rw [he] at hij
  have hi := c.connection i
  have hj := c.connection j
  unfold frameDerivative at hi hj
  rw [curvatureMatrix_formula, ← pulled_curvature c]
  linear_combination (norm := noncomm_ring) hij - differentiate_connection c j i +
    hi * connectionMatrix g j x - hj * connectionMatrix g i x +
    pulledConnection F h i x * hj - pulledConnection F h j x * hi

def ricciMatrix (g : MetricField) (x : E) : Square := fibreRicci g x

/-- As an endomorphism of its first differentiating vector, the curvature
has trace Ricci. -/
private def curvatureEnd (g : MetricField) (x : E) (k j : I) : Square :=
  fun p i => riemann g x p k i j

omit flatShapeData in
private theorem trace_of_intertwining {A B J : Square} (hu : IsUnit J.det)
    (he : J*A=B*J) : A.trace = B.trace := by
  calc
    _ = (J⁻¹*(J*A)).trace := by rw [← Matrix.mul_assoc, J.nonsing_inv_mul hu, Matrix.one_mul]
    _ = (J⁻¹*(B*J)).trace := by rw [he]
    _ = B.trace := by rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, J.mul_nonsing_inv hu, Matrix.one_mul]

set_option maxRecDepth 4096 in
theorem MetricChangeAt.ricci (c : MetricChangeAt g h F x) :
    ricciMatrix g x = (jac F x)ᵀ * ricciMatrix h (F x) * jac F x := by
  let J := jac F x
  ext k j
  let B := ∑ b, ∑ d, (J b k*J d j) • curvatureEnd h (F x) b d
  have he : J*curvatureEnd g x k j = B*J := by
    ext p i
    change (J * curvatureMatrix g i j x) p k = _
    rw [show J*curvatureMatrix g i j x = _ from c.curvature i j]
    simp only [twoAlong, B, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, curvatureEnd, curvatureMatrix, J]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl fun d _ => by ring
  calc
    fibreRicci g x k j = B.trace := trace_of_intertwining c.jac_unit he
    _ = ∑ b, ∑ d, (J b k*J d j) * fibreRicci h (F x) b d := by
      simp only [B, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rfl
    _ = _ := by
      simp only [Matrix.mul_apply, J, ricciMatrix]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      change _=(∑ b, jac F x b k * fibreRicci h (F x) b d) * jac F x d j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Change
