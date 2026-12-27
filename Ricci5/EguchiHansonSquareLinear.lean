import Ricci5.EguchiHansonLinearJet

/-! The regular extension at the exceptional sphere and the L²
conditions are preserved by taking linear combinations. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}

variable {P H : Field} {n : ℕ}

def NormalMatrix.nil (a : ℝ) (n : ℕ) : NormalMatrix a (0 : Field) n where
  val := 0
  smooth _ _ := contDiff_const
  agrees _ _ := rfl
  phi _ _ _ _ _ _ := rfl
  psi _ _ _ _ _ _ := rfl

def NormalTensor.nil (a : ℝ) : NormalTensor a (0 : Field) where
  tensor := NormalMatrix.nil a 2
  covariant i := by rw [nabla_nil]; exact NormalMatrix.nil a 1

def NormalMatrix.lin (p : NormalMatrix a P n) (h : NormalMatrix a H n)
    (d e : ℝ) (K : Field)
    (rel : ∀ y∈regularBox a, K (coords y)=d • P (coords y)+e • H (coords y)) :
    NormalMatrix a K n where
  val z := d • p.val z+e • h.val z
  smooth b k := (contDiff_const.mul (p.smooth b k)).add (contDiff_const.mul (h.smooth b k))
  agrees y m := by rw [rel y m,p.agrees y m,h.agrees y m]
  phi s hs t ht q hq := by rw [p.phi s hs t ht q hq,h.phi s hs t ht q hq]
  psi s hs t ht q hq := by rw [p.psi s hs t ht q hq,h.psi s hs t ht q hq]

def NormalTensor.lin (p : NormalTensor a P) (h : NormalTensor a H) (d e : ℝ) :
    NormalTensor a (combine d e P H) where
  tensor := p.tensor.lin h.tensor d e _ (fun _ _ => rfl)
  covariant i := (p.covariant i).lin (h.covariant i) d e _ (fun _ m =>
    nabla_combine a d e (FD_of_C2 (p.tensor.c2 m)) (FD_of_C2 (h.tensor.c2 m)) i)

theorem nil_square (a : ℝ) : SquareField a 0 where
  normal := ⟨NormalTensor.nil a⟩
  left _ _ := Eventually.of_forall (fun _ => LeftForm.zero)
  val _ _ := MemLp.zero
  image _ _ := by simp only [lich_nil]; exact MemLp.zero
  first _ := by simp only [delta,nabla_nil,Pi.zero_apply,Matrix.zero_apply,Finset.sum_const_zero]
                exact MemLp.zero

theorem lin_square (ha : 0<a) (p : SquareField a P) (h : SquareField a H) (d e : ℝ) :
    SquareField a (combine d e P H) where
  normal := ⟨p.normal.some.lin h.normal.some d e⟩
  left y m := by
    filter_upwards [p.left y m,h.left y m] with x u v
    exact (u.scale d).add (v.scale e)
  val i j := ((p.val i j).const_mul d).add ((h.val i j).const_mul e)
  image i j := by
    apply (((p.image i j).const_mul d).add ((h.image i j).const_mul e)).ae_eq
    filter_upwards [ae_box ha] with y m
    rw [lich_combine ha (coords_chart m) d e (p.normal.some.tensor.c2 m) (h.normal.some.tensor.c2 m)]
    rfl
  first k := by
    apply (((p.first k).const_mul d).add ((h.first k).const_mul e)).ae_eq
    filter_upwards [ae_box ha] with y m
    exact (delta_combine a d e (FD_of_C2 (p.normal.some.tensor.c2 m))
      (FD_of_C2 (h.normal.some.tensor.c2 m)) k).symm

end Ricci5.EguchiHanson.Link
