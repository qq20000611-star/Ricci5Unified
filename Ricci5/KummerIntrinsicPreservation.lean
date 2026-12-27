import Ricci5.KummerIntrinsicExtension
import Ricci5.KummerIntrinsicPull

/-! # Changes along the normal preserve both fundamental forms of the central fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

variable {G : MetricField}

theorem Low.same_first (c : Low g h F (insertSlice z u)) (d : Low G h P (insertSlice z u))
    (a : ∀ v, F (insertSlice z v) = P (insertSlice z v))
    (e : jac F (insertSlice z u) = jac P (insertSlice z u))
    (p : Index5) (i j : Fin 4) :
    firstKind g (insertSlice z u) p i.succ j.succ = firstKind G (insertSlice z u) p i.succ j.succ := by
  let q := insertSlice z u
  have r (l : Index5) : matD (jac F) i.succ q l j.succ = matD (jac P) i.succ q l j.succ := by
    unfold matD q
    rw [← partial_slice ((jac_one c.smooth l j.succ).differentiableAt (by norm_num)),
      ← partial_slice ((jac_one d.smooth l j.succ).differentiableAt (by norm_num))]
    apply partial_germ_eq
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually (c.near.and d.near)]
      with v s
    exact jac_slice l j (s.1.smooth.differentiableAt (by norm_num))
      (s.2.smooth.differentiableAt (by norm_num)) a
  have s : pulledConnection F h i.succ q = pulledConnection P h i.succ q := by
    simp only [pulledConnection,LocalMetric.along,q,e,a]
  rw [c.first,d.first,a,e]
  simp only [Matrix.mul_apply, frameDerivative, Matrix.add_apply,
    show pulledConnection F h i.succ (insertSlice z u) = _ from s,
    show ∀ l, matD (jac F) i.succ (insertSlice z u) l j.succ = _ from r, e]
  rfl

theorem Low.same_induced (c : Low g h F (insertSlice z u)) (d : Low G h P (insertSlice z u))
    (a : ∀ v, F (insertSlice z v) = P (insertSlice z v)) :
    induced g z =ᶠ[𝓝 u] induced G z := by
  filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually (c.near.and d.near)]
    with v s
  have E := jac_slice (z:=z) (u:=v) (d:=s.1.smooth.differentiableAt (by norm_num))
    (e:=s.2.smooth.differentiableAt (by norm_num)) (a:=a)
  ext i j
  simp only [induced,tangents,Matrix.submatrix_apply,s.1.metric.eq_of_nhds,s.2.metric.eq_of_nhds,
    Matrix.mul_apply,Matrix.transpose_apply,E,a]

theorem Low.matches (c : Low g h F (insertSlice z u)) (d : MetricChangeAt G h P (insertSlice z u))
    (a : ∀ v, F (insertSlice z v) = P (insertSlice z v))
    (e : jac F (insertSlice z u) = jac P (insertSlice z u)) : Matches g G (insertSlice z u) := by
  refine ⟨d.source,c.same_induced (low_of_change d) a,?_⟩
  have v : g (insertSlice z u) = G (insertSlice z u) := by
    rw [c.metric.eq_of_nhds,d.metric.eq_of_nhds,a,e]
  have m : secondForm g (insertSlice z u) = secondForm G (insertSlice z u) := by
    ext i j
    simp only [secondForm,v,c.same_first (low_of_change d) a e]
  rw [second,second,v,m]

end Ricci5.Intrinsic
