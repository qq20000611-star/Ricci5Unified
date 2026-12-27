import Ricci5.KummerB4OuterCharts

/-! # Uniform control after inverse transfer in regular chart coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {J K : Type*} {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : J → Zone}


namespace Transfer
variable (T : Transfer z K E F)

theorem push_at {f : J → F} (b : Supported (fun i => (z i).Shell) f)
    (i : J) (y : K) (h : T.Φ i = y)
    (q : ∀ j, (z j).Shell → T.Φ j = y → j = i) :
    T.push f y = T.back i (f i) := by
  classical
  by_cases t : T.image y
  · rw [push,dite_eq_left t,q _ t.choose_spec.1 t.choose_spec.2]
  have p : ¬(z i).Shell := fun l => t ⟨i,l,h⟩
  rw [T.support _ _ t,b _ p,map_zero]

variable {I : Type*}
def InverseOn (g : Mesh I K) (q : Mesh I J) :=
  q.d = g.d ∧ q.p = g.p ∧
    (∀ i, T.Φ (q.point i) = g.point i) ∧
    (∀ i j, (z j).Shell → T.Φ j = g.point i → j = q.point i) ∧
    H g.d 1 (T.back ∘ q.point)

variable {T} {g : Mesh I K} {q : Mesh I J} {W : Scale → ℝ}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem InverseOn.bound {f : J → F} (e : T.InverseOn g q)
    (b : Supported (fun i => (z i).Shell) f) (h : q.Bound W f) :
    g.Bound W (T.push f) := by
  obtain ⟨c,r,m,k,u⟩ := e
  unfold Mesh.Bound at h
  rw [c,r] at h
  exact (u.apply_left h).congr fun i => (T.push_at b _ _ (m i) (k i)).symm

end Transfer

end Ricci5.Kummer.Residual
