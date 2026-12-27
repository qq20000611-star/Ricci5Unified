import Ricci5.KummerB4Reconstruct

/-! # The full regular tensor in the parabolic sum space -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {J I K : Type*}


namespace RegularGrid
variable {g : RegularGrid J V I K} {h v : J → Jet V} {k : J → ℝ} {c : ℝ}
    {f : Form V} {b : Sharp V}

def TensorSum (g : RegularGrid J V I K) (F : J → Form V) :=
  ∃ A : J → Form V, H g.first (g.ε^2) (A ∘ g.point) ∧
    (∀ x : V, ∃ D : J → Form V, (∀ j, HasDerivAt (A ∘ g.ray j x) (D j) 0) ∧
      H g.zero (g.ε^2) (D ∘ g.point)) ∧
    H g.scaled (g.δ^2 * g.t) ((F-A) ∘ g.shell)

theorem tensor_sum (a : Frame V ι) {F : J → Form V}
    (e : ∀ x y, g.SumBound (fun j => F j x y)) : g.TensorSum F := by
  choose A h k using fun i j => e (a.e i) (a.e j)
  have p (i : I) : 0 ≤ (g.ε^2) i := sq_nonneg _
  refine ⟨fun x => a.assemble (fun i j => A i j x),
    a.assemble_bound (p:=fun i j => A i j ∘ g.point) p (fun i j => (h i j).1),?_,?_⟩
  · intro x
    choose D y z using fun i j => (h i j).2 x
    refine ⟨fun t => a.assemble (fun i j => D i j t),fun t => ?_,
      a.assemble_bound (p:=fun i j => D i j ∘ g.point) p z⟩
    exact a.assemble_deriv (p:=fun i j => A i j ∘ g.ray t x) fun i j => y i j t
  · have w (i : K) : 0 ≤ (g.δ^2*g.t) i := mul_nonneg (sq_nonneg _) (g.weight.nonneg _)
    refine (a.assemble_bound (p:=fun i j x => F (g.shell x) (a.e i) (a.e j)-A i j (g.shell x))
      w k).congr fun i => ?_
    rw [a.assemble_sub,a.assemble_eval]
    rfl

def heatTensor (a : Frame V ι) (b : Sharp V) (v : J → Jet V)
    (dt : J → Form V) (j : J) := dt j - ∑ i, (v j).dd (a.e i) (b (a.l i))

theorem Inputs.quadratic_of_size (e : g.Inputs h v k) (m : (Jet.const f).Metric b)
    (p : 0 < c) (u : Elliptic c f) (t : ∀ j, ‖(h j).val‖ ≤ c/2 ∧ ‖(v j).val‖ ≤ c/2)
    {S dt : J → Form V} (a : Frame V ι) (r : ∀ j x y, S j x y =
      regularHeat a b (v j) (dt j) x y + regularQ a f b (v j) (k j) (inv f v j) x y) :
    g.TensorSum (S - heatTensor a b v dt) := by
  apply tensor_sum a
  intro x y
  have z : (fun j => (S - heatTensor a b v dt) j x y) = source a x y b f v k (inv f v) := by
    funext j
    simp only [Pi.sub_apply,sub_apply,heatTensor,sum_apply,r,regularHeat,flatLap,source]
    ring
  rw [z]
  exact e.sum_of_size m p u t a x y

theorem Inputs.quadratic (e : g.Inputs h v k) (m : (Jet.const f).Metric b)
    (p : 0 < c) (u : Elliptic c f) (t : ∀ i, g.δ i ≤ e.threshold c)
    {S dt : J → Form V} (a : Frame V ι) (r : ∀ j x y, S j x y =
      regularHeat a b (v j) (dt j) x y + regularQ a f b (v j) (k j) (inv f v j) x y) :
    g.TensorSum (S - heatTensor a b v dt) :=
  e.quadratic_of_size m p u (e.size t) a r
end RegularGrid

end Ricci5.Kummer.Residual
