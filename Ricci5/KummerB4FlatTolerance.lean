import Ricci5.KummerB4Tolerance

/-! # Uniform ε₀ from the regular and tail values in their own norms -/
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
variable {g : RegularGrid J V I K} {h v : J → Jet V} {k : J → ℝ} {c A : ℝ}
    {f : Form V} {b : Sharp V}

structure Amplitudes (g : RegularGrid J V I K) (h v : J → Jet V) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  regular : ∀ i, ‖(h (g.shell i)).val‖ ≤ A * g.δ i.1
  tail : ∀ i, ‖(v (g.shell i)).val - (h (g.shell i)).val‖ ≤
    A * (g.ρ i.1^2 * (g.δ i.1 * g.t i.1))

theorem Inputs.amplitudes (e : g.Inputs h v k) : ∃ A, g.Amplitudes h v A := by
  let x := e.scaled.fst
  let y := e.tail.fst
  refine ⟨max x.cost y.cost,x.pos.le.trans (le_max_left _ _),fun i => ?_,fun i => ?_⟩
  · exact (x.val i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (g.smallShell.nonneg _))
  · exact (y.val i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (g.smallShell.nonneg _) (g.weight.nonneg _))))

omit [FiniteDimensional ℝ V] in
theorem Amplitudes.size (r : g.Amplitudes h v A) (cover : Function.Surjective g.shell)
    (q : ∀ i, g.δ i ≤ tolerance c A) (j : J) :
    ‖(h j).val‖ ≤ c/2 ∧ ‖(v j).val‖ ≤ c/2 := by
  obtain ⟨i,rfl⟩ := cover j
  have b := g.smallShell.nonneg i.1
  have l := g.weight.nonneg i.1
  have t := mul_le_of_le_one_right b (g.weight.le i.1)
  have y := mul_le_of_le_one_left (mul_nonneg b l)
    (pow_le_one₀ (g.narrow.nonneg i.1) (g.narrow.le i.1) (n:=2))
  have w := tolerance_sum b b (q i.1) (q i.1) (r.regular i)
    ((r.tail i).trans (mul_le_mul_of_nonneg_left (y.trans t) r.nonneg))
  simpa only [add_sub_cancel] using w

theorem Inputs.uniform (e : g.Inputs h v k) (m : (Jet.const f).Metric b)
    (p : 0 < c) (u : Elliptic c f) (size : g.Amplitudes h v A)
    (t : ∀ i, g.δ i ≤ tolerance c A)
    {S dt : J → Form V} (a : Frame V ι) (r : ∀ j x y, S j x y =
      regularHeat a b (v j) (dt j) x y + regularQ a f b (v j) (k j) (inv f v j) x y) :
    g.TensorSum (S - heatTensor a b v dt) :=
  e.quadratic_of_size m p u (size.size e.cover t) a r
end RegularGrid

end Ricci5.Kummer.Residual
