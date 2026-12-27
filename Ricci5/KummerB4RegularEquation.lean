import Ricci5.KummerB4FlatTolerance

/-! # Identify the regular remainder starting from the Ricci–DeTurck operator -/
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

theorem Inputs.metric (e : g.Inputs h v k) (m : (Jet.const f).Metric b)
    (p : 0 < c) (u : Elliptic c f) (size : g.Amplitudes h v A)
    (t : ∀ i, g.δ i ≤ tolerance c A) (s : ∀ j, (v j).Sym) (j : J) :
    (Jet.const f + v j).Metric (inv f v j) := by
  have q (j) := (size.size e.cover t j).2
  have d := real_inverse m p u q j
  refine ⟨m.toSym.add (s j),?_,d.2,d.1⟩
  intro x hx
  exact lt_of_lt_of_le (mul_pos (half_pos p) (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (u.perturb (q j) x)

def Operator (a : Frame V ι) (f : Form V) (b : Sharp V) (v : J → Jet V)
    (dt : J → Form V) (k : J → ℝ) (S : J → Form V) :=
  ∀ j x y, S j x y = dt j x y +
    k j * modified a (Jet.const f) b (Jet.const f + v j) (inv f v j) x y

theorem Operator.split {a : Frame V ι} {S dt : J → Form V} (r : Operator a f b v dt k S)
    (e : g.Inputs h v k) (m : (Jet.const f).Metric b)
    (p : 0 < c) (u : Elliptic c f) (size : g.Amplitudes h v A)
    (t : ∀ i, g.δ i ≤ tolerance c A) (s : ∀ j, (v j).Sym) :
    ∀ j x y, S j x y = regularHeat a b (v j) (dt j) x y +
      regularQ a f b (v j) (k j) (inv f v j) x y :=
  fun j x y => (r j x y).trans
    (regular_split a m (s j) (e.metric m p u size t s j) _ _ _ _)
end RegularGrid

end Ricci5.Kummer.Residual
