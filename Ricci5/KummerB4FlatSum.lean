import Ricci5.KummerB4FlatInputs

/-! # Quadratic forcing bound with the actual inverse of the perturbed metric -/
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

omit [FiniteDimensional ℝ V] in
theorem lift_lapse {ε : I → ℝ} {d : Grid I} {k : Points I → ℝ} (s : Small ε)
    (e : H d ε (fun i => k i-1)) : H d 1 k :=
  ((e.bounded s.le).add (H.const d 1)).congr fun _ => sub_add_cancel _ _

variable (m : (Jet.const f).Metric b) (p : 0 < c) (u : Elliptic c f)
include m p u

theorem real_inverse (z : ∀ j, ‖(h j).val‖ ≤ c/2) :
    ∀ j, DualAt (f+(h j).val) (inv f h j) :=
  fun j => (u.perturb (z j)).dual (half_pos p) m.dualAt

theorem inverse_bound {d : Grid I} {w : I → ℝ} {e : Points I → J}
    (s : Small w) (r : H d w (h ∘ e)) (z : ∀ j, ‖(h j).val‖ ≤ c/2) :
    H d 1 ((inv f h) ∘ e) :=
  ((H.const d f).add (r.bounded s.le).fst).elliptic
    (fun i => real_inverse m p u z (e i)) (half_pos p) (fun i => u.perturb (z (e i)))

theorem Inputs.sum_of_size (e : g.Inputs h v k)
    (t : ∀ j, ‖(h j).val‖ ≤ c/2 ∧ ‖(v j).val‖ ≤ c/2)
    (a : Frame V ι) (x y : V) :
    g.SumBound (source a x y b f v k (inv f v)) := by
  have z (j) := (t j).1
  have l (j) := (t j).2
  refine sum_bound (r:=inv f h) (h:=h) a x y b
    ⟨e.ray0,e.spatial,real_inverse m p u z,e.derivative⟩
    ⟨lift_lapse g.small e.lapse,e.lapse,e.higher,inverse_bound m p u g.small e.higher z⟩
    ⟨lift_lapse g.small e.low,e.low,e.field,inverse_bound m p u g.small e.field z⟩
    ⟨real_inverse m p u l,lift_lapse g.smallShell e.shellLapse,e.shellLapse,e.scaled,
      inverse_bound m p u g.smallShell e.scaled z,inverse_bound m p u g.smallShell e.full l,e.tail⟩

theorem Inputs.sum (e : g.Inputs h v k) (t : ∀ i, g.δ i ≤ e.threshold c)
    (a : Frame V ι) (x y : V) :
    g.SumBound (source a x y b f v k (inv f v)) :=
  e.sum_of_size m p u (e.size t) a x y
end RegularGrid

end Ricci5.Kummer.Residual
