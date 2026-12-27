import Ricci5.KummerB4Coordinate

/-! # First variation of the inverse and the two connection coefficients on a strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


structure Differentiates (g : Chart V → Jet V) (p : Chart V) : Prop where
  first : ∀ x, HasDerivAt (fun l => (g (step p x l)).val) ((g p).d x) 0
  second : ∀ x, HasDerivAt (fun l => (g (step p x l)).d) ((g p).dd x) 0

variable {p : Chart V} {g f : Chart V → Jet V} {b r : Chart V → Sharp V}
structure Realizes (g : Chart V → Jet V) (b : Chart V → Sharp V) (p : Chart V)
    : Prop extends Differentiates g p where
  positive : ∀ᶠ z in 𝓝 p, (g z).Metric (b z)

namespace Realizes
variable (h : Realizes g b p)
include h

theorem inverse (x : V) :
    HasDerivAt (fun l => b (step p x l)) (derivInv (b p) ((g p).d x)) 0 := by
  have t : Tendsto (step p x) (𝓝 0) (𝓝 p) := ray_tendsto _ _
  have a := dual_deriv (g:=fun l => (g (step p x l)).val)
    (b:=fun l => b (step p x l)) ((t.eventually h.positive).mono fun _ u => ⟨u.left,u.right⟩) (h.first x)
  simpa only [step_zero] using a

theorem connection (x y : V) :
    HasDerivAt (fun l => christ (b (step p x l)) (g (step p x l)).d y)
      (dc (b p) (g p) x y) 0 := by
  have db : HasDerivAt (fun l => b (step p x l)) (derivInv (b (step p x 0)) ((g p).d x)) 0 :=
    by simpa only [step_zero] using h.inverse x
  simpa only [step_zero] using! christ_deriv (p:=g p) (x:=x) db (h.second x)
    (by rw [step_zero]) y

theorem trace (k : Realizes f r p) (a : Frame V ι) (x : V) :
    HasDerivAt (fun l =>
      vector a (f (step p x l)) (r (step p x l)) (g (step p x l)) (b (step p x l)))
      (vectorD a (f p) (r p) (g p) (b p) x) 0 := by
  have w i := ((h.connection x (a.e i)).sub (k.connection x (a.e i))).clm_apply
    (evald (h.inverse x) (a.l i))
  have e := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => w i)
  simp only [Pi.sub_apply,step_zero,Finset.sum_add_distrib] at e
  simpa only [vector,vectorD,Frame.trace,sub_apply] using! e
end Realizes
end Weak

end Ricci5.Kummer.Residual
