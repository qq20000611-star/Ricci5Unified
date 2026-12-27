import Ricci5.KummerB4Variation

/-! # The trace derivative is a consequence of trace-freeness on neighbouring slices -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

variable {w : ℝ → Shift X} {g : ℝ → Jet (Space X)} {v : Space X} {r : ℝ → Sharp X}

def restrictForm : Lin (Form (Space X)) (Form X) :=
  bundle (fun A => slot2 x y => A (up x) (up y))
    (by intros; ext; rfl) (by intros; ext; rfl)

theorem Shift.firstForm_apply (b : Shift X) (g : Jet (Space X)) (x y : X) :
    b.firstForm g x y = b.flow g x y := b.split_S g x y

theorem Variation.trace (e : Variation w g v) (a : Frame X ι)
    (m : ∀ᶠ s in 𝓝 0, DualAt (g s).leaf.val (r s))
    (t : ∀ᶠ s in 𝓝 0, a.trace (r s) ((w s).firstForm (g s)) = 0) :
    a.trace (r 0) ((w 0).materialD (g 0) v) +
      a.trace (derivInv (r 0) ((g 0).gd v)) ((w 0).firstForm (g 0)) = 0 := by
  have hl : HasDerivAt (fun s => (g s).leaf.val) ((g 0).gd v) 0 :=
    restrictForm.hasFDerivAt.comp_hasDerivAt 0 e.metric
  have d := dual_deriv m hl
  have p (i : ι) := e.material (a.e i) (evald d (a.l i))
  have total := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => p i)
  have z := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (show (fun s => ∑ i, (w s).flow (g s) (a.e i) (r s (a.l i))) =ᶠ[𝓝 0] fun _ => (0:ℝ) from
      t.mono fun s eq => by simpa only [Frame.trace,Shift.firstForm_apply] using eq)
  simpa only [Frame.trace,Shift.firstForm_apply,Shift.materialD,bundle2_apply,
    Finset.sum_add_distrib] using total.unique z

end Ricci5.Kummer.Residual
