import Ricci5.KummerA2Descent
import Ricci5.KummerA2Uniqueness
import Ricci5.KummerA2Uniform

/-! # Identification of the lifted sums as periodic forward solutions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {L : Cover} {c : Parity} {T a M B : ℝ} {F G : Field} {V : Tower}

theorem Solves.pull (h : Solves T V (extend T F)) : Solves T V F :=
  ⟨h.derivatives,h.initial,fun _ p => (h.equation p).trans (ext_eq _ p)⟩

theorem Solves.forward {k : ℕ} (h : Solves T V F) (l : Component L c V)
    (e : Par T V k a M) (j : 2 ≤ k) : Forward L T V F :=
  ⟨h,par_continuous e j,(l.data T).period⟩

theorem rough_forward (d : 0 < B) (e : T ≤ B^2)
    (h : Lift L T c F) (f : Rough T a M (extend T F)) :
    Forward L T (roughJet B (extend T F)) F :=
  (f.solves d e).pull.forward (h.heat d f.data) (f.heat d e) le_rfl

theorem regular_forward {G : Ix → Field} (d : 0 < B) (e : T ≤ B^2)
    (h : Lift L T c F) (f : Regular T a M F G) :
    Forward L T (regularJet B (extend T F) (fun i => extend T (G i))) F :=
  (f.refined.solves d e).pull.forward (h.regular d f) (f.refined.heat d e) (by decide)

theorem ClassicalOn.slab {k : ℕ} (h : ClassicalOn univ univ V k a M) (T : ℝ) :
    Par T V k a M :=
  ⟨h.jets.restrict (subset_univ _) le_rfl,h.estimates.restrict (subset_univ _)⟩

theorem Forward.correction {θ N : ℝ} {W : Tower} (h : Forward L T V F)
    (g : Component L c W) (u : Initial W) (p : ClassicalOn univ univ W 3 θ N) :
    Forward L T (V-W) (F-P W) := by
  have b := p.slab T
  refine ⟨⟨h.derivatives.sub (b.jets.restrict subset_rfl (by decide)),?_,?_⟩,
    h.continuous.sub (par_continuous b (by decide)), h.periodic.sub (g.data T).period⟩
  · intro x; simp only [Pi.sub_apply,h.initial x,u x,sub_zero]
  intro z x
  rw [P_sub,Pi.sub_apply,h.equation x]; rfl

theorem scaled_mono {D : Set Y} {k : ℕ} {q N t : ℝ}
    (h : Scaled D V k a q t M) (d : 0 < t) (e : M ≤ N) :
    Scaled D V k a q t N :=
  ⟨fun w j => (h.sup w j).mono (mul_le_mul_of_nonneg_right e (by positivity)),
    fun w j => (h.top w j).mono (mul_le_mul_of_nonneg_right e (by positivity)),
    fun w j => (h.time w j).mono (mul_le_mul_of_nonneg_right e (by positivity))⟩

end Ricci5.Kummer.AxisHeat
