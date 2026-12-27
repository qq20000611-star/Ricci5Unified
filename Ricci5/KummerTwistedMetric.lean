import Ricci5.KummerTwistedCone

/-! # A unified rescaled family for both the neck and the core edge -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

def shell (b : ℝ) (p : Rotation) (q : C2) :=
  Collar.pull (cone b (unwind p q)) (fderiv ℝ (unwind p) q)

theorem apply_shell (b : ℝ) (p : Rotation) (q i j : C2) :
    shell b p q i j =
      cone b (unwind p q) (fderiv ℝ (unwind p) q i) (fderiv ℝ (unwind p) q j) := rfl

theorem symmetric (b : ℝ) (p : Rotation) (q : C2) : Symm (shell b p q) := by
  intro i j
  rw [apply_shell,apply_shell,cone_symm b (unwind p q)]

theorem positive (h : Band p.1) (d : 0 ≤ b) (k : 0 < flatNorm q) : Positive (shell b p q) := by
  intro j i
  rw [apply_shell]
  have u : 0 < flatNorm (unwind p q) := by rw [(stable h _).1]; exact k
  apply active b d u
  exact fun e => i (inj h q (e.trans (map_zero _).symm))

theorem smooth (h : Band (f l).1) (m : 0 < flatNorm (A l)) (d : ContDiffAt ℝ ∞ f l)
    (k : ContDiffAt ℝ ∞ A l) (g : ContDiffAt ℝ ∞ c l) :
    ContDiffAt ℝ ∞ (fun y => shell (c y) (f y) (A y)) l := by
  apply form_smooth (fun _ => symmetric _ _ _)
  intro j
  simp only [apply_shell,cone_diag]
  exact uncut_regular (by rwa [(stable h _).1]) g (regular h d k).1
    ((derivative h d k).clm_apply contDiffAt_const)

theorem shell_eq (h : Band v) (e : 0 < a) (k : 0 < r) (m : 0 < S) (d : flatNorm (r • q) ≤ S) :
    metric S (a^2 • v) (r • q) = shell ((a/r)^2*magnitude v) (v,r^2/a) q := by
  let w : Rotation := (v,r^2/a)
  have n : 0 < w.2 := div_pos (sq_pos_of_pos k) e
  have u : unwind w = back (param w) := funext fun _ => ite_eq_left n
  have j : magnitude (a^2 • v) / r^2 = (a/r)^2 * magnitude v := by
    rw [magnitude_scale _ (sq_pos_of_pos e),div_pow,div_mul_eq_mul_div]
  rw [(Collar.full m d _).1,relation h e k]
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro l
  change leaf _ (r^2 • param w) _ _ _ = shell _ w _ _ _
  rw [leaf_apply,apply_shell,u,back_scale _ k,resize k,j,
    (allowed h n).back_scaled k,(allowed h n).back_scaled k]

end Ricci5.Twisted
