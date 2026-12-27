import Ricci5.KummerMarkFields

/-! # End coefficients across the flat limit, with varying period direction -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {n : WithTop ℕ∞}

variable [FlatShape]

omit [FlatShape] in
theorem rotate_smooth {Q : E → ℍ} (a : ContDiffAt ℝ ∞ Q p₀) (b : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => rotate (Q p) (A p)) p₀ :=
  quat.symm.contDiff.contDiffAt.comp _ (a.mul (quat.contDiff.contDiffAt.comp _ b))

theorem tail_smooth (h : Band (f p₀)) (k : 0 < flatNorm (A p₀)) (e : 0 ≤ c p₀)
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) (u : ContDiffAt ℝ ∞ g p₀)
    (j : ContDiffAt ℝ ∞ B p₀) (s : ContDiffAt ℝ ∞ c p₀) :
    ContDiffAt ℝ ∞ (fun p => (metricTail (f p) (c p) (A p) (B p),
      vectorTail (f p) (g p) (c p) (A p))) p₀ := by
  let m : E → ALE.EndPoint := fun p => (c p,rotate (star (lift (f p))) (A p),
    rotate (star (lift (f p))) (B p),spin (f p) (g p))
  have l := (lift_smoothAt h.1).comp _ a
  have r : ContDiffAt ℝ ∞ (fun p => star (lift (f p))) p₀ :=
    ALE.conjugate.contDiff.contDiffAt.comp _ l
  have t : ContDiffAt ℝ ∞ m p₀ :=
    s.prodMk ((rotate_smooth r d).prodMk ((rotate_smooth r j).prodMk (spin_smooth h a u)))
  have b : 0 < flatNorm (m p₀).2.1 := by simp [m,isometry h.star_unit,k]
  have z := (ALE.end_smooth (z:=m p₀) e b).comp _ t
  exact z.fst.prodMk (rotate_smooth l z.snd)

end Ricci5.Mark
