import Ricci5.KummerMarkUnit

/-! # Mixed derivatives of the moving coordinate changes with smooth parameters -/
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

theorem go_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => go (f p) (A p)) p₀ :=
  (h.forward _).comp p₀ (f:=fun p => (f p,A p)) (a.prodMk d)

theorem back_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => back (f p) (A p)) p₀ :=
  (h.reverse _).comp p₀ (f:=fun p => (f p,A p)) (a.prodMk d)

theorem dgo (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => fderiv ℝ (go (f p)) (A p)) p₀ := by
  apply ContDiffAt.fderiv (f:=fun p => go (f p)) _ d (n:=∞) (by simp)
  exact go_smooth (f:=f ∘ Prod.fst) (A:=Prod.snd) h (a.comp _ contDiffAt_fst) contDiffAt_snd

theorem dback (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun p => fderiv ℝ (back (f p)) (A p)) p₀ := by
  apply ContDiffAt.fderiv (f:=fun p => back (f p)) _ d (n:=∞) (by simp)
  exact back_smooth (f:=f ∘ Prod.fst) (A:=Prod.snd) h (a.comp _ contDiffAt_fst) contDiffAt_snd

theorem arm_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (u : ContDiffAt ℝ ∞ g p₀) :
    ContDiffAt ℝ ∞ (fun p => arm (f p) (g p) (A p)) p₀ := by
  apply ContDiffAt.clm_apply (f:=fun p => fderiv ℝ (fun q => go q (A p)) (f p)) _ u
  apply ContDiffAt.fderiv (f:=fun p q => go q (A p)) _ a (n:=∞) (by simp)
  exact go_smooth (f:=Prod.snd) (A:=A ∘ Prod.fst) h contDiffAt_snd (d.comp _ contDiffAt_fst)

end Ricci5.Mark
