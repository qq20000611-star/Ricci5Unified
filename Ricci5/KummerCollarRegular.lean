import Ricci5.KummerCollarSurface

/-! # Joint smoothness with independent scale and frame parameters -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {D : E → Spin →L[ℝ] Spin}

theorem leaf_smooth (h : Band (f p₀)) (k : Band (g p₀)) (m : 0 < flatNorm (A p₀))
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ g p₀) (e : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun y => leaf (f y) (g y) (A y)) p₀ := by
  apply form_smooth (fun _ => leaf_symm _ _ _)
  intro j
  simp_rw [leaf_diag]
  exact uncut_smooth h.pos (by rwa [k.back_mass]) ((ALE.regular.area h.1).comp _ a)
    (back_smooth k d e) ((dback k d e).clm_apply contDiffAt_const)

theorem shift_smooth (h : Band (f p₀)) (k : Band (g p₀))
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ g p₀) (e : ContDiffAt ℝ ∞ A p₀)
    (i : ContDiffAt ℝ ∞ D p₀) :
    ContDiffAt ℝ ∞ (fun y => shift (f y) (g y) (D y) (A y)) p₀ := by
  apply linear_smooth
  intro w
  have l := back_smooth k d e
  exact (arm_smooth k d l (i.clm_apply (contDiffAt_const (c:=w)))).sub
    ((dgo k d l).clm_apply (cover_smooth h.pos ((ALE.regular.area h.1).comp _ a) l
      (spin_smooth h a (contDiffAt_const (c:=w)))))

end Ricci5.Collar
