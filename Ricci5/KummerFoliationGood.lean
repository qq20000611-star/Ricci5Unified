import Ricci5.KummerFoliationPath

/-! # Actual material strain is exactly a period mode -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

structure Good (B : ℝ → ℝ) (V : ℝ → Spin) (p : Space Space4) : Prop where
  size : 0 < B p.1
  area : ContDiffAt ℝ 2 B p.1
  body : ContDiffAt ℝ 2 V p.1
  place : p.2 ∈ chart 0

namespace Good
variable (h : Good B V p)
include h

theorem metric : ContDiffAt ℝ 2 (base B) p := base_smooth h.area h.size
theorem spin : ContDiffAt ℝ 2 (motion B V) p := motion_smooth h.area h.size h.body h.place

theorem near : ∀ᶠ q in 𝓝 p, Good B V q := by
  have s := continuousAt_fst (p:=p)
  filter_upwards [s.eventually (h.area.continuousAt.eventually (lt_mem_nhds h.size)),
    s.eventually (h.area.eventually (by simp)),s.eventually (h.body.eventually (by simp)),
    (continuousAt_snd (p:=p)).eventually ((isOpen_chart 0).eventually_mem h.place)] with q a b c d
  exact ⟨a,b,c,d⟩

theorem strain : entries (move (base B) (motion B V)) p.1 p.2 =
    ALE.strain B V p.1 p.2 := by
  rw [change (h.metric.differentiableAt (by norm_num)) (h.spin.differentiableAt (by norm_num)),
    base_entries,motion_leaf,ALE.strain]

theorem actual_mode :
    move (base B) (motion B V) p =
      rawMode (B p.1) (ALE.velocity (B p.1) (deriv B p.1) (V p.1)) p.2 := by
  have l := h.strain.trans
    (ALE.strain_eq (h.area.differentiableAt (by norm_num)).hasDerivAt h.size h.place V)
  exact (recover _).symm.trans (congrArg form l)

end Good

end Ricci5.Foliation
