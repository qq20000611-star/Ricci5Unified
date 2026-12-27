import Ricci5.KummerShelterDerivatives
import Ricci5.KummerMarkUnit

/-! # Exact normalization of both transverse coefficients on a full shell -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Twisted
open Ribbon (flow pad push)

open Collar
variable {a : ℝ}

theorem original (h : Band v) (s : 0 < S) (e : flatNorm q ≤ S) (w : Spin) :
    liftMap S v q w = fderiv ℝ turn (v,back (guide v) q)
      (w,-ALE.coverShift (magnitude v) (spin v w) (back (guide v) q)) := by
  rw [(full s e _).2,turn_d h,map_neg,←sub_eq_add_neg]
  rfl

theorem normalizedLift (m : 0 < a) (k : 0 < r) (w : Spin) (q : C2) :
    -ALE.coverShift (magnitude (a^2 • v)) (spin (a^2 • v) (a^2 • w)) (r • q) =
      r • ((base ((a/r)^2)).lift (v,q) w) := by
  have e : magnitude (a^2 • v) = r^2 * ((a/r)^2*magnitude v) := by
    rw [magnitude_scale _ (sq_pos_of_pos m),div_pow]
    field_simp
  rw [e,spin_scale v w (sq_pos_of_pos m),cover_scaled k]
  simp only [base,lift,bundle_apply,smul_neg]

theorem normalizedPole (h : Band v) (m : 0 < a) (k : 0 < r) (s : 0 < S)
    (e : flatNorm (r • q) ≤ S) (w : Spin) :
    r • pole (r^2/a) ((a/r)^2) (v,q) w = liftMap S (a^2 • v) (r • q) (a^2 • w) := by
  rw [original (h.rescale (sq_pos_of_pos m)) s e,normalizedBack h m k,
    normalizedLift m k,normalizedD h m k,pole_apply]
  rfl

theorem matches_full (h : Band v) (m : 0 < a) (k : 0 < r) (s : 0 < S)
    (e : flatNorm (r • q) < S) :
    Magnify.Matches r (a^2) (modelAt (r^2/a) ((a/r)^2)) (actual S) v q := by
  have l : ContinuousAt (fun p : Pair => flatNorm (r • p.2)) (v,q) := by
    unfold flatNorm; fun_prop
  have d : ∀ᶠ p : Pair in 𝓝 (v,q), Band p.1 ∧ flatNorm (r • p.2) < S :=
    (continuousAt_fst.tendsto.eventually h.nearby).and (l.eventually (gt_mem_nhds e))
  exact ⟨k,d.mono fun p g => (shell_eq g.1 m k s g.2.le).symm,
    d.mono fun p g => normalizedPole g.1 m k s g.2.le⟩

end Ricci5.Shelter
