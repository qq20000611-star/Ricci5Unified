import Ricci5.KummerALEAffine

/-! # Smoothness and actual chart overlap for both frame velocities -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

variable [FlatShape]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}
  {B : X → ℝ} {U : X → Spin} {P : X → C2} {n : ℕ∞ω}

theorem scaleSq_smooth (h : 0 < B x₀) (f : ContDiffAt ℝ n B x₀)
    (g : ContDiffAt ℝ n P x₀) (hn : n ≤ (⊤ : ℕ∞)) :
    ContDiffAt ℝ n (fun x => scaleSq (B x) (P x)) x₀ := by
  have k : ContDiff ℝ ∞ fibreSquare :=
    (normSq_smooth.comp contDiff_snd).mul ((CapMetric.weight_smooth.comp contDiff_fst).pow 2)
  exact (((k.of_le hn).contDiffAt.comp x₀ g).add (f.pow 2)).sqrt
    (add_pos_of_nonneg_of_pos (fibreSquare_nonneg _) (sq_pos_of_pos h)).ne'

theorem field_smooth (h : 0 < B x₀) (f : ContDiffAt ℝ n B x₀)
    (g : ContDiffAt ℝ n P x₀) (l : ContDiffAt ℝ n U x₀) (hn : n ≤ (⊤ : ℕ∞)) (d : Bool) :
    ContDiffAt ℝ n (fun x => affineField d (B x) (U x) (P x)) x₀ := by
  have e := scaleSq_smooth h f g hn
  have q : (scaleSq (B x₀) (P x₀):ℂ) ≠ 0 := by exact_mod_cast (scaleSq_pos h _).ne'
  have r : ContDiffAt ℝ n (fun x => Complex.normSq (P x).2) x₀ :=
    (normSq_smooth.of_le hn).contDiffAt.comp x₀ g.snd
  have w : ContDiffAt ℝ n (fun x => CapMetric.weight (P x).1) x₀ :=
    (CapMetric.weight_smooth.of_le hn).contDiffAt.comp x₀ g.fst
  have cast {v : X → ℝ} (z : ContDiffAt ℝ n v x₀) :
      ContDiffAt ℝ n (fun x => (v x : ℂ)) x₀ := Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ z
  have J (i : Fin 3) := cast ((contDiff_apply ℝ ℝ i).contDiffAt.comp x₀ l)
  have j : ContDiffAt ℝ n (fun x => signedSlant d (U x)) x₀ := by
    have k := (J 0).sub ((contDiffAt_const (c:=Complex.I)).mul (J 1))
    cases d
    · exact k
    · exact k.neg
  have k : ContDiffAt ℝ n (fun x => signedSlant d (U x) / (scaleSq (B x) (P x):ℂ)) x₀ := by
    simp only [div_eq_mul_inv]
    exact j.mul ((cast e).inv q)
  have c₁ : ContDiffAt ℝ n (fun x => conj (P x).1) x₀ :=
    Complex.conjCLE.contDiff.contDiffAt.comp x₀ g.fst
  have c₂ : ContDiffAt ℝ n (fun x => conj (P x).2) x₀ :=
    Complex.conjCLE.contDiff.contDiffAt.comp x₀ g.snd
  exact (((k.mul ((cast w).pow 2)).mul c₂).div_const 2).prodMk
    ((((contDiffAt_const (c:=Complex.I)).mul (J 2)).mul g.snd).sub (((k.mul (cast w)).mul (cast r)).mul c₁))

theorem actual_field_overlap (i : Tip) {x : Resolved}
    (hn : x ∈ chartSet i false) (hs : x ∈ chartSet i true) (b : ℝ) (u : Spin) :
    fderiv ℂ affineChange (coordinates i false x) (affineField false b u (coordinates i false x)) =
      affineField true b u (coordinates i true x) := by
  rw [show coordinates i true x = affineChange (coordinates i false x) from
    chart_transition i x hn hs,affineField_change (overlap_slope_ne_zero i hn hs)]

end Ricci5.ALE
