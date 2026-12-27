import Ricci5.KummerA5System

/-! # Perturbative product estimates, with an explicit quadratic gain in the radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern}
  {P : Coefficients ι} {U : Vector ι} {D : Set Point} {r M N G L q : ℝ}

def rowPrice (ι : Type) [Fintype ι] := 6 + 4 * (Fintype.card ι : ℝ)
theorem row_pos (ι : Type) [Fintype ι] : 0 < rowPrice ι := by unfold rowPrice; positivity

theorem Coefficients.Size.row (a : P.Size p D r M) (d : 0 < r)
    (m : 0 ≤ M) (n : 0 ≤ N) (s : Rect p D)
    (g : ∀ i, Classical p (U i)) (v : ∀ i, Full D (U i) p.α q r N) (i : ι) :
    Source D (P.perturb p U i) p.α q r (rowPrice ι * M * N) := by
  have k := show 0 ≤ 2*N by positivity
  have h := a.top.mul (v i).second d m n
  have j := a.drift.mul ((v i).first d n s (g i)) d m k
  have x := source_sum (fun l => (a.reaction i l).mul ((v l).value d n s (g l)) d m k)
  rw [show 2+(q-2) = q by ring] at h
  rw [show 1+(q-1) = q by ring] at j
  rw [zero_add] at x
  exact ((h.add j).add x).mono d (le_of_eq (by unfold rowPrice; ring))

theorem Coefficients.Controlled.outer (a : P.Controlled p b G L) (m : 0 ≤ M)
    (g : ∀ i, Classical p (U i)) (v : ∀ i, GlobalU p (U i) M) (i : ι) :
    GlobalF p (P.perturb p U i) (rowPrice ι * G * M) :=
  a.global.row zero_lt_one a.global_nn m (rect_strip _) g v i

theorem Coefficients.Controlled.inner (a : P.Controlled p b G L) (m : 0 ≤ M)
    (g : ∀ i, Classical p (U i)) (v : ∀ i, BothU p b (U i) q M) (i : ι) :
    BothF p b (P.perturb p U i) q (rowPrice ι * L * M) :=
  fun c e _ h => (a.nearby c e h).row h.pos a.local_nn m (rect_cyl p _ _)
    g (fun j => v j c e h) i

theorem X.global_pi (e : Solution p b ι) (i : ι) : GlobalU p (fields e i) ‖e‖ :=
  Full.mono (e i).global zero_lt_one (norm_le_pi_norm _ _)
theorem X.near_pi (e : Solution p b ι) (i : ι) : BothU p b (fields e i) p.w ‖e‖ :=
  (e i).near.mono (norm_le_pi_norm _ _)

theorem Coefficients.Controlled.gain (a : P.Controlled p b G L)
    (e : Solution p b ι) (i : ι) :
    BothF p b (P.perturb p (fields e) i) p.γ (rowPrice ι * L * ‖e‖ * p.R^2) := by
  intro c w u h
  have k := a.inner (norm_nonneg e) (fun j => (e j).deriv) (X.near_pi e) i c w h
  have x := k.change_weight h.pos p.γ
  rw [show p.w-p.γ = 2 by unfold Params.γ; ring,Real.rpow_two] at x
  have := a.local_nn
  have := row_pos ι
  have := h.pos
  exact x.mono h.pos (by gcongr; exact h.small.le)

theorem Coefficients.Controlled.datum (a : P.Controlled p b G L)
    (e : Solution p b ι) (i : ι) : Datum p b (P.perturb p (fields e) i) := by
  have g (j) : Classical p (fields e j) := (e j).deriv
  have := a.local_nn; have := a.global_nn; have := row_pos ι
  refine ⟨a.circ g (fun j => (e j).circ) i,a.sym g (fun j => (e j).sym) i,?_,?_⟩
  · exact ⟨_,by positivity,a.outer (norm_nonneg e) g (X.global_pi e) i⟩
  exact ⟨_,by positivity,a.gain e i⟩

end Ricci5.Kummer.Terminal
