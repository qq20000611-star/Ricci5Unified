import Ricci5.KummerOrbitGridTriple

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instGridPositiveTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Labels}
    {u : Labels} {l : List ModeIncrement} {K H : ℝ}

theorem grid_smul {c : Labels → ℝ} {f : Labels → E}
    (grid : ModeGrid S l u) (kp : 0 ≤ K)
    (a : ∀ r : List ModeIncrement, r.length ≤ l.length → ∀ x, ModeGrid S r x →
      ‖modeDelta r c x‖ ≤ K)
    (b : ∀ r : List ModeIncrement, r.length ≤ l.length → ∀ x, ModeGrid S r x →
      ‖modeDelta r f x‖ ≤ H) :
    ‖modeDelta l (fun x => c x • f x) u‖ ≤ 2^l.length * (K*H) := by
  induction l generalizing S c f with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul,modeDelta,norm_smul]
    exact mul_le_mul (a [] le_rfl u grid) (b [] le_rfl u grid) (norm_nonneg _) kp
  | cons w l ih =>
    have e : w.diff (fun x => c x • f x) =
        (fun x => c x • w.diff f x) + (fun x => w.diff c x • (f ∘ w.move) x) := by
      funext x
      simp only [ModeIncrement.diff,Pi.add_apply,Function.comp_apply,smul_eq_mul]
      module
    rw [modeDelta,e,modeDelta_add,Pi.add_apply,List.length_cons,pow_succ',mul_assoc,two_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply ih (S:=w.domain S) grid
      · exact fun r le x g => a r (le.trans (Nat.le_succ _)) x (g.mono inter_subset_left)
      · exact fun r le x g => b (w::r) (Nat.succ_le_succ le) x g
    · apply ih (S:=w.domain S) grid
      · exact fun r le x g => a (w::r) (Nat.succ_le_succ le) x g
      · intro r le x g
        rw [modeDelta_move]
        exact b r (le.trans (Nat.le_succ _)) (w.move x) (g.move w)

variable {P : BackgroundScale} {R L C : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

def gridMoment (s : Labels → ModeSlice P R) (i : Tip) (j : Fin 3) (x : Labels) :=
  (s x).M.seedMoment (s x).A (s x).seq i j

theorem grid_moment (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (j : Fin 3) (grid : ModeGrid S l u) :
    ‖modeDelta l (gridMoment s i j) u‖ ≤ (R^8)^2 * (|C|+1) := by
  cases l with
  | nil =>
    have k := (norm_le_pi_norm ((p+u) i) j).trans ((norm_le_pi_norm _ i).trans (size u grid.base))
    rw [modeDelta,gridMoment,(per u grid.base).2.2.2.2.1.moments,relativePeriod,Pi.smul_apply,
      norm_div,norm_neg,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    exact mul_le_mul_of_nonneg_left (k.trans ((le_abs_self C).trans (by linarith))) (sq_nonneg _)
  | cons w l =>
    let d := (-((R^8)^2)/2) • ((w.t⁻¹ • (w.t • w.v)) i)
    have e : EqOn (w.diff (gridMoment s i j)) (fun _ => d j) (w.domain S) := by
      intro x hx
      have q := (per (w.move x) hx.2).moment_delta (per x hx.1) w.t⁻¹ i
      rw [ModeIncrement.move,add_sub_cancel_left] at q
      exact congrFun q j
    have a : ModeGrid (w.domain S) l u := grid
    rw [modeDelta,a.congr e]
    by_cases h : l = []
    · subst l
      rw [modeDelta]
      have k := (norm_le_pi_norm ((w.t⁻¹ • (w.t • w.v)) i) j).trans
        ((norm_le_pi_norm _ i).trans w.unit)
      unfold d
      rw [Pi.smul_apply,norm_smul,norm_div,norm_neg,Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (by positivity) k).trans
        ((div_le_self (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
          (le_mul_of_one_le_right (sq_nonneg _) (by simp)))
    · rw [modeDelta_const l h,norm_zero]
      positivity


variable {b : ModeSite} {m D G W : ℝ} {B : ℕ → ℝ}

def gridPositiveCost (B : ℕ → ℝ) (C G W : ℝ) (n : ℕ) :=
  3 * 2^n * ((|C|+1) * Real.sqrt (W * gridTripleCost B G n))

theorem gridPositiveCost_nonneg (B : ℕ → ℝ) (C G W : ℝ) (n : ℕ) :
    0 ≤ gridPositiveCost B C G W n := by
  unfold gridPositiveCost
  positivity

theorem SiteJetBound.positive (h : SiteJetBound ModeSlice.onSite s S m D B)
    (op : IsOpen S) (cv : Convex ℝ S) (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ S, (s v).inBand m D)
    (wp : 0 < W) (ctrl : ∀ v ∈ S, b.controls (s v) W) (act : ∀ v ∈ S, b.active (s v).M)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip)
    (grid : ModeGrid S l u) {x : C2} (hx : x ∈ modeBall) :
    ‖modeDelta l (fun v => b.positive (s v) i x) u‖ ≤
      (R^8)^2 * gridPositiveCost B C G W l.length := by
  let F := fun j v => gridMoment s i j v • b.familyFrame s v x j
  let N := 2^l.length * ((R^8)^2 * (|C|+1) * Real.sqrt (W * gridTripleCost B G l.length))
  have k (j) : ‖modeDelta l (F j) u‖ ≤ N :=
    grid_smul (c:=gridMoment s i j) (f:=fun v => b.familyFrame s v x j)
      grid (by positivity) (fun _ _ _ a => grid_moment per size i j a)
      (fun _ le _ a => h.local_triple op cv bp gp g band wp ctrl act a l.length le j hx)
  change ‖modeDelta l (F 0 + F 1 + F 2) u‖ ≤ _
  rw [modeDelta_add,modeDelta_add,Pi.add_apply,Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)).trans_eq
  unfold N gridPositiveCost
  ring

theorem ModeGrid.window {X : Labels → b.formsL2} {F : Labels → C2 → Two}
    (grid : ModeGrid S l u)
    (eq : ∀ v ∈ S, ∀ᵐ y ∂b.windowMeasure, X v y = F v (b.coord y)) :
    ∀ᵐ y ∂b.windowMeasure, modeDelta l X u y = modeDelta l (fun v => F v (b.coord y)) u := by
  induction l generalizing S X F with
  | nil => exact eq _ grid.base
  | cons w l ih =>
    have k := ih (S:=w.domain S) (X:=w.diff X) (F:=w.diff F) grid (by
      intro v hv
      filter_upwards [eq v hv.1,eq (w.move v) hv.2,Lp.coeFn_sub (X (w.move v)) (X v),
        Lp.coeFn_smul w.t⁻¹ (X (w.move v) - X v)] with y a d e m
      rw [ModeIncrement.diff,m,Pi.smul_apply,e,Pi.sub_apply,a,d]
      rfl)
    exact k

end Ricci5.Kummer.Forms.IndependentMarking
