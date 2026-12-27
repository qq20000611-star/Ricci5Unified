import Ricci5.KummerOrbitGridWindow
import Ricci5.KummerFrechetComp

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
local instance instGridComposeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Labels → E} {u : Labels} {K : ℝ}

theorem grid_label_list (n : ℕ) (v : Fin n → Labels) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ l : List Labels, ShortLabels l ∧ l.length = n ∧ ∀ x, ContDiffAt ℝ n f x →
      iteratedFDeriv ℝ n f x v = labelJet l f x := by
  induction n with
  | zero => exact ⟨[],by simp [ShortLabels],rfl,fun x _ => iteratedFDeriv_zero_apply v⟩
  | succ n ih =>
    obtain ⟨l,hs,hl,eq⟩ := ih (Fin.tail v) (fun i => hv i.succ)
    refine ⟨v 0::l,by simp [ShortLabels] at hs ⊢; exact ⟨hv _,hs⟩,by simp [hl],?_⟩
    intro x hx
    have e : (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) =ᶠ[𝓝 x] labelJet l f := by
      filter_upwards [(hx.of_le (Nat.cast_le.mpr (Nat.le_succ n))).eventually (by simp)]
        with y hy using eq y hy
    have d := hx.differentiableAt_iteratedFDeriv (m:=n) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    rw [d.iteratedFDeriv_succ_apply_left',e.fderiv_eq]
    rfl

theorem grid_frechet_bound (sm : ContDiffAt ℝ ∞ f u) {n : ℕ}
    (h : ∀ l, ShortLabels l → l.length = n → ‖labelJet l f u‖ ≤ K) :
    ‖iteratedFDeriv ℝ n f u‖ ≤ K := by
  apply multi_norm_of_unit_ball
  intro v hv
  obtain ⟨l,hs,hl,e⟩ := grid_label_list (f:=f) n v hv
  rw [e u (sm.of_le (by simp))]
  exact h l hs hl

theorem grid_label_bound (sm : ContDiffAt ℝ ∞ f u) {l : List Labels} (sh : ShortLabels l) :
    ‖labelJet l f u‖ ≤ ‖iteratedFDeriv ℝ l.length f u‖ := by
  obtain ⟨v,hv,e⟩ := labelJet_affine (E:=E) l sh (ContinuousLinearMap.id ℝ Labels)
    (fun _ h => h) rfl
  have eq : labelJet l f u = iteratedFDeriv ℝ l.length f u v := by
    simpa using e f 0 u (by simpa using sm.of_le (show (l.length : WithTop ℕ∞) ≤ ∞ by simp))
  rw [eq]
  apply ((iteratedFDeriv ℝ l.length f u).le_opNorm v).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hv i))

def gridMax (B : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), |B i|

theorem gridMax_nonneg (B : ℕ → ℝ) (n : ℕ) : 0 ≤ gridMax B n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gridMax_le (B : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : B k ≤ gridMax B n :=
  (le_abs_self _).trans (Finset.single_le_sum (f:=fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

theorem SiteJetBound.comp {P : BackgroundScale} {R m D : ℝ}
    {S T : Set Labels} {s : Labels → ModeSlice P R}
    {F : ModeSite → ModeSlice P R → ChartTriple} {M B : ℕ → ℝ}
    (h : SiteJetBound F s S m D B) {φ : Labels → Labels}
    (op : IsOpen T) (sm : ∀ x ∈ T, φ x ∈ S ∧ ContDiffAt ℝ ∞ φ x ∧
      ∀ n, ‖iteratedFDeriv ℝ n φ x‖ ≤ M n) :
    SiteJetBound F (s ∘ φ) T m D (gridMax (frechetCompCost M B)) := by
  intro x hx y
  obtain ⟨hx',d,k⟩ := sm x hx
  obtain ⟨z,a,b,c,reg,bd⟩ := h _ hx' y
  let g := fun w => F z.site (s w)
  refine ⟨z,a,b,c,?_,?_⟩
  · filter_upwards [op.mem_nhds hx,d.continuousAt.eventually reg] with w hw r
    exact r.comp w (sm w hw).2.1
  · intro n l sh le
    have bg (i) : ‖iteratedFDeriv ℝ i g (φ x)‖ ≤ B i :=
      grid_frechet_bound reg.self_of_nhds fun t ht len => bd i t ht len.le
    exact (grid_label_bound (reg.self_of_nhds.comp x d) sh).trans
      ((frechet_comp_bound d reg.self_of_nhds k bg l.length).trans (gridMax_le _ le))


theorem grid_shift_bounds (d : ℝ) (K : ℕ → ℝ) :
    ∃ H : ℕ → ℝ, ∀ (φ : Labels → Labels) (x : Labels), x ∈ ball 0 d →
      ContDiffAt ℝ ∞ φ x → (∀ n, ‖iteratedFDeriv ℝ n (φ-id) x‖ ≤ K n) →
      ∀ n, ‖iteratedFDeriv ℝ n φ x‖ ≤ H n := by
  have a (n : ℕ) := (isCompact_closedBall (0:Labels) d).exists_bound_of_continuousOn
    ((contDiff_id (𝕜:=ℝ) (E:=Labels) (n:=∞)).continuous_iteratedFDeriv (m:=n)
      (by simp)).continuousOn
  choose A b using a
  refine ⟨fun n => K n + A n,?_⟩
  intro φ x hx df bd n
  have t := bd n
  have p : ContDiffAt ℝ n φ x := df.of_le (by simp)
  rw [iteratedFDeriv_sub_apply p contDiffAt_id] at t
  exact (norm_le_norm_sub_add _ _).trans (add_le_add t (b n _ (ball_subset_closedBall hx)))

theorem harmonic_window_iterated {P : BackgroundScale} {R G L C : ℝ} {p : Labels}
    {S : Set Labels} {s : Labels → ModeSlice P R} {b : ModeSite}
    {B : ℕ → ℝ} (op : IsOpen S)
    (rate : GridOperatorBound s S B) (gp : 0 < G)
    (ctrl : ∀ x ∈ S, b.controls (s x) G)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C)
    (i : Tip) {X : Labels → b.formsL2} (cx : ContDiffOn ℝ ∞ X S)
    (st : ∀ x ∈ S, b.stores (s x).M ((s x).harmonic i) (X x))
    (hu : u ∈ S) (n : ℕ) :
    ‖iteratedFDeriv ℝ n X u‖ ≤ Real.sqrt (G * harmonicGridCost C B n) := by
  apply grid_frechet_bound (cx.contDiffAt (op.mem_nhds hu))
  intro l sh hl
  subst n
  exact harmonic_window_jets op rate gp ctrl per hr size i cx st hu l sh

end Ricci5.Kummer.Forms.IndependentMarking
