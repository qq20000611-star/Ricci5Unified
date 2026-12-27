import Ricci5.KummerOrbitGluingMetric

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
local instance instForcedGridTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {S : ι → Set Labels} {B : ι → Labels → C2 → ChartTriple}
    {V : ι → Labels → C2 → Two} {G : ℝ}

/-- An inhomogeneous version of the interior grid estimate. Only the term
with no differences on the coefficient contains the top order of the unknown. -/
theorem grid_forced_interior
    (mem : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, B i a x ∈ unitRegion G)
    (sm : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (B i a) x)
    (cb : ∀ n, GridJets S (fun i a => B i a ∘ modeContraction) n)
    (cl : ∀ i a, a ∈ S i → FlatSystem 0 modeBall (V i a))
    (rhs : ∀ n, GridJets S (fun i a => modePairField
      (B i a ∘ modeContraction) (V i a ∘ modeContraction)) n)
    (mass : ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ i l u, List.length l = n → ModeGrid (S i) l u →
      DiskMassBound (1/8) (modeDelta l (V i) u) L) :
    ∀ n, GridJets S (fun i a => V i a ∘ modeContraction) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj l u len grid
    obtain ⟨L,lp,bd⟩ := mass j
    let X := fun i => B i (u i) ∘ modeContraction
    let Y := fun i => modeDelta (l i) (V i) (u i)
    have cx (k) : CompactJets X k :=
      cb 0 0 le_rfl (fun _ => []) u (fun _ => rfl) (fun i => (grid i).base) k
    have cy (i) : FlatSystem 0 modeBall (Y i) := (grid i).flat (cl i)
    have src (k) : CompactJets (fun i => modePairField (X i) (Y i ∘ modeContraction)) k := by
      have h := grid_pair_remainder (V:=fun i a => V i a ∘ modeContraction)
        (cb j) (fun m hm => ih m (lt_of_lt_of_le hm hj)) len grid k
      have c := (rhs j j le_rfl l u len grid k).plus h.minus
      simp only [← sub_eq_add_neg,sub_sub_cancel,modeDelta_contract] at c
      exact c
    simp only [modeDelta_contract]
    exact mode_pair_interior (B:=X) (V:=fun i => Y i ∘ modeContraction)
      (fun i _ hx => mem i _ (grid i).base _ (modeContraction_self hx))
      (fun i x hx => (sm i _ (grid i).base _ (modeContraction_self hx)).comp x
        modeContraction_smooth.contDiffAt)
      cx (fun i => contract_closed (cy i)) src
      (L:=(((1/8:ℝ)*(1/8))^2)⁻¹ * L) (by positivity)
      (fun i => contract_mass (cy i) (bd i _ _ (len i) (grid i)))
      (fun i => contract_integrable (cy i))



variable {C : ι → Labels → C2 → ChartTriple} {U : ι → Labels → C2 → Two}

theorem grid_forcing (c : ∀ n, GridJets S C n) (u : ∀ n, GridJets S U n)
    (eq : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, modePairField (B i a) (V i a) x =
      modePairField (C i a) (U i a) x) :
    ∀ n, GridJets S (fun i a => modePairField (B i a) (V i a)) n := by
  intro n j _ l p len grid k
  apply (grid_pair_jets (c j) (u j) len grid k).congr
  intro i x hx
  rw [modeDelta_at_point,modeDelta_at_point]
  exact (grid i).congr (fun a ha => eq i a ha x hx)


theorem FamilyJets.frame_grid {T : Set Labels} (h : FamilyJets T (fun _ => 1) B)
    (op : IsOpen T) (cv : Convex ℝ T) (n : ℕ) :
    GridJets (fun _ => T) (fun i a => B i a ∘ modeContraction) n := by
  obtain ⟨_,d⟩ := h.unit_data
  exact chart_grid_jets op cv d n

theorem family_of_grids {T : Set Labels} (op : IsOpen T)
    (sm : ∀ i a, a ∈ T → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (uncurry (V i)) (a,x))
    (jets : ∀ n, GridJets (fun _ : GridSample (fun _ : ι => T) n => T)
      (fun g => V g.idx) n) :
    FamilyJets T (fun _ => 1) V := by
  apply chart_control_of_mixed op sm
  intro n k
  let I := GridSample (fun _ : ι => T) n
  have reg (g : I) (x) (hx : x ∈ modeBall) :
      ContDiffAt ℝ ∞ (modeDelta g.steps (V g.idx) g.base) x :=
    g.grid.space_reg fun a ha => (sm g.idx a ha x hx).comp
      (f:=fun y : C2 => (a,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  have hj := jets n n le_rfl GridSample.steps GridSample.base GridSample.len GridSample.grid (k+1)
  apply grid_to_mixed (fun _ => op) (fun i a ha x hx =>
    sm i a ha x (modeDisk_sub (ball_subset_closedBall hx)))
  apply weighted_interior (fun _ => one_pos) reg _ (by constructor <;> norm_num)
  simpa only [inv_one,one_smul] using hj.sup fun g x hx => (reg g x hx).contDiffWithinAt

theorem DiskMassBound.smul {r L : ℝ} {f : C2 → Two} (h : DiskMassBound r f L) (t : ℝ) :
    DiskMassBound r (t • f) (t^2 * L) := by
  simp only [DiskMassBound,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  exact ⟨h.1.const_mul _,mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩

theorem ScaleChart.weight_mode_le {d D : ℝ} (z : ScaleChart d D) (al : z.a ≤ 1) (b : Tip) :
    z.a^2 * normalWeight z b ≤ 1 := by
  have ap := z.ha
  have low := radius_lower ap z.y
  have rp := ap.trans_le low
  unfold normalWeight
  split
  · rw [←mul_div_assoc,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ap.le al)).trans
      (pow_le_pow_left₀ ap.le low 2)
  · rw [←mul_div_assoc,div_le_one (by positivity),←pow_add]
    exact pow_le_pow_left₀ ap.le low 4

theorem DiskMassOrders.scale_mass {T : Set Labels} {f : Labels → C2 → Two}
    {W : ℕ → ℝ} {a δ : ℝ} (mass : DiskMassOrders T f W a)
    (wp : ∀ n, 0 ≤ W n) (nn : 0 ≤ δ * a) (le : δ * a ≤ 1)
    {l : List ModeIncrement} {u} (g : ModeGrid T l u) :
    DiskMassBound (1/8) (modeDelta l (fun v => δ • f v) u) (W l.length) := by
  have b := (mass (1/8) (by norm_num)).1 l u g
  have e : (fun x => modeDelta l (fun v => f v x) u) = modeDelta l f u :=
    funext fun x => (modeDelta_at_point f l u x).symm
  rw [e] at b
  rw [modeDelta_scale]
  apply (b.smul δ).mono
  calc
    _ = W l.length * (δ * a)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (wp _) (pow_le_one₀ nn le)

end Ricci5.Kummer.Forms.IndependentMarking
