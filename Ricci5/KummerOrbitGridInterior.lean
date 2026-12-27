import Ricci5.KummerOrbitGridJetProducts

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
local instance instGridInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem ModeGrid.flat {S : Set Labels} {l : List ModeIncrement} {u : Labels}
    {V : Labels → C2 → Two} (g : ModeGrid S l u)
    (cl : ∀ a ∈ S, FlatSystem 0 modeBall (V a)) :
    FlatSystem 0 modeBall (modeDelta l V u) := by
  induction l generalizing V S with
  | nil => exact cl _ g.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (V:=w.diff V) g
    intro a ha x hx
    obtain ⟨s,c,_⟩ := cl (w.move a) ha.2 x hx
    obtain ⟨t,d,_⟩ := cl a ha.1 x hx
    have p : Mode.ClosedTwoAt (V (w.move a)) x := ⟨s.of_le (by simp),c⟩
    have q : Mode.ClosedTwoAt (V a) x := ⟨t.of_le (by simp),d⟩
    exact ⟨(s.sub t).const_smul w.t⁻¹,((p.sub q).smul w.t⁻¹).2,fderiv_const_apply _⟩

theorem modeDelta_contract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List ModeIncrement) (f : Labels → C2 → E) (u : Labels) :
    modeDelta l (fun a => f a ∘ modeContraction) u = modeDelta l f u ∘ modeContraction := by
  funext x
  rw [modeDelta_at_point,Function.comp_apply,modeDelta_at_point]
  rfl

variable {ι : Type} {S : ι → Set Labels} {B : ι → Labels → C2 → ChartTriple}
    {V : ι → Labels → C2 → Two} {G : ℝ}

/-- A common bound for each order of the parameter differences suffices on the small disk. -/
theorem grid_mode_interior
    (mem : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, B i a x ∈ unitRegion G)
    (sm : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (B i a) x)
    (cb : ∀ n, GridJets S (fun i a => B i a ∘ modeContraction) n)
    (cl : ∀ i a, a ∈ S i → FlatSystem 0 modeBall (V i a))
    (normal : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, WedgeNormal (B i a x) (V i a x))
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
      have h := grid_pair_source (V:=fun i a => V i a ∘ modeContraction)
        (cb j) (fun m hm => ih m (lt_of_lt_of_le hm hj))
        (fun i a ha _ hx => normal i a ha _ (modeContraction_self hx)) len grid k
      simp only [modeDelta_contract] at h
      exact h
    simp only [modeDelta_contract]
    exact mode_pair_interior (B:=X) (V:=fun i => Y i ∘ modeContraction)
      (fun i _ hx => mem i _ (grid i).base _ (modeContraction_self hx))
      (fun i x hx => (sm i _ (grid i).base _ (modeContraction_self hx)).comp x
        modeContraction_smooth.contDiffAt)
      cx (fun i => contract_closed (cy i)) src
      (L:=(((1/8:ℝ)*(1/8))^2)⁻¹ * L) (by positivity)
      (fun i => contract_mass (cy i) (bd i _ _ (len i) (grid i)))
      (fun i => contract_integrable (cy i))


theorem modeDelta_scale (l : List ModeIncrement) (f : Labels → C2 → Two) (u : Labels) (c : ℝ) :
    modeDelta l (fun a => c • f a) u = c • modeDelta l f u := by
  let L : (C2 → Two) →ₗ[ℝ] (C2 → Two) := c • LinearMap.id
  exact congrFun (modeDelta_linear L l f) u

theorem DiskMassOrders.normalized {T : Set Labels} {f : Labels → C2 → Two}
    {W : ℕ → ℝ} {a : ℝ} (mass : DiskMassOrders T f W a) (ap : 0 < a)
    {l : List ModeIncrement} {u} (g : ModeGrid T l u) :
    DiskMassBound (1/8) (modeDelta l (fun v => a⁻¹ • f v) u) (W l.length) := by
  have b := (mass (1/8) (by norm_num)).1 l u g
  have e : (fun x => modeDelta l (fun v => f v x) u) = modeDelta l f u :=
    funext fun x => (modeDelta_at_point f l u x).symm
  rw [e] at b
  rw [modeDelta_scale]
  simp only [DiskMassBound,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),
    mul_pow,integral_const_mul]
  refine ⟨b.1.const_mul _,(mul_le_mul_of_nonneg_left b.2 (sq_nonneg (a⁻¹))).trans ?_⟩
  exact le_of_eq (by field_simp)

variable {δ : ι → ℝ} {W : ℕ → ℝ}

theorem grid_weighted_interior
    (dp : ∀ i, 0 < δ i) (wp : ∀ n, 0 ≤ W n)
    (mem : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, B i a x ∈ unitRegion G)
    (sm : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (B i a) x)
    (cb : ∀ n, GridJets S (fun i a => B i a ∘ modeContraction) n)
    (cl : ∀ i a, a ∈ S i → FlatSystem 0 modeBall (V i a))
    (normal : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, WedgeNormal (B i a x) (V i a x))
    (mass : ∀ i, DiskMassOrders (S i) (V i) W (δ i))
    {n : ℕ} {l : ι → List ModeIncrement} {u : ι → Labels}
    (len : ∀ i, (l i).length = n) (grid : ∀ i, ModeGrid (S i) (l i) (u i))
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
    WeightedInterior δ (fun i => modeDelta (l i) (V i) (u i) ∘ modeContraction) r k := by
  let Y := fun i a => (δ i)⁻¹ • V i a
  have c (i a) (ha : a ∈ S i) : FlatSystem 0 modeBall (Y i a) := by
    intro x hx
    obtain ⟨s,h,_⟩ := cl i a ha x hx
    have q : Mode.ClosedTwoAt (V i a) x := ⟨s.of_le (by simp),h⟩
    exact ⟨s.const_smul ((δ i)⁻¹),(q.smul ((δ i)⁻¹)).2,fderiv_const_apply _⟩
  have p (i a) (ha : a ∈ S i) (x) (hx : x ∈ modeBall) : WedgeNormal (B i a x) (Y i a x) := by
    apply (capSymbol_zero_iff _ _).mp
    rw [show Y i a x = (δ i)⁻¹ • V i a x from rfl,map_smul,
      (capSymbol_zero_iff _ _).mpr (normal i a ha x hx),smul_zero]
  have bd := grid_mode_interior mem sm cb c p (fun m => ⟨W m,wp m,by
    intro i t v len g
    rw [← len]
    exact (mass i).normalized (dp i) g⟩) n n le_rfl l u len grid (k+1)
  simp only [modeDelta_contract,Y,modeDelta_scale] at bd
  have reg (i) := contract_closed ((grid i).flat (cl i))
  exact weighted_interior dp (fun i x hx => (reg i x hx).1)
    (bd.sup fun i x hx => ((reg i x hx).1.const_smul ((δ i)⁻¹)).contDiffWithinAt) hr

end Ricci5.Kummer.Forms.IndependentMarking
