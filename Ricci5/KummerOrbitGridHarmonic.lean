import Ricci5.KummerOrbitGridEnergy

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
local instance instGridHarmonicTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R L C : ℝ} {p u : Labels}
  {S : Set Labels} {l : List ModeIncrement} {s : Labels → ModeSlice P R}

theorem ModeGrid.ae_eq {f g : Labels → Resolved → Period} (grid : ModeGrid S l u)
    (eq : ∀ x ∈ S, f x =ᵐ[flatMeasure] g x) :
    modeDelta l f u =ᵐ[flatMeasure] modeDelta l g u := by
  induction l generalizing S f g with
  | nil => exact eq u grid.base
  | cons w l ih =>
    apply ih (S:=w.domain S) (f:=w.diff f) (g:=w.diff g) grid
    intro x hx
    filter_upwards [eq x hx.1,eq (w.move x) hx.2] with y a b
    simp only [ModeIncrement.diff,Pi.smul_apply,Pi.sub_apply,a,b]

theorem ModeIncrement.unit (w : ModeIncrement) : ‖w.t⁻¹ • (w.t • w.v)‖ ≤ 1 := by
  by_cases h : w.t = 0
  · simp [h]
  rw [inv_smul_smul₀ h]; exact w.small

theorem harmonic_grid_source
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (i : Tip) (ne : l ≠ []) (grid : ModeGrid S l u) :
    ModeRowMass (modeDelta l (fun x => (s x).rowMap ((s x).harmonic i)) u) (3/4) := by
  obtain _ | ⟨w,l⟩ := l
  · contradiction
  let c := (-((R^8)^2)/2) • ((w.t⁻¹ • (w.t • w.v)) i)
  let f := fun x => (s x).rowMap ((s x).harmonic i)
  have h (x) (hx : x ∈ w.domain S) : w.diff f x =ᵐ[flatMeasure] fun _ => c := by
    filter_upwards [(s x).harmonic_rows i,(s (w.move x)).harmonic_rows i] with y a b
    change w.t⁻¹ • ((s (w.move x)).rows ((s (w.move x)).harmonic i) y -
      (s x).rows ((s x).harmonic i) y) = c
    rw [a,b,(per _ hx.2).moment_delta (per _ hx.1),ModeIncrement.move,add_sub_cancel_left]
  have g : ModeGrid (w.domain S) l u := grid
  have e := g.ae_eq h
  refine ⟨fun _ => 3/4,integrable_const _,by simp,?_⟩
  filter_upwards [e] with y hy
  change rowSquare (modeDelta l (w.diff f) u y) ≤ _
  rw [hy]
  by_cases q : l = []
  · subst l
    change rowSquare c ≤ _
    have a := (per (w.move u) g.base.2).moment_bound (per u g.base.1)
      (a:=w.t⁻¹) (by rw [ModeIncrement.move,add_sub_cancel_left]; exact w.unit) i
    rw [(per _ g.base.2).moment_delta (per _ g.base.1),ModeIncrement.move,add_sub_cancel_left] at a
    exact a.trans (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (pow_pos (s u).pos 8).le (pow_le_one₀ (s u).pos.le hr)))
  · rw [modeDelta_const l q]
    norm_num [rowSquare]

theorem grid_harmonic {B : ℕ → ℝ} (op : GridOperatorBound s S B)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (hr : R ≤ 1) (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeEnergyBound (s u) (modeDelta l (fun x => (s x).harmonic i) u)
      (gridEnergyCost (harmonicMassLimit C) B (fun _ => 3/4) l.length) := by
  let f := fun x => (s x).harmonic i
  rw [←mul_one (gridEnergyCost _ _ _ _)]
  apply grid_energy (f:=f) (D:=1) zero_le_one _ op _ _ _ l le_rfl u grid
  · intro x hx
    rw [mul_one]
    exact ⟨((s x).harmonic_mass i).1,(per x hx).harmonic_bound hr (size x hx) i⟩
  · intro r ne x g
    rw [mul_one]
    exact harmonic_grid_source per hr i ne g
  · intro r ne x _ H bd
    obtain _ | ⟨w,r⟩ := r
    · contradiction
    have mem := modeDelta_mem (u:=x) (harmonicSpan P R i) r (w.diff f)
      (fun z => (harmonicSpan P R i).smul_mem _ ((s (w.move z)).harmonic_mem (s z) i))
    obtain ⟨d,j,k,e⟩ := bd
    obtain ⟨t,a⟩ := (s x).harmonic_span_estimate mem j e
    exact ⟨t,by rw [modeDelta]; linarith only [a,k]⟩


theorem grid_error {B J : ℕ → ℝ} (op : GridOperatorBound s S B)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (i : Tip)
    (src : ∀ r : List ModeIncrement, r ≠ [] → ∀ x, ModeGrid S r x →
      ModeRowMass (modeDelta r (fun z => (s z).source i) x) (J r.length * (R^8)^4))
    (grid : ModeGrid S l u) :
    ModeEnergyBound (s u) (modeDelta l (fun x => (s x).error i) u)
      (gridEnergyCost L B J l.length * (R^8)^4) := by
  apply grid_energy (f:=fun x => (s x).error i) (by positivity) _ op _ _ _ l le_rfl u grid
  · exact fun x hx => (per x hx).2.2.2.2.2.2 i
  · intro r ne x g
    obtain ⟨d,j,k,e⟩ := src r ne x g
    refine ⟨d,j,k,?_⟩
    filter_upwards [e,g.ae_eq (fun y _ => (s y).equation i)] with z hz eq
    change rowSquare (modeDelta r (fun y => (s y).rows ((s y).error i)) x z) ≤ d z
    rwa [eq]
  · intro r _ x _ H bd
    have mem := modeDelta_mem (u:=x) (modeErrorSpan P R) r (fun y => (s y).error i)
      (fun z => (s z).error_mem i)
    obtain ⟨d,j,k,e⟩ := bd
    obtain ⟨t,a⟩ := (s x).span_estimate mem j e
    exact ⟨t,by linarith only [a,k]⟩

end Ricci5.Kummer.Forms.IndependentMarking
