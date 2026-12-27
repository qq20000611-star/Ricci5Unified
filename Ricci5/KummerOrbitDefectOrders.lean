import Ricci5.KummerOrbitDefectModel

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
local instance instDefectOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open PoleFrame Radial

variable {P : BackgroundScale} {R m D C L : ℝ} {S : Set Labels}
    {p u : Labels} {s : Labels → ModeSlice P R} {φ : Labels → Labels}
    {l : List ModeIncrement} {H : ℕ → ℝ}

theorem ModeSlice.defect_model (t : ModeSlice P R) (mp : 0 < m)
    (h : t.inBand m D) (e : t.p = relativePeriod (R^8) p u) (i : Tip) (x : C2) :
    magnitude ((p+u) i) ∈ Icc (Real.pi*m^2) (Real.pi*D^2) ∧
    axisDefect (t.M.tip i).scale modeShell x =
      defectModel ((p+u) i,defectData (Real.pi*m^2) (Real.pi*D^2) R x) := by
  have a := t.band_magnitude mp h i
  have rp := t.pos
  have ap : 0 < (R^8)^2 := by positivity
  rw [e,relativePeriod,magnitude_scale _ ap,mul_comm ((R^8)^2)] at a
  have k : magnitude ((p+u) i) ∈ Icc (Real.pi*m^2) (Real.pi*D^2) :=
    ⟨(mul_le_mul_iff_left₀ ap).mp a.1,(mul_le_mul_iff_left₀ ap).mp a.2⟩
  have r := t.realises
  rw [e] at r
  exact ⟨k,defectModel_eq (by positivity) rp k (t.realises i).2.2.1 (t.shell i)
    (t.M.ratios rp r i).2 x⟩

def GridDefectBound (s : Labels → ModeSlice P R) (S : Set Labels) (B : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (l : List ModeIncrement), l.length ≤ n → ∀ u, ModeGrid S l u →
    ∀ i x, ‖modeDelta l (fun v => axisDefect ((s v).M.tip i).scale modeShell x) u‖ ≤ B n

theorem grid_defect_bound (mp : 0 < m) (D : ℝ) (H : ℕ → ℝ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ {P R} {s : Labels → ModeSlice P R} {S : Set Labels} {p : Labels} {φ : Labels → Labels},
      R < 1 → IsOpen S → Convex ℝ S →
      (∀ v ∈ S, (s v).inBand m D) →
      (∀ v ∈ S, (s v).p = relativePeriod (R^8) p (φ v)) →
      (∀ v ∈ S, ContDiffAt ℝ ∞ φ v ∧ ∀ n, ‖iteratedFDeriv ℝ n φ v‖ ≤ H n) →
      GridDefectBound s S B := by
  let c := Real.pi*m^2
  let A := Real.pi*D^2
  obtain ⟨G,g⟩ := defectModel_bounds (C:=A) (show 0 < c by unfold c; positivity)
  refine ⟨gridMax (frechetCompCost H G),gridMax_nonneg _,?_⟩
  intro P R s S p φ hr op cv band param sm n l len u grid i x
  let f := fun v : Labels => defectModel ((p+v) i,defectData c A R x)
  have e (v) (hv : v ∈ S) := (s v).defect_model mp (band v hv) (param v hv) i x
  have k (v) (hv : v ∈ S) := g R ⟨(s v).pos,hr⟩ x p i (φ v) (e v hv).1
  have d (v) (hv : v ∈ S) : ContDiffAt ℝ ∞ (f ∘ φ) v :=
    (k v hv).1.comp v (sm v hv).1
  rw [grid.congr (g:=f ∘ φ) (fun v hv => (e v hv).2)]
  apply modeDelta_bound op cv (fun v hv => (d v hv).contDiffWithinAt) (gridMax_nonneg _ _) grid
  intro v hv t sh ht
  exact (grid_label_bound (d v hv) sh).trans ((frechet_comp_bound (sm v hv).1
    (k v hv).1 (sm v hv).2 (k v hv).2 t.length).trans (gridMax_le _ (ht.le.trans len)))


theorem ModeRowMass.uniform {q : Resolved → Period} {K : ℝ}
    (bd : ∀ y j, ‖q y j‖ ≤ K * (R^8)^2) : ModeRowMass q (3*K^2 * (R^8)^4) := by
  refine ⟨fun _ => 3*K^2 * (R^8)^4,integrable_const _,by simp,?_⟩
  refine Eventually.of_forall fun y => ?_
  apply (rowSquare_le (v:=q y) (ε:=K*(R^8)^2) (fun j => by
    rw [←Real.norm_eq_abs]; exact bd y j)).trans_eq
  ring

theorem modeDelta_eval (f : Labels → Resolved → Period) (l : List ModeIncrement)
    (u : Labels) (y : Resolved) (j : Fin 3) :
    modeDelta l f u y j = modeDelta l (fun x => f x y j) u := by
  let L : (Resolved → Period) →ₗ[ℝ] ℝ :=
    { toFun := fun X => X y j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (congrFun (modeDelta_linear L l f) u).symm

def markedGridCost (H : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  3*(‖-(Real.pi^2)⁻¹‖ * 2^n * ((|C|+1)*H n))^2

theorem GridDefectBound.marked (h : GridDefectBound s S H) (hp : ∀ n, 0 ≤ H n)
    (per : ∀ x ∈ S, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (cal : ∀ x ∈ S, (s x).Calibrated (relativePeriod (R^8) p x))
    (size : ∀ x ∈ S, ‖p+x‖ ≤ C) (i : Tip) (grid : ModeGrid S l u) :
    ModeRowMass (modeDelta l (fun x => (s x).markedProjection i) u)
      (markedGridCost H C l.length * (R^8)^4) := by
  unfold markedGridCost
  apply ModeRowMass.uniform
  intro y j
  rw [modeDelta_eval]
  let F := (s u).M.collarAtlas.atlas.frame y
  have e : (fun x => (s x).markedProjection i y j) =
      (fun x => (s x).markedAt i j F.index F.parameter.val) := by
    funext x
    unfold ModeSlice.markedProjection atFrame
    rw [collar_change ((s x).same_atlas (s u))]
    rfl
  rw [e]
  by_cases a : ∃ side, F.index = .cap i side
  case neg =>
    have q : (fun x => (s x).markedAt i j F.index F.parameter.val) = (fun _ => (0:ℝ)) :=
      funext fun x => (s x).marked_other i j F.index _ (not_exists.mp a)
    rw [q,show modeDelta l (fun _ => (0:ℝ)) u = 0 from
      (Submodule.mem_bot ℝ).mp (modeDelta_mem ⊥ l _ (by simp)),norm_zero]
    have := hp l.length
    positivity
  obtain ⟨side,k⟩ := a
  let z := F.parameter.val
  let f := fun v => axisDefect ((s v).M.tip i).scale modeShell z
  let A := (-(Real.pi^2)⁻¹) • LinearMap.id (R:=ℝ) (M:=ℝ)
  let V := fun v => gridMoment s i j v • f v
  have q : EqOn (fun x => (s x).markedAt i j F.index z) (A ∘ V) S := by
    intro v hv
    change (s v).markedAt i j F.index z = -(Real.pi^2)⁻¹ * (gridMoment s i j v * f v)
    rw [k,(s v).marked_cap (cal v hv),gridMoment,(per v hv).2.2.2.2.1.moments]
    unfold f
    ring
  rw [grid.congr q,modeDelta_linear]
  have b : ‖modeDelta l V u‖ ≤ 2^l.length * ((R^8)^2 * (|C|+1) * H l.length) :=
    grid_smul (c:=gridMoment s i j) (f:=f) grid (by positivity)
      (fun _ _ _ g => grid_moment per size i j g)
      (fun r le x g => h l.length r le x g i z)
  change ‖-(Real.pi^2)⁻¹ * modeDelta l V u‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
