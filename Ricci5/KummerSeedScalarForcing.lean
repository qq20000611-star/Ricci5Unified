import Ricci5.KummerCoreArithmetic
import Ricci5.KummerScalarSchauder
import Ricci5.KummerSeedDensityBounds
import Ricci5.KummerRadialSources

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The normalized determinant defect of an actual Kummer background is
small in the forcing norm of the compact scalar Schauder estimate. -/
noncomputable section
open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Annular ChartCompactness

private theorem radial_lipschitz : ∃ K : ℝ, 0≤K ∧ ∀ (P : BackgroundScale) (u v : ℝ),
    |Radial.density P.a P.S u-Radial.density P.a P.S v|≤(P.a^4/P.S^3*K)*|u-v| := by
  obtain ⟨K,hK,bd⟩ := Radial.defect_derivative_bound 1
  refine ⟨K,hK,fun P u v => ?_⟩
  let g := Radial.normalizedDefect
  have lip : ∀ x y, |g x-g y|≤K*|x-y| := by
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => Radial.normalizedDefect_smooth.differentiable (by simp) t)
      (fun t _ => by simpa only [Real.norm_eq_abs,iteratedDeriv_one] using bd t)
      (mem_univ y) (mem_univ x)
  have hs (t : ℝ) := congrFun (Radial.density_rescaled P.a P.hS.ne') t
  have eqn : Radial.density P.a P.S u-Radial.density P.a P.S v=
      P.a^4/P.S^2*(g (P.S⁻¹*u)-g (P.S⁻¹*v)) := by
    dsimp only [g]
    rw [mul_sub,←hs,←hs]
    ring
  have hS := P.hS
  rw [eqn,abs_mul,abs_of_nonneg (show 0≤P.a^4/P.S^2 by positivity)]
  calc
    _ ≤ P.a^4/P.S^2*(K*|P.S⁻¹*u-P.S⁻¹*v|) :=
      mul_le_mul_of_nonneg_left (lip _ _) (by positivity)
    _ = _ := by rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hS)]; field_simp [hS.ne']

private theorem core_density {P : BackgroundScale} {h : ℝ} {b : Tip} {s : Bool} {p : C2}
    (ok : Admissible P h (.core b s p)) {x : E} (hx : x∈closedBall (0:E) h)
    {v : Resolved} (atv : AtCoordinate P v x (.core b s p)) : P.relativeDensity v=1 := by
  obtain ⟨q,rfl,hq⟩ := atv
  rw [P.relativeDensity_cap]
  change Radial.density P.a P.S (radiusSq q.val)=1
  rw [←hq,CapHodgeScale.linear_apply,CapScale.dilate_radius]
  exact RadialHodge.density_one_inner P.hS (ok.2.2 x hx)

private theorem shell_density {P : BackgroundScale} {h r : ℝ} {b : Tip} {s : Bool} {z : C2}
    (ok : Admissible P h (.shell b s r z)) {x : E} (hx : x∈closedBall (0:E) h)
    {v : Resolved} (atv : AtCoordinate P v x (.shell b s r z)) :
    P.relativeDensity v=Radial.density P.a P.S (r^2*flatNorm (location z x)) := by
  obtain ⟨q,rfl,hq⟩ := atv
  have hl₀ := norm_pos_iff.mp (P.ha.trans_le (ok.2.2.2 x hx).1)
  have eqn : lead s (r • location z x)=r • lead s (location z x) := by cases s <;> rfl
  have hl : lead s (r • location z x)≠0 := eqn ▸ smul_ne_zero (P.ha.trans_le ok.1).ne' hl₀
  rw [P.relativeDensity_cap]
  change Radial.density P.a P.S (radiusSq q.val)=_
  rw [←hq,(encode_pullbacks s hl).1,flatNorm_scale]

private theorem window_density {P : BackgroundScale} {h : ℝ} {t : Torus}
    (ok : Admissible P h (.window t)) {x : E} (hx : x∈closedBall (0:E) h)
    {v : Resolved} (atv : AtCoordinate P v x (.window t)) : P.relativeDensity v=1 := by
  obtain ⟨q,rfl,hq⟩ := atv
  obtain ⟨q',hq',ext⟩ := ok x hx
  have eqn : q=q' := Subtype.ext (hq.symm.trans hq'.symm)
  subst q'
  exact P.relativeDensity_exterior ext

private theorem factor_bounds {P : BackgroundScale} {δ h : ℝ} (hδ : δ≤1)
    (ha : P.a≤1) {c : LocalPatch} (ok : Admissible P h c) :
    0<scalarRowFactor P δ c ∧ scalarRowFactor P δ c≤1 := by
  have powBound {r : ℝ} (hr : 0<r) (small : r≤1) : 0<r^2*multiplier r δ ∧ r^2*multiplier r δ≤1 := by
    have e : r^2*multiplier r δ=r^(1-δ) := by
      rw [multiplier_eq hr,←Real.rpow_natCast r 2,←Real.rpow_add hr]
      congr 1
      norm_num
      ring
    rw [e]
    exact ⟨Real.rpow_pos_of_pos hr _,Real.rpow_le_one hr.le small (sub_nonneg.mpr hδ)⟩
  cases c with
  | core b s p => exact powBound P.ha ha
  | shell b s r z => exact powBound (P.ha.trans_le ok.1) (ok.2.1.trans core_le_one)
  | window t => exact ⟨one_pos,le_rfl⟩

/-- The volume density in an arbitrary admissible chart, including a
shell meeting either edge of the gluing annulus. -/
theorem patch_density_holder {α : ℝ} (hα' : α≤1) :
    ∃ K : ℝ, 0≤K ∧ ∀ (P : BackgroundScale) (c : LocalPatch) (h : ℝ), h≤1 → Admissible P h c →
      ∀ x∈closedBall (0:E) h, ∀ x'∈closedBall (0:E) h, ∀ y y' : Resolved,
        AtCoordinate P y x c → AtCoordinate P y' x' c →
        |P.relativeDensity y-P.relativeDensity y'|≤K*(P.a^4/P.S^3)*‖x-x'‖^α := by
  obtain ⟨K,hK,lip⟩ := radial_lipschitz
  obtain ⟨L,hL,loc⟩ := compact_cube_bounds (centers_compact.prod (isCompact_closedBall (0:E) 1))
    (f:=fun p : C2 × E => flatNorm (location p.1 p.2))
    (fun p _ => (flatNorm_smooth.comp location_smooth).contDiffAt) hα'
  refine ⟨K*L,by positivity,?_⟩
  intro P c h h1 ok x hx x' hx' y y' atc atc'
  let d := ‖x-x'‖^α
  have dn : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
  have hs := P.hS
  change _≤K*L*(P.a^4/P.S^3)*d
  rw [show K*L*(P.a^4/P.S^3)*d=(P.a^4/P.S^3*K)*L*d by ring]
  have cn : 0≤(P.a^4/P.S^3*K)*L*d := by positivity
  cases c with
  | core b s p => rw [core_density ok hx atc,core_density ok hx' atc',sub_self,abs_zero]; exact cn
  | window t => rw [window_density ok hx atc,window_density ok hx' atc',sub_self,abs_zero]; exact cn
  | shell b s r z =>
    have center : z∈centers := by
      change flatNorm z∈Icc (1/2:ℝ) 2
      rw [ok.2.2.1]; constructor <;> norm_num
    have osc := (loc z h h1 (fun v hv => ⟨center,closedBall_subset_closedBall h1 hv⟩)).2 x hx x' hx'
    have rp : 0≤r := (P.ha.trans_le ok.1).le
    have ru : r≤1 := ok.2.1.trans core_le_one
    have r2 : r^2≤1 := by nlinarith [mul_nonneg rp (sub_nonneg.mpr ru)]
    rw [shell_density ok hx atc,shell_density ok hx' atc']
    refine (lip P _ _).trans ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    rw [show P.a^4/P.S^3*K*L*d=(P.a^4/P.S^3*K)*(L*d) by ring]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) r2).trans osc) (by positivity)


/-- A single constant works on every admissible core, annular and exterior
cube, for all small backgrounds and any finite measure of full support. -/
theorem scalarSeed_forcing {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1) :
    ∃ H : ℝ, 0≤H ∧ ∀ (P : BackgroundScale) [MeasurableSpace Resolved] (μ : Measure Resolved)
      [IsFiniteMeasure μ] [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ],
      P.a≤1 → seedError P≤1/2 → ScalarForcingBound P δ α (scalarSeed P μ)
        (8*seedError P+H*(P.a^4/P.S^3)) := by
  obtain ⟨K,hK,loc⟩ := patch_density_holder hα'
  refine ⟨12*K,by positivity,?_⟩
  intro P _ μ _ _ _ ha small c h hh h1 ok
  let F := scalarRowFactor P δ c
  let B := 8*seedError P+(12*K)*(P.a^4/P.S^3)
  have hs := P.hS
  have e := seedError_nonneg P
  have nonneg : 0≤B := by dsimp only [B]; positivity
  obtain ⟨fp,fu⟩ := factor_bounds hδ ha ok
  have wp := rowWeight_pos δ hh c
  have wu : rowWeight δ h c≤1 := by
    cases c <;> first | exact le_rfl | exact Real.rpow_le_one hh.le h1 (sub_nonneg.mpr hδ)
  have denom := mul_pos wp (Real.rpow_pos_of_pos hh α)
  have du := mul_le_one₀ wu (Real.rpow_nonneg hh.le α) (Real.rpow_le_one hh.le h1 hα)
  have divide {d : ℝ} (hd : 0<d) (u : d≤1) : B≤B/d := by
    rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right nonneg u
  constructor
  · intro x hx y atc
    calc
      _ = scalarRowFactor P δ c*(2*|scalarSeed P μ y|) := by rw [abs_mul,abs_mul,abs_of_pos fp,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*(4*seedError P) := (mul_le_of_le_one_left (by positivity) fu).trans
        (mul_le_mul_of_nonneg_left (scalarSeed_amplitude P μ small y) (by norm_num))
      _ ≤ B := by dsimp only [B]; nlinarith [show 0≤(12*K)*(P.a^4/P.S^3) by positivity]
      _ ≤ _ := divide wp wu
  · intro x hx x' hx' y y' atc atc'
    let d := ‖x-x'‖^α
    have dn : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
    have Dbound := loc P c h h1 ok x hx x' hx' y y' atc atc'
    calc
      _ = F*(2*|scalarSeed P μ y-scalarSeed P μ y'|) := by
        dsimp only [F]
        rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_pos fp,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*(6*|P.relativeDensity y-P.relativeDensity y'|) :=
        (mul_le_of_le_one_left (by positivity) fu).trans
          (mul_le_mul_of_nonneg_left (scalarSeed_difference P μ small y y') (by norm_num))
      _ ≤ 2*(6*(K*(P.a^4/P.S^3)*d)) := by gcongr
      _ ≤ B*d := by dsimp only [B]; nlinarith [mul_nonneg e dn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (divide denom du) dn

end Ricci5.Kummer.Variational
