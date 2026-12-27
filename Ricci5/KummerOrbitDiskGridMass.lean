import Ricci5.KummerOrbitModeOrders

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
local instance instDiskGridMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem disk_energy_fatou {r : ℝ} {f : ℕ → C2 → ℝ} {F : C2 → ℝ} {D : ℝ}
    (fi : ∀ n, Integrable (f n) (diskMeasure r)) (fn : ∀ n y, 0 ≤ f n y)
    (cv : ∀ᵐ y ∂(diskMeasure r), Tendsto (fun n => f n y) atTop (𝓝 (F y)))
    (bd : ∀ n, (∫ y, f n y ∂(diskMeasure r)) ≤ D) :
    (∀ᵐ y ∂(diskMeasure r), 0 ≤ F y) ∧ Integrable F (diskMeasure r) ∧ (∫ y, F y ∂(diskMeasure r)) ≤ D := by
  have nn : ∀ᵐ y ∂(diskMeasure r), 0 ≤ F y :=
    cv.mono fun y hy => ge_of_tendsto hy (Eventually.of_forall fun n => fn n y)
  let g := fun n y => ENNReal.ofReal (f n y)
  have gm (n) : AEMeasurable (g n) (diskMeasure r) := (fi n).aemeasurable.ennreal_ofReal
  have b (n) : (∫⁻ y, g n y ∂(diskMeasure r)) ≤ ENNReal.ofReal D := by
    unfold g
    rw [←ofReal_integral_eq_lintegral_ofReal (fi n) (Eventually.of_forall (fn n))]
    exact ENNReal.ofReal_le_ofReal (bd n)
  have lim : (∫⁻ y, ENNReal.ofReal (F y) ∂(diskMeasure r)) ≤ ENNReal.ofReal D := by
    refine le_trans ?_ ((lintegral_liminf_le' (u:=atTop) gm).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall b))))
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [cv] with y hy
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hy).liminf_eq.symm
  have hi : Integrable F (diskMeasure r) := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (fi n).aestronglyMeasurable) cv,?_⟩
    unfold HasFiniteIntegral
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=D))
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) lim
    exact nn.mono fun y hy => Real.enorm_eq_ofReal hy
  rw [←ofReal_integral_eq_lintegral_ofReal hi nn] at lim
  exact ⟨nn,hi,(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (fn 0)).trans (bd 0))).mp lim⟩

variable {r B : ℝ} {S : Set Labels} {u : Labels} {F : Labels → C2 → Two}

/-- A square-integral bound in a fixed normalized coordinate disk. -/
def DiskMassBound (r : ℝ) (f : C2 → Two) (B : ℝ) : Prop :=
  Integrable (fun x => ‖f x‖^2) (diskMeasure r) ∧
    (∫ x, ‖f x‖^2 ∂diskMeasure r) ≤ B



theorem DiskMassBound.limit {G : ℝ → C2 → Two} {f : C2 → Two}
    (bound : ∀ᶠ t in stepFilter, DiskMassBound r (G t) B)
    (cv : ∀ x ∈ closedBall (0:C2) r, Tendsto (fun t => G t x) stepFilter (𝓝 (f x))) :
    DiskMassBound r f B := by
  obtain ⟨t,ht⟩ := Filter.exists_seq_tendsto stepFilter
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually bound)
  have a (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have b : Tendsto (fun n : ℕ => t (n+N)) atTop stepFilter :=
    ht.comp (tendsto_add_atTop_nat N)
  refine (disk_energy_fatou (r:=r) (f:=fun n x => ‖G (t (n+N)) x‖^2)
    (F:=fun x => ‖f x‖^2) (fun n => (a n).1) (fun _ _ => sq_nonneg _) ?_
    (fun n => (a n).2)).2
  filter_upwards [ae_restrict_mem (μ:=windowHaar) (measurableSet_closedBall
    (x:=(0:C2)) (ε:=r))] with x hx
  exact ((cv x hx).comp b).norm.pow 2

/-- Mixed differences control the actual pointwise parameter jets on the disk. -/
theorem disk_jet_mass (op : IsOpen S)
    (sm : ∀ x ∈ closedBall (0:C2) r, ContDiffOn ℝ ∞ (fun v => F v x) S)
    (hu : u ∈ S) {l : List Labels} (short : ShortLabels l)
    (bd : ∀ t, ModeGrid S t u → t.length = l.length →
      DiskMassBound r (fun x => modeDelta t (fun v => F v x) u) B) :
    DiskMassBound r (fun x => labelJet l (fun v => F v x) u) B := by
  induction l generalizing S F with
  | nil => exact bd [] hu rfl
  | cons p l ih =>
    have hp := short p (by simp)
    have hl : ShortLabels l := fun a ha => short a (List.mem_cons_of_mem _ ha)
    let w : ℝ → ModeIncrement := fun t => ⟨p,hp,t⟩
    apply DiskMassBound.limit (G:=fun t x => labelJet l ((w t).diff (fun v => F v x)) u)
    · have m : Tendsto (fun t : ℝ => u+t • p) stepFilter (𝓝 u) := by
        simpa using (tendsto_const_nhds (x:=u)).add
          ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
      filter_upwards [m (op.mem_nhds hu)] with t ht
      exact ih (F:=(w t).diff F) ((w t).open_domain op)
        (fun x hx => (w t).smooth op (sm x hx)) ⟨hu,ht⟩ hl
        (fun a ha al => bd (w t::a) ha (by simp [al]))
    · intro x hx
      have d := (labelJet_smooth l ((sm x hx).contDiffAt (op.mem_nhds hu))).differentiableAt (by simp)
      have m : Tendsto (fun t : ℝ => u+t • p) stepFilter (𝓝 u) := by
        simpa using (tendsto_const_nhds (x:=u)).add
          ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
      apply (hasLineDerivAt_iff_tendsto_slope_zero.mp (d.hasFDerivAt.hasLineDerivAt p)).congr'
      filter_upwards [m (op.mem_nhds hu)] with t ht
      exact ((w t).jet op (sm x hx) l (show u ∈ (w t).domain S from ⟨hu,ht⟩)).symm


variable {t : List ModeIncrement} {m D θ : ℝ}

theorem ModeGrid.disk_continuous (grid : ModeGrid S t u)
    (c : ∀ v ∈ S, ContinuousOn (F v) (closedBall (0:C2) r)) :
    ContinuousOn (fun x => modeDelta t (fun v => F v x) u) (closedBall (0:C2) r) := by
  induction t generalizing S F with
  | nil => exact c _ grid.base
  | cons w t ih =>
    exact ih (S:=w.domain S) (F:=w.diff F) grid (fun v hv =>
      ((c _ hv.2).sub (c _ hv.1)).const_smul _)

theorem ScaleChart.width_factor {z : ScaleChart m D} (wide : z.width θ) (ht : 0 < θ) :
    z.site.massFactor⁻¹ ≤ 2 / θ^4 / radiusAt z.a z.y ^ 4 := by
  have ar : 1/4 ≤ Complex.normSq z.i.areaCoefficient := z.site.area_bounds.1
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  rw [div_div, inv_eq_one_div, div_le_div_iff₀ z.site.massFactor_pos (by positivity)]
  change 1 * _ ≤ 2 * (2 * Complex.normSq z.i.areaCoefficient * (z.r * z.t)^2)
  unfold ScaleChart.width at wide
  nlinarith only [wide, mul_le_mul_of_nonneg_right ar (sq_nonneg (z.r*z.t))]

theorem ScaleChart.disk_delta_bound {z : ScaleChart m D} (wide : z.width θ) (ht : 0 < θ)
    (op : IsOpen S) (cv : Convex ℝ S) (hr : r < 1/4)
    {X : Labels → z.site.formsL2} (smooth : ContDiffOn ℝ ∞ X S)
    (eq : ∀ v ∈ S, ∀ᵐ y ∂z.site.windowMeasure, X v y = F v (z.site.coord y))
    (c : ∀ v ∈ S, ContinuousOn (F v) (closedBall (0:C2) r))
    (grid : ModeGrid S t u) (bound : ∀ v ∈ S, ‖iteratedFDeriv ℝ t.length X v‖ ≤ B) :
    DiskMassBound r (fun x => modeDelta t (fun v => F v x) u)
      (2 / θ^4 * (B / radiusAt z.a z.y ^ 2)^2) := by
  let f := fun x => modeDelta t (fun v => F v x) u
  have cf := grid.disk_continuous c
  obtain ⟨Y,ye⟩ := disk_two_exists cf
  have h := z.site.diskGraph_bound hr (modeDelta t X u,Y) ⟨f,cf,grid.window eq,ye⟩
  have bp := (norm_nonneg _).trans (bound _ grid.base)
  have a : ‖modeDelta t X u‖ ≤ B := by
    apply modeDelta_bound op cv smooth bp grid
    intro x hx l sh hl
    apply (grid_label_bound (smooth.contDiffAt (op.mem_nhds hx)) sh).trans
    rw [hl]
    exact bound x hx
  have k := pow_le_pow_left₀ (norm_nonneg Y) h 2
  change ‖Y‖^2 ≤ (Real.sqrt z.site.massFactor⁻¹ * ‖modeDelta t X u‖)^2 at k
  have pos := z.site.massFactor_pos
  rw [window_ltwo_norm,mul_pow,Real.sq_sqrt (by positivity)] at k
  have e : (fun x => ‖Y x‖^2) =ᵐ[diskMeasure r] fun x => ‖f x‖^2 :=
    ye.mono fun x hx => by simp only [hx,f]
  refine ⟨((Lp.memLp Y).integrable_norm_pow (by norm_num)).congr e,?_⟩
  rw [integral_congr_ae e] at k
  apply k.trans
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  exact (mul_le_mul (width_factor wide ht) (pow_le_pow_left₀ (norm_nonneg _) a 2)
    (sq_nonneg _) (by positivity)).trans_eq (by rw [div_pow,←pow_mul]; ring)

end Ricci5.Kummer.Forms.IndependentMarking
