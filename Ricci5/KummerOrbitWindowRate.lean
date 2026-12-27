import Ricci5.KummerOrbitNegativeSmooth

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
local instance instWindowRateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {m D R a G L B J E U V : ℝ} {P : BackgroundScale}
    {s t : ModeSlice P R} {b : ModeSite} {p u v : Labels}

def ModeSite.controls (b : ModeSite) (s : ModeSlice P R) (G : ℝ) : Prop :=
  ∀ W : Resolved → Two, ∀ x ∈ modeBall,
    ‖b.read s.M W x‖^2 ≤ G * s.energy W (b.point x)

theorem ModeSite.controls_uniform (mp : 0 < m) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {P R} (s : ModeSlice P R), s.inBand m D →
      ∀ z : ScaleChart m D, z.a = R^8 → z.M.atlas = P → z.site.controls s G := by
  obtain ⟨G,hg,k⟩ := ScaleChart.field_control mp D
  refine ⟨G,hg,?_⟩
  intro P R s hs z ha hm
  obtain ⟨w,h,e,_⟩ := z.reuse s ha hm hs
  intro W x hx
  have d := k w W x hx
  rw [h,e] at d
  exact d

theorem ModeSite.controls.harmonic (h : b.controls s G)
    (gp : 0 < G) (q : s.HarmonicEstimate t a B L J E U V)
    (i : Tip) {X Y : b.formsL2}
    (hx : b.stores s.M (s.harmonic i) X) (hy : b.stores t.M (t.harmonic i) Y) :
    ‖a • (X-Y)‖ ≤ Real.sqrt (G * U) := by
  obtain ⟨int,le,_⟩ := q.2 i
  apply Real.le_sqrt_of_sq_le
  rw [window_ltwo_norm]
  have j := setIntegral_le_integral (s:=b.window) (int.const_mul G)
    (Eventually.of_forall fun y => mul_nonneg gp.le (s.energy_nonneg _ y))
  apply le_trans _ (j.trans _)
  · apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by norm_num)) (int.const_mul G).restrict
    filter_upwards [((hx.sub (hy.change (t.same_atlas s))).smul a),
      ae_restrict_mem b.open_window.measurableSet] with y eq my
    rw [eq]
    have r := h (s.harmonicDifference t a i) _ (b.window_region my).2
    rw [b.point_coord (b.window_region my)] at r
    exact r
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left le gp.le

theorem ModeSlice.triple_energy (s : ModeSlice P R) (j : Fin 3) (y : Resolved) :
    s.energy (s.triple j) y ≤ 8 := by
  let F := s.M.atlas.frame y
  have e := s.sol.form_coercive s.pos s.realises s.det s.normed s.small y (s.triple j y)
  change 7 * s.energy (s.triple j) y + 8 * framePair F (s.triple j y) (s.triple j y) ≤
    64 * rowSquare (fun k => framePair F (s.triple j y) (s.triple k y)) at e
  have h (k) : framePair F (s.triple j y) (s.triple k y) = (1:Mat) j k :=
    s.sol.gram F (s.M.atlas.frame_active y) j k
  simp only [h,one_apply_eq] at e
  have r : rowSquare (fun k => (1:Mat) j k) = 1 := by
    fin_cases j <;> norm_num [rowSquare,dotProduct,Fin.sum_univ_three,Matrix.one_apply]
  linarith only [r,e]

theorem ModeSite.controls.triple_step (h : b.controls t G) (gp : 0 < G)
    (hs : b.active s.M) (ht : b.active t.M)
    (cost : ∀ y, s.tripleCost t a y ≤ B)
    {x : C2} (hx : x ∈ modeBall) (j : Fin 3) :
    ‖a • (b.triple s.M s.A s.seq x j - b.triple t.M t.A t.seq x j)‖ ≤ Real.sqrt (G*B) := by
  have q := h (a • (s.triple j - t.triple j)) x hx
  have d : t.energy (a • (s.triple j - t.triple j)) (b.point x) ≤ B :=
    (Finset.single_le_sum (f:=fun k => t.energy (a • (s.triple k - t.triple k)) (b.point x))
      (fun _ _ => t.energy_nonneg _ _) (Finset.mem_univ j)).trans (cost _)
  have k := Real.le_sqrt_of_sq_le (q.trans (mul_le_mul_of_nonneg_left d gp.le))
  have i : b.read t.M (s.triple j) x = b.triple s.M s.A s.seq x j := by
    rw [b.read_same (t.same_atlas s)]
    exact s.sol.zoom_fundamental (hs hx) j
  have l : b.read t.M (t.triple j) x = b.triple t.M t.A t.seq x j :=
    t.sol.zoom_fundamental (ht hx) j
  rw [←i,←l]
  simpa only [ModeSite.read,zoomField,Pi.smul_apply,Pi.sub_apply,map_smul,map_sub] using k


def ModeSite.positive (b : ModeSite) (s : ModeSlice P R) (i : Tip) (x : C2) :=
  tripleMap (b.triple s.M s.A s.seq x) (s.M.seedMoment s.A s.seq i)

def positiveWindowRate (G B W : ℝ) :=
  3 * (1/2 * Real.sqrt (G*8) + W/2 * Real.sqrt (G*B))

theorem ModeSite.controls.positive_step (ds : b.controls s G) (dt : b.controls t G)
    (gp : 0 < G) (hs : b.active s.M) (ht : b.active t.M)
    (ps : s.AtPeriod (relativePeriod (R^8) p u) L)
    (pt : t.AtPeriod (relativePeriod (R^8) p v) L)
    {W : ℝ} (pw : ‖p+v‖ ≤ W) (scale : ‖a • (u-v)‖ ≤ 1)
    (cost : ∀ y, s.tripleCost t a y ≤ B) (i : Tip)
    {x : C2} (hx : x ∈ modeBall) :
    ‖a • (b.positive s i x - b.positive t i x)‖ ≤ (R^8)^2 * positiveWindowRate G B W := by
  let S := b.triple s.M s.A s.seq x
  let T := b.triple t.M t.A t.seq x
  let c := s.M.seedMoment s.A s.seq i
  let d := t.M.seedMoment t.A t.seq i
  let D := (R^8)^2/2 * Real.sqrt (G*8) + ((R^8)^2 * W/2) * Real.sqrt (G*B)
  have bd (j) : ‖a • (c j • S j - d j • T j)‖ ≤ D := by
    have k := Real.le_sqrt_of_sq_le ((ds (s.triple j) x hx).trans
      (mul_le_mul_of_nonneg_left (s.triple_energy j _) gp.le))
    have ks : ‖S j‖ ≤ Real.sqrt (G*8) := by
      rw [show S j = b.read s.M (s.triple j) x from (s.sol.zoom_fundamental (hs hx) j).symm]
      exact k
    have dm : ‖a • (c j - d j)‖ ≤ (R^8)^2/2 := by
      change ‖(a • (c-d)) j‖ ≤ _
      rw [show a • (c-d) = _ from ps.moment_delta pt a i,Pi.smul_apply,norm_smul,
        Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_of_le_one_right (by positivity)
        ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans scale))
    have cd : ‖d j‖ ≤ (R^8)^2 * W/2 := by
      rw [show d j = _ from pt.2.2.2.2.1.moments i j,norm_div,norm_neg,relativePeriod,
        Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm ((p+v) i) j).trans ((norm_le_pi_norm _ i).trans pw)) (sq_nonneg _)) (by norm_num)
    rw [show a • (c j • S j - d j • T j) =
      (a • (c j - d j)) • S j + d j • (a • (S j - T j)) by
        rw [smul_comm (d j) a, smul_assoc, ←smul_add]
        congr 1
        module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul (d j)]
    exact add_le_add (mul_le_mul dm ks (norm_nonneg _) (by positivity))
      (mul_le_mul cd (dt.triple_step gp hs ht cost hx j) (norm_nonneg _) ((norm_nonneg _).trans cd))
  let z := fun j => a • (c j • S j - d j • T j)
  have eq : a • (b.positive s i x - b.positive t i x) = z 0 + z 1 + z 2 := by
    change a • (c 0 • S 0 + c 1 • S 1 + c 2 • S 2 - (d 0 • T 0 + d 1 • T 1 + d 2 • T 2)) = _
    simp only [z,smul_sub,smul_add]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (bd 0) (bd 1))) (bd 2)).trans_eq
  unfold D positiveWindowRate
  ring


theorem ModeSite.stores.positive (hs : b.active s.M) (i : Tip)
    {X Y : b.formsL2} (hx : b.stores s.M (s.harmonic i) X)
    (hy : b.stores s.M (s.negative i) Y) :
    ∀ᵐ y ∂b.windowMeasure, (X-Y : b.formsL2) y = b.positive s i (b.coord y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub X Y,ae_restrict_mem b.open_window.measurableSet]
    with y h k e my
  rw [e,Pi.sub_apply,h,k,ModeSite.read_split _ hs _ (b.window_region my).2,add_sub_cancel_left]
  rfl

theorem window_bound {X : b.formsL2} {C : ℝ} (cp : 0 ≤ C)
    (h : ∀ᵐ y ∂b.windowMeasure, ‖X y‖ ≤ C) : ‖X‖ ≤ C := by
  apply le_of_sq_le_sq _ cp
  rw [window_ltwo_norm]
  have c := integrable_const (μ:=flatMeasure) ((C:ℝ)^2)
  have k := setIntegral_le_integral (s:=b.window) c (Eventually.of_forall fun _ => sq_nonneg _)
  apply le_trans _ (k.trans_eq (by simp [integral_const]))
  apply integral_mono_ae ((Lp.memLp X).integrable_norm_pow (by norm_num)) c.restrict
  filter_upwards [h] with y hy using pow_le_pow_left₀ (norm_nonneg _) hy 2

theorem ModeSite.controls.positive_ltwo (ds : b.controls s G) (dt : b.controls t G)
    (gp : 0 < G) (hs : b.active s.M) (ht : b.active t.M)
    (ps : s.AtPeriod (relativePeriod (R^8) p u) L)
    (pt : t.AtPeriod (relativePeriod (R^8) p v) L)
    {W : ℝ} (pw : ‖p+v‖ ≤ W) (scale : ‖a • (u-v)‖ ≤ 1)
    (cost : ∀ y, s.tripleCost t a y ≤ B) (i : Tip)
    {X Y : b.formsL2}
    (hx : ∀ᵐ y ∂b.windowMeasure, X y = b.positive s i (b.coord y))
    (hy : ∀ᵐ y ∂b.windowMeasure, Y y = b.positive t i (b.coord y)) :
    ‖a • (X-Y)‖ ≤ (R^8)^2 * positiveWindowRate G B W := by
  have wp := (norm_nonneg _).trans pw
  apply window_bound (by unfold positiveWindowRate; positivity)
  filter_upwards [hx,hy,Lp.coeFn_sub X Y,Lp.coeFn_smul a (X-Y),
    ae_restrict_mem b.open_window.measurableSet] with y h k e r my
  rw [r,Pi.smul_apply,e,Pi.sub_apply,h,k]
  exact ds.positive_step dt gp hs ht ps pt pw scale cost i (b.window_region my).2


theorem window_fderiv_bound {S : Set Labels} (op : IsOpen S)
    {X : Labels → b.formsL2} {K : ℝ} (kp : 0 ≤ K) (hv : v ∈ S)
    (rate : ∀ u ∈ S, ‖‖u-v‖⁻¹ • (X u-X v)‖ ≤ K) :
    ‖fderiv ℝ X v‖ ≤ K := by
  apply norm_fderiv_le_of_lip' ℝ kp
  filter_upwards [op.mem_nhds hv] with u hu
  by_cases e : u = v
  · simp [e]
  have q := rate u hu
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_le_iff₀ (norm_sub_pos_iff.mpr e),
    mul_comm] at q
  exact q

end Ricci5.Kummer.Forms.IndependentMarking
