import Ricci5.KummerOrbitRingGrid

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
local instance instRingMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D r θ U : ℝ} {S : Set Labels} {s : Labels → ModeSlice P R}
    {z : ScaleChart m D} {i : Tip} {B K O : ℕ → ℝ} {l : List ModeIncrement} {u : Labels}

theorem RingGridBound.split (h : RingGridBound s S m D B) (bp : ∀ n, 0 ≤ B n)
    (za : z.a = R^8) (hm : z.M.atlas = P) (act : z.site.active z.M.collarAtlas)
    (i : Tip) (grid : ModeGrid S l u) :
    (normalWeight z i = z.a^2 / radiusAt z.a z.y ^ 4 ∧
      radiusAt z.a z.y ≤ ringSize D * z.a) ∨
    ∀ x ∈ modeBall, ‖modeDelta l (fun v => z.site.alphaRead s i v x) u‖ ≤
      normalWeight z i * B l.length := by
  by_cases own : ∃ j, z.i = .cap i j
  · obtain ⟨j,cap⟩ := own
    have w : normalWeight z i = z.a^2 / radiusAt z.a z.y ^ 4 := by
      simp [normalWeight,cap]
    rcases le_total (radiusAt z.a z.y) (ringSize D * z.a) with near|far
    · exact Or.inl ⟨w,near⟩
    right
    rw [w]
    exact h z za i j cap far l u grid
  right
  intro x hx
  have zero (v : Labels) : z.site.alphaRead s i v x = 0 := by
    have a : z.site.active (s v).M.collarAtlas := by
      unfold ModeSite.active zoomDomain activeChart collarAtlas at act ⊢
      simp only [hm,(s v).atlas] at act ⊢
      exact act
    have e : (s v).M.comparisonTest i z.site.i = 0 := by
      change (s v).M.comparisonTest i z.i = 0
      cases eq : z.i with
      | window => rfl
      | cap k j =>
        have ne : k ≠ i := by rintro rfl; exact own ⟨j,eq⟩
        simp [comparisonTest,fixedTest,ne]
    rw [ModeSite.alphaRead,z.site.comparison_read (s v).M i hx,ModeSite.read,
      zoomField_test (a hx) (comparison_probe ((s v).shell i)).1,zoomTest,e,Pi.zero_apply,map_zero]
  rw [show (fun v => z.site.alphaRead s i v x) = (fun _ => 0) from funext zero]
  have e : modeDelta l (fun _ => (0:Two)) u = 0 := by
    cases l with
    | nil => rfl
    | cons => exact modeDelta_const _ (by simp) _
  rw [e,norm_zero]
  exact mul_nonneg (normalWeight_pos z i).le (bp _)

theorem DiskMassBound.sub_estimate {f g : C2 → Two} {L M : ℝ}
    (hr : r < 1/4) (c : ContinuousOn g (closedBall (0:C2) r))
    (cb : ∀ x ∈ closedBall (0:C2) r, ‖f x‖ ≤ L)
    (e : DiskMassBound r (f-g) M) :
    DiskMassBound r g (2*patchVolume*L^2 + 2*M) := by
  let T := closedBall (0:C2) r
  have cp := isCompact_closedBall (0:C2) r
  have i : IntegrableOn (fun _ => 2*L^2) T windowHaar :=
    integrableOn_const cp.measure_lt_top.ne
  have j := e.1.const_mul 2
  have le (x) (hx : x ∈ T) : ‖g x‖^2 ≤ 2*L^2 + 2 * ‖(f-g) x‖^2 := by
    have a := pow_le_pow_left₀ (norm_nonneg _) (cb x hx) 2
    have k := norm_sub_le (f x) ((f-g) x)
    rw [Pi.sub_apply,sub_sub_cancel] at k
    have b := pow_le_pow_left₀ (norm_nonneg _) k 2
    rw [Pi.sub_apply]
    linarith only [a,b,sq_nonneg (‖f x‖ - ‖f x - g x‖)]
  have ig : Integrable (fun x => ‖g x‖^2) (diskMeasure r) :=
    (c.norm.pow 2).integrableOn_compact cp
  refine ⟨ig,?_⟩
  have h := setIntegral_mono_on ig (i.add j) cp.measurableSet le
  change (∫ x in T, ‖g x‖^2 ∂windowHaar) ≤ (∫ x in T, 2*L^2 + 2 * ‖(f-g) x‖^2 ∂windowHaar) at h
  rw [integral_add i j,setIntegral_const,integral_const_mul,smul_eq_mul] at h
  have vol : windowHaar.real T ≤ patchVolume :=
    (measureReal_mono (closedBall_subset_closedBall (by linarith : r ≤ 2))
      (isCompact_closedBall (0:C2) 2).measure_lt_top.ne).trans (le_add_of_nonneg_left zero_le_one)
  apply h.trans
  exact add_le_add (by linarith only [mul_le_mul_of_nonneg_right vol (sq_nonneg L)])
    (mul_le_mul_of_nonneg_left e.2 (by norm_num : (0:ℝ) ≤ 2))


def ringMassCost (D θ U k o b : ℝ) :=
  max (2 / θ^4 * (k * ringSize D ^ 2)^2)
    (2 * patchVolume * b^2 + 2 * (2 / θ^4 * (o * (1+U^2))^2))

theorem ringMassCost_nonneg (D θ U k o b : ℝ) : 0 ≤ ringMassCost D θ U k o b :=
  le_max_of_le_left (by positivity)

theorem ScaleChart.error_weight (z : ScaleChart m D) (i : Tip)
    (upper : radiusAt z.a z.y ≤ U) :
    z.a^2 / radiusAt z.a z.y ^ 2 ≤ (1 + U^2) * normalWeight z i := by
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  unfold normalWeight
  split
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have a : radiusAt z.a z.y ^ 2 ≤ 1 + U^2 :=
    (pow_le_pow_left₀ rp.le upper 2).trans (le_add_of_nonneg_left zero_le_one)
  exact (show z.a^2 * radiusAt z.a z.y ^ 4 =
      radiusAt z.a z.y ^ 2 * (z.a^2 * radiusAt z.a z.y ^ 2) by ring).le.trans
    ((mul_le_mul_of_nonneg_right a (by positivity)).trans_eq (by ring))

theorem RingGridBound.mass (h : RingGridBound s S m D B) (bp : ∀ n, 0 ≤ B n)
    (za : z.a = R^8) (hm : z.M.atlas = P) (act : z.site.active z.M.collarAtlas)
    (wide : z.width θ) (ht : 0 < θ) (upper : radiusAt z.a z.y ≤ U)
    (op : IsOpen S) (cv : Convex ℝ S) (hr : r < 1/4)
    {F : Labels → C2 → Two} (f : WindowJetEstimate z.site S F K)
    (e : WindowJetEstimate z.site S (z.site.alphaRead s i - F) (fun n => (R^8)^2 * O n))
    (grid : ModeGrid S l u) {k : ℝ} (kk : K l.length ≤ k) (opos : 0 ≤ O l.length) :
    DiskMassBound r (fun x => modeDelta l (fun v => F v x) u)
      (ringMassCost D θ U k (O l.length) (B l.length) * (normalWeight z i)^2) := by
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  have wp := normalWeight_pos z i
  unfold ringMassCost
  rw [max_mul_of_nonneg _ _ (sq_nonneg _)]
  rcases h.split bp za hm act i grid with ⟨own,near⟩|far
  · apply (f.delta wide ht op cv hr grid).mono
    apply le_max_of_le_left
    rw [mul_assoc,←mul_pow,own]
    obtain ⟨X,_,data⟩ := f
    have kp := (norm_nonneg _).trans ((data u grid.base).2.2 l.length)
    have kn := kp.trans kk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul kk (pow_le_pow_left₀ rp.le near 2) (sq_nonneg _) kn
    exact (show K l.length * radiusAt z.a z.y ^ 4 =
      K l.length * radiusAt z.a z.y ^ 2 * radiusAt z.a z.y ^ 2 by ring).le.trans
      ((mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans_eq (by ring))
  let A := fun x => modeDelta l (fun v => z.site.alphaRead s i v x) u
  let V := fun x => modeDelta l (fun v => F v x) u
  have d := e.delta wide ht op cv hr grid
  have eq : (fun x => modeDelta l (fun v => (z.site.alphaRead s i - F) v x) u) = A - V := by
    funext x
    exact congrFun (modeDelta_sub l (fun v => z.site.alphaRead s i v x) (fun v => F v x)) u
  rw [eq,←za] at d
  obtain ⟨_,_,data⟩ := f
  have c : ContinuousOn V (closedBall (0:C2) r) :=
    grid.disk_continuous fun v hv => (data v hv).2.1.mono (closedBall_subset_ball hr)
  have a := DiskMassBound.sub_estimate hr c
    (fun x hx => far x (modeDisk_sub (ball_subset_closedBall (closedBall_subset_ball hr hx)))) d
  apply a.mono
  apply le_max_of_le_right
  have le : z.a^2 * O l.length / radiusAt z.a z.y ^ 2 ≤
      O l.length * (1+U^2) * normalWeight z i := by
    rw [mul_comm (z.a^2),mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.error_weight i upper) opos
  have a' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2)
    (by positivity : 0 ≤ 2 / θ^4)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left a' (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
