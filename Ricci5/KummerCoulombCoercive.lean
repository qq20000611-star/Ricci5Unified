import Ricci5.KummerCoulombFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A local estimate for the metric energy. Its constant is uniform in
the differential, and it controls the coefficients in an exact coframe. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

theorem local_quadratic_control (y : Resolved) (W E : Resolved × GaugeVector → ℝ)
    (cw : Continuous W) (ce : Continuous E) (hw : ∀ z, 0 ≤ W z)
    (pos : ∀ x, x ≠ 0 → 0 < E (y,x))
    (sw : ∀ z (c : ℝ) x, W (z,c • x) = c^2 * W (z,x))
    (se : ∀ z (c : ℝ) x, E (z,c • x) = c^2 * E (z,x)) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 y, ∀ x, W (z,x) ≤ ((n:ℝ)+1) * E (z,x) := by
  let S := Metric.sphere (0:GaugeVector) 1
  let B (b : ProbeBound) := {z | W z / probeWeight b < E z}
  have mon : Monotone B := by
    intro a b ab z hz
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (hw z) (probeWeight_pos a)
      (show probeWeight a ≤ probeWeight b from add_le_add (Nat.cast_le.mpr ab.1) le_rfl)) hz
  have comp : IsCompact S := isCompact_sphere _ _
  have loc : ∀ z ∈ ({y} : Set Resolved) ×ˢ S, ∃ b, B b ∈ 𝓝 z := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have eq : q = y := hq
    subst q
    have nx : x ≠ 0 := by rintro rfl; simp [S] at hx
    obtain ⟨b,hb⟩ := probe_exists _ _ (fun _ => 0) (hw (y,x)) (fun _ => pos x nx)
    simp only [ProbeEstimate,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero,mul_zero,add_zero] at hb
    exact ⟨b,(cw.continuousAt.div_const _).eventually_lt ce.continuousAt hb⟩
  obtain ⟨b,hb⟩ := probe_cover (isCompact_singleton.prod comp) B mon loc
  obtain ⟨u,v,hu,_,pu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton comp isOpen_interior hb
  refine ⟨b.1,?_⟩
  filter_upwards [hu.mem_nhds (pu (mem_singleton y))] with q hq
  intro x
  change W (q,x) ≤ probeWeight b * E (q,x)
  by_cases hx : x = 0
  · subst x
    have a := sw q 0 0
    have d := se q 0 0
    simp at a d
    simp [a,d]
  let r := ‖x‖⁻¹
  have nr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have unit : r • x ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos nr,
      show r = ‖x‖⁻¹ from rfl,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have est : W (q,r • x) / probeWeight b < E (q,r • x) :=
    show (q,r • x) ∈ B b from interior_subset (uv (show (q,r • x) ∈ u ×ˢ v from ⟨hq,sv unit⟩))
  rw [sw,se,div_lt_iff₀ (probeWeight_pos b),mul_assoc,mul_comm (E (q,x))] at est
  exact (lt_of_mul_lt_mul_left est (sq_nonneg r)).le

def gaugeColumn (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (j : Probe) (z : Resolved × GaugeVector) :=
  ∑ i, z.2 i * M.gaugeB g (H i) j z.1

def gaugeEnergy (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (z : Resolved × GaugeVector) :=
  ∑ i, z.2 i * M.gaugeColumn g H (H i) z

theorem gaugeColumn_eval (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (j : Probe) (z : Resolved) (x : GaugeVector) :
    M.gaugeColumn g H j (z,x) =
      gaugeCombination M.atlas H x z (M.dualFlux g (scalarDifferential M.atlas j.val) z) := by
  simp only [gaugeCombination,_root_.sum_apply,smul_apply,smul_eq_mul,gaugeColumn,gaugeB]

theorem gaugeEnergy_eval (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (z : Resolved) (x : GaugeVector) :
    let a := gaugeCombination M.atlas H x
    M.gaugeEnergy g H (z,x) = a z (M.dualFlux g a z) := by
  intro a
  have ee (v : TangentSpace realModel z) : a z v =
      ∑ i, x i * scalarDifferential M.atlas (H i).val z v := by
    simp only [a,gaugeCombination,_root_.sum_apply,smul_apply,smul_eq_mul]
  rw [ee]
  unfold gaugeEnergy
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t => x i * t)
    ((M.gaugeColumn_eval g H (H i) z x).trans (M.gauge_symm g a _ z))

theorem gauge_local_bound (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (S : Finset Probe) (y : Resolved)
    (H : GaugeFrame) (inj : ∀ x : GaugeVector, x ≠ 0 → gaugeCombination M.atlas H x y ≠ 0) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 y, ∀ x : GaugeVector,
      (∑ j ∈ S, (M.gaugeColumn g H j (z,x))^2) + ∑ i, (x i)^2 ≤
        ((n:ℝ)+1) * M.gaugeEnergy g H (z,x) := by
  have cx (i : Fin 4) : Continuous (fun z : Resolved × GaugeVector => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have cc (j : Probe) : Continuous (M.gaugeColumn g H j) :=
    continuous_finsetSum _ fun i _ => (cx i).mul ((M.gaugeB_cont h g (H i) j).comp continuous_fst)
  have sc (z : Resolved) (c : ℝ) (x : GaugeVector) (j : Probe) :
      M.gaugeColumn g H j (z,c • x) = c * M.gaugeColumn g H j (z,x) := by
    simp only [gaugeColumn,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  apply local_quadratic_control y (fun z =>
    (∑ j ∈ S, (M.gaugeColumn g H j z)^2) + ∑ i, (z.2 i)^2) (M.gaugeEnergy g H)
  · exact (continuous_finsetSum _ fun j _ => (cc j).pow 2).add
      (continuous_finsetSum _ fun i _ => (cx i).pow 2)
  · exact continuous_finsetSum _ fun i _ => (cx i).mul (cc _)
  · exact fun _ => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro x nx
    rw [M.gaugeEnergy_eval]
    exact M.dualFlux_positive h g _ y (inj x nx)
  · intro z c x
    simp only [sc,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add,Finset.mul_sum]
  · intro z c x
    simp only [gaugeEnergy,sc,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Ricci5.Kummer.Forms.IndependentMarking
