import Ricci5.KummerWeakSymbolCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Quantitative ellipticity for the actual chart equations on one fixed fibre.
The constant may depend on the base point, marking and metric. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

abbrev SymbolPair := ChartDual × ChartDual

theorem chartSymbolSize_cont (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (H : GaugeFrame)
    {z : Resolved} (F : SurfaceFrame z) (u : SymbolPair) :
    ContinuousAt (fun t : C2 × SymbolPair => M.chartSymbolSize g H F.index t.1 t.2.1 t.2.2)
      (F.parameter.val,u) := by
  let t := (F.parameter.val,u)
  have cx : ContinuousAt (fun w : C2 × SymbolPair => w.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have cy : ContinuousAt (fun w : C2 × SymbolPair => w.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  apply ContinuousAt.add
  · apply ContinuousAt.abs
    unfold fluxMatrixRow
    apply probe_sum_cont
    intro k
    apply (cx.clm_apply continuousAt_const).mul
    unfold chartFluxPair
    apply probe_sum_cont
    intro l
    have hv := M.dualFlux_smooth h g (scalarDifferential_smooth M.atlas (H k).property) F l
    exact (hv.continuousAt.comp (f:=Prod.fst) (x:=t) continuousAt_fst).mul
      (cy.clm_apply continuousAt_const)
  · apply probe_sum_cont
    intro k
    have ca : ContinuousAt (fun w : C2 × SymbolPair => M.blockForm F.index w.1 k) t :=
      ((M.marked_regular (e:=component k) rfl).smooth F).continuousAt.comp
        (f:=Prod.fst) (x:=t) continuousAt_fst
    exact ((jet_bracket_cont ca cx cy).div_const _).abs

theorem chartSymbolSize_scale (M : IndependentMarking) (g : GaugeMetric) (H : GaugeFrame)
    (i : ChartIndex) (x : C2) (ξ η : ChartDual) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    M.chartSymbolSize g H i x (r • ξ) (t • η) = r * t * M.chartSymbolSize g H i x ξ η := by
  have eq : M.fluxMatrixRow g H i x (r • ξ) (t • η) = r * t * M.fluxMatrixRow g H i x ξ η := by
    simp only [fluxMatrixRow,chartFluxPair,smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [chartSymbolSize,eq,abs_mul,abs_of_pos (mul_pos hr ht),chartSymbolSize,mul_add,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc,mul_comm t r,
    mul_div_assoc,abs_mul,abs_of_pos (mul_pos hr ht)]

theorem local_symbol_bound (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {z : Resolved} (F : SurfaceFrame z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 F.parameter.val, ∀ (ξ : ChartDual) (a : RealCovector),
      δ * ‖ξ‖ * ‖covChart a F.index x‖ ≤
        |chartFluxPair (M.dualFlux g a) F.index x ξ| +
          ∑ k, |M.chartWedgePair a k F.index x ξ| := by
  obtain ⟨H,coeff⟩ := M.fluxMatrix_near g F
  let S := Metric.sphere (0:ChartDual) 1
  let U := S ×ˢ S
  let W (t : C2 × SymbolPair) := M.chartSymbolSize g H F.index t.1 t.2.1 t.2.2
  let B (b : ProbeBound) := {t | 1 / probeWeight b < W t}
  have mon : Monotone B := by
    intro a b ab t hh
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (probeWeight_pos a)
      (show probeWeight a ≤ probeWeight b from add_le_add (Nat.cast_le.mpr ab.1) le_rfl)) hh
  have cs : IsCompact S := isCompact_sphere _ _
  have cu : IsCompact U := cs.prod cs
  have loc : ∀ t ∈ ({F.parameter.val} : Set C2) ×ˢ U, ∃ b, B b ∈ 𝓝 t := by
    rintro ⟨x,ξ,η⟩ ⟨hx,hy,hz⟩
    have ex : x = F.parameter.val := hx
    subst x
    have nx : ξ ≠ 0 := by rintro rfl; simp [S] at hy
    have ny : η ≠ 0 := by rintro rfl; simp [S] at hz
    have pos := M.chartSymbolSize_pos h g H F coeff.self_of_nhds nx ny
    obtain ⟨b,hb⟩ := probe_exists 1 _ (fun _ => 0) zero_le_one (fun _ => pos)
    simp [ProbeEstimate,-one_div] at hb
    exact ⟨b,continuousAt_const.eventually_lt (M.chartSymbolSize_cont h g H F (ξ,η)) hb⟩
  obtain ⟨b,hb⟩ := probe_cover (isCompact_singleton.prod cu) B mon loc
  obtain ⟨u,v,hu,_,pu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton cu isOpen_interior hb
  let δ := 1 / probeWeight b
  refine ⟨δ,div_pos zero_lt_one (probeWeight_pos b),?_⟩
  filter_upwards [coeff,hu.mem_nhds (pu (mem_singleton _))] with x eq hx
  intro ξ a
  rw [←eq ξ a]
  let η := covChart a F.index x
  change δ * ‖ξ‖ * ‖η‖ ≤ M.chartSymbolSize g H F.index x ξ η
  have nn : 0 ≤ M.chartSymbolSize g H F.index x ξ η :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  by_cases nx : ξ = 0
  · simpa only [nx,norm_zero,mul_zero,zero_mul] using nn
  by_cases ny : η = 0
  · simpa only [ny,norm_zero,mul_zero] using nn
  have unit (w : ChartDual) (nw : w ≠ 0) : ‖w‖⁻¹ • w ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr nw)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nw)]
  let j := (‖ξ‖⁻¹ • ξ,‖η‖⁻¹ • η)
  have hj : j ∈ U := ⟨unit ξ nx,unit η ny⟩
  have le : δ < M.chartSymbolSize g H F.index x (‖ξ‖⁻¹ • ξ) (‖η‖⁻¹ • η) :=
    show (x,j) ∈ B b from interior_subset (uv (show (x,j) ∈ u ×ˢ v from ⟨hx,sv hj⟩))
  have px := norm_pos_iff.mpr nx
  have py := norm_pos_iff.mpr ny
  rw [M.chartSymbolSize_scale _ _ _ _ _ _ (inv_pos.mpr px) (inv_pos.mpr py),
    ←mul_inv,←div_eq_inv_mul,lt_div_iff₀ (mul_pos px py),←mul_assoc] at le
  exact le.le

end Ricci5.Kummer.Forms.IndependentMarking
