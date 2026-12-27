import Ricci5.KummerAnnularChartRows
import Ricci5.EguchiHansonCoreInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Lift an actual regular Kummer point to a flat shell, choosing a chart
whose leading coordinate stays nonzero on a uniformly sized cube. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Schauder

private theorem lead_smul (s : Bool) (r : ℝ) (z : C2) : lead s (r • z)=r • lead s z := by cases s <;> rfl

private theorem other_smul (s : Bool) (r : ℝ) (z : C2) : other s (r • z)=r • other s z := by cases s <;> rfl

theorem lead_cubes : ∃ d : ℝ, 0<d ∧ ∀ (s : Bool) (z : C2), 1/2≤‖lead s z‖ →
    ∀ x∈closedBall (0:E) d, lead s (location z x)≠0 := by
  have get (s : Bool) : ∃ d : ℝ, 0<d ∧ ∀ x∈closedBall (0:E) d, ‖lead s (location 0 x)‖<1/2 := by
    have hl : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
    have hc : Continuous (fun x => ‖lead s (location 0 x)‖) := (hl.comp (location_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous).norm
    have hz : ‖lead s (location 0 0)‖<1/2 := by rw [location_zero]; cases s <;> norm_num [lead]
    exact Metric.nhds_basis_closedBall.mem_iff.mp (hc.continuousAt.eventually_lt continuousAt_const hz)
  obtain ⟨d₀,h₀,H₀⟩ := get false
  obtain ⟨d₁,h₁,H₁⟩ := get true
  refine ⟨min d₀ d₁,lt_min h₀ h₁,?_⟩
  intro s z hz x hx he
  have he' : lead s z+lead s (location 0 x)=0 := by
    cases s <;> simpa [lead,location,atPoint] using he
  have e : lead s z= -lead s (location 0 x) := eq_neg_of_add_eq_zero_left he'
  have small : ‖lead s (location 0 x)‖<1/2 := by
    cases s
    · exact H₀ _ (closedBall_subset_closedBall (min_le_left _ _) hx)
    · exact H₁ _ (closedBall_subset_closedBall (min_le_right _ _) hx)
  rw [e,norm_neg] at hz
  exact (not_lt_of_ge hz) small

private theorem norm_pair (s : Bool) (z : C2) : ‖lead s z‖^2+‖other s z‖^2=flatNorm z := by
  cases s <;> simp [lead,other,flatNorm,Complex.normSq_eq_norm_sq,add_comm]

theorem regular_lift (b : Tip) (y : Resolved) (hr : radius b (blowdown y)<gateRadius)
    (hd : denominator b (blowdown y)<coreRadius^2) (pos : 0<denominator b (blowdown y)) :
    let r:=Real.sqrt (denominator b (blowdown y))
    ∃ (s : Bool) (z : C2), y∈chartSet b s ∧ encodeFlat s (r • z)=coordinates b s y ∧
      flatNorm z=1 ∧ 1/2≤‖lead s z‖ := by
  let den:=denominator b (blowdown y)
  let r:=Real.sqrt den
  have hp : 0<r := Real.sqrt_pos.mpr pos
  have hsq : r^2=den := Real.sq_sqrt pos.le
  obtain ⟨s,p,hy,hpcoord,hs,_,_⟩ := CenteredCap.core_representative (a:=1) (L:=den)
    (by norm_num) b y hr hd (by simp [den])
  let f:=affineChart b s ⟨y,hy⟩
  have fy : chartParam b s f=y := congrArg Subtype.val ((affineChart b s).left_inv ⟨y,hy⟩)
  have pf : p=f.val := by
    rw [←coordinates_param b s f,fy]
    simpa [CapHodgeScale.linear_apply,CapScale.dilate] using hpcoord
  have d : den=radiusSq f.val := by simpa [fy,den] using (cap_radius_data b s f).2
  have hk : f.val.2≠0 := by
    intro e
    have hn : den=0 := by simpa [radiusSq,e] using d
    exact pos.ne' hn
  let u:=capLift s f.val.2 f.val
  let z:=r⁻¹ • u
  have rz : r • z=u := by simp [z,smul_smul,hp.ne']
  have hu : flatNorm u=den := (Forms.lift_norm s hk hk).trans d.symm
  have hz : flatNorm z=1 := by rw [show flatNorm z=_ from flatNorm_scale r⁻¹ u,hu,←hsq]; field_simp [hp.ne']
  have compare : ‖other s u‖≤‖lead s u‖ := by
    have prod : other s u=f.val.1*lead s u := by cases s <;> rfl
    rw [prod,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pf ▸ hs)
  have cmp : ‖other s z‖≤‖lead s z‖ := by
    simp only [z,other_smul,lead_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left compare (norm_nonneg _)
  have sum := (norm_pair s z).trans hz
  refine ⟨s,z,hy,?_,hz,?_⟩
  · change encodeFlat s (r • z)=f.val
    rw [rz]; exact encode_capLift_center s hk
  · have hh := mul_self_le_mul_self (norm_nonneg _) cmp
    nlinarith [norm_nonneg (lead s z)]

def shellEnergy (a S r : ℝ) (z v : C2) :=
  flatEnergy (momentumN ((a/r)^4) (r^2/S) (flatNorm z)) (densityN ((a/r)^4) (r^2/S) (flatNorm z)) z v

theorem energy_scale (P : BackgroundScale) {r : ℝ} (hr : 0<r) (z v : C2) :
    Forms.coneEnergy P (r • z) v=shellEnergy P.a P.S r z v := by
  have ha : area (r • z) v=(r:ℂ)*area z v := by simp [area,Complex.real_smul]; ring
  have hl : radialLinear (r • z) v=(r:ℂ)*radialLinear z v := by
    simp [radialLinear,Complex.real_smul,star_mul']; ring
  obtain ⟨hq,hd⟩ := rescale hr P.hS P.a (flatNorm z)
  simp only [Forms.coneEnergy,shellEnergy,flatEnergy,flatNorm_scale,hq,hd,ha,hl,Complex.normSq_mul,
    Complex.normSq_ofReal]
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev]
  field_simp [hr.ne']

theorem kummer_energy (P : BackgroundScale) (b : Tip) (s : Bool) {r : ℝ} (hr : 0<r) {z : C2}
    (hn : lead s z≠0) (hd : r^2*flatNorm z<coreRadius^2) :
    ∃ f : affineDomain, f.val=encodeFlat s (r • z) ∧
      ∀ v : C2, P.energy (chartParam b s f) (((ChartIndex.cap b s).atParam f).components.symm
        (fderiv ℂ (encodeFlat s) (r • z) v))=shellEnergy P.a P.S r z v := by
  have hlead : lead s (r • z)≠0 := by rw [lead_smul]; exact smul_ne_zero hr.ne' hn
  have dom : encodeFlat s (r • z)∈affineDomain := by
    change radiusSq (encodeFlat s (r • z))<coreRadius^2
    rwa [(encode_pullbacks s hlead).1,flatNorm_scale]
  let f : affineDomain := ⟨_,dom⟩
  refine ⟨f,rfl,?_⟩
  intro v
  have h := P.energy_in_frame ((ChartIndex.cap b s).atParam f) (mem_univ _)
    (((ChartIndex.cap b s).atParam f).components.symm (fderiv ℂ (encodeFlat s) (r • z) v))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans ((Forms.encode_energy P s hlead v).trans (energy_scale P hr z v))

end Ricci5.Kummer.Annular
