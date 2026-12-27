import Ricci5.KummerCoreArithmetic
import Ricci5.KummerSurfaceInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single continuous radial weight on the compact resolution. Its
restriction to every cap chart is exact, including on the exceptional
curve. Away from the tips it has a positive lower bound independent of a. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric

private def factor (b : Tip) (q : FlatQuotient) : ℝ :=
  (1-Kummer.weight b q)+Kummer.weight b q*denominator b q

def base (q : FlatQuotient) := ∏ b : Tip, factor b q

theorem base_continuous : Continuous base := by
  unfold base factor
  fun_prop

private theorem den_nonneg (b : Tip) (q : FlatQuotient) : 0≤denominator b q := by
  induction q using Quotient.inductionOn with
  | _ t => exact denomAt_nonneg _

private theorem factor_nonneg (b : Tip) (q : FlatQuotient) : 0≤factor b q :=
  add_nonneg (sub_nonneg.mpr (cut_le_one _)) (mul_nonneg (cut_nonneg _) (den_nonneg b q))

theorem base_nonneg (q : FlatQuotient) : 0≤base q := Finset.prod_nonneg fun b _ => factor_nonneg b q

theorem base_pos_regular {q : FlatQuotient} (hq : q∈regular) : 0<base q := by
  apply Finset.prod_pos
  intro b _
  have hd : 0<denominator b q := lt_of_le_of_ne (den_nonneg b q)
    (Ne.symm fun e => hq ⟨b,((denominator_zero_iff b q).mp e).symm⟩)
  by_cases hw : Kummer.weight b q=0
  · simp [factor,hw]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (cut_le_one _))
      (mul_pos (lt_of_le_of_ne (cut_nonneg _) (Ne.symm hw)) hd)

theorem base_near (b : Tip) {q : FlatQuotient} (h : radius b q≤gateRadius) : base q=denominator b q := by
  have hb : q∈tipBall b := (mem_tipBall_iff b q).mpr (h.trans_lt (by core_bound))
  have others (c : Tip) (hne : c≠b) : factor c q=1 := by
    have hw := weight_off_ball (b:=c) (fun hc => disjoint_left.mp (quotient_balls_disjoint hne) hc hb)
    simp [factor,hw]
  rw [base,Finset.prod_eq_single b (fun c _ hne => others c hne) (by simp)]
  have hw : Kummer.weight b q=1 := cut_one h
  simp [factor,hw]

/-- The fourth power of the regularized radius, convenient for all real
weight exponents without a fourth root at the exceptional sphere. -/
def fourth (a : ℝ) (y : Resolved) := a^4+(base (blowdown y))^2

theorem fourth_pos {a : ℝ} (ha : 0<a) (y : Resolved) : 0<fourth a y :=
  add_pos_of_pos_of_nonneg (pow_pos ha _) (sq_nonneg _)

theorem fourth_continuous (a : ℝ) : Continuous (fourth a) :=
  continuous_const.add ((base_continuous.comp continuous_blowdown).pow 2)

theorem fourth_chart (a : ℝ) (b : Tip) (s : Bool) (f : affineDomain) :
    fourth a (chartParam b s f)=a^4+(radiusSq f.val)^2 := by
  rw [fourth,base_near b (param_mem b s f).1.le,(cap_radius_data b s f).2]

theorem fourth_core {a : ℝ} (b : Tip) (s : Bool) (f : affineDomain) (z : C2)
    (hf : f.val=CapScale.dilate a z) :
    fourth a (chartParam b s f)=a^4*(1+fibreSquare z) := by
  rw [fourth_chart,hf,CapScale.dilate_radius,show fibreSquare z=(radiusSq z)^2 from (radiusSq_square z).symm]
  ring

theorem fourth_shell {a r : ℝ} (hr : 0<r) (b : Tip) (s : Bool) (f : affineDomain)
    (z : C2) (hl : lead s (r • z)≠0) (hf : f.val=encodeFlat s (r • z)) :
    fourth a (chartParam b s f)=r^4*((a/r)^4+(flatNorm z)^2) := by
  rw [fourth_chart,hf,(encode_pullbacks s hl).1,Annular.flatNorm_scale]
  field_simp [hr.ne']

/-- The closure of the exterior of a fixed positive collection of cores
misses all tips. It is used for uniform estimates in flat windows. -/
def outer (S : ℝ) : Set FlatQuotient := (⋃ b : Tip, {q | radius b q<gateRadius/2 ∧ denominator b q<2*S})ᶜ

private theorem outer_closed (S : ℝ) : IsClosed (outer S) :=
  (isOpen_iUnion (fun b => (isOpen_lt (continuous_radius b) continuous_const).inter
    (isOpen_lt (continuous_denominator b) continuous_const))).isClosed_compl

theorem exterior_in_outer {y : Resolved} {S : ℝ} (hy : y∈exterior S) : blowdown y∈outer S := by
  rintro h
  obtain ⟨b,hb⟩ := mem_iUnion.mp h
  exact hy b ⟨hb.1.le,hb.2.le⟩

private theorem outer_regular {S : ℝ} (hS : 0<S) {q : FlatQuotient} (hq : q∈outer S) : q∈regular := by
  rintro ⟨b,rfl⟩
  apply hq (mem_iUnion.mpr ⟨b,?_⟩)
  change radius b (tipPoint b)<_ ∧ denominator b (tipPoint b)<_
  rw [radius_tip,(denominator_zero_iff _ _).mpr rfl]
  exact ⟨by core_bound,by linarith⟩

theorem outer_fourth_bounds {S : ℝ} (hS : 0<S) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ {a : ℝ}, 0≤a → a≤1 → ∀ y : Resolved,
      y∈exterior S → l≤fourth a y ∧ fourth a y≤u := by
  let K:=outer S
  rcases K.eq_empty_or_nonempty with he|hn
  · refine ⟨1,1,one_pos,one_pos,?_⟩
    intro a ha ha₁ y hy
    have hz : blowdown y∈K := exterior_in_outer hy
    rw [he] at hz
    exact hz.elim
  have hk : IsCompact K := (outer_closed S).isCompact
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hn base_continuous.continuousOn
  obtain ⟨q,hq,hmax⟩ := hk.exists_isMaxOn hn base_continuous.continuousOn
  have hl := base_pos_regular (outer_regular hS hp)
  refine ⟨(base p)^2,1+(base q)^2,sq_pos_of_pos hl,by positivity,?_⟩
  intro a ha ha₁ y hy
  have hz : blowdown y∈K := exterior_in_outer hy
  have H₁ := (isMinOn_iff.mp hmin) _ hz
  have H₂ := (isMaxOn_iff.mp hmax) _ hz
  have le₁ := mul_self_le_mul_self hl.le H₁
  have le₂ := mul_self_le_mul_self (base_nonneg _) H₂
  have ap : a^4≤1 := pow_le_one₀ ha ha₁
  unfold fourth
  constructor <;> nlinarith [pow_nonneg ha 4]

end Ricci5.Kummer.FibreWeight
