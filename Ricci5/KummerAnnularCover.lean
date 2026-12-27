import Ricci5.KummerCoreArithmetic
import Ricci5.KummerAnnularInterior
import Ricci5.KummerAnnularLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local estimates on actual Kummer neighborhoods, from the exceptional
sphere across the transition. The inner estimate uses affine resolution
charts and the outer estimate a punctured flat cover. -/
noncomputable section
open Set Metric Topology Filter
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Schauder

def InCore (P : BackgroundScale) (b : Tip) (y : Resolved) (α L d C : ℝ) : Prop :=
  ∃ (s : Bool) (z : C2), y∈chartSet b s ∧ CapHodgeScale.linear P.a z=coordinates b s y ∧
    ‖z.1‖≤1 ∧ radiusSq z≤L ∧ CenteredCap.InteriorAt α d C P.a P.ha z ∧ ∀ x∈closedBall (0:E) d,
      ∃ f : affineDomain, f.val=CapHodgeScale.linear P.a (CenteredCap.location z x) ∧
        ∀ v : C2, P.energy (chartParam b s f)
          (((ChartIndex.cap b s).atParam f).components.symm (CapHodgeScale.linear P.a v))=
          P.a^2*CapScale.unitEnergy (CenteredCap.location z x) v

def OnShell (P : BackgroundScale) (b : Tip) (y : Resolved) (α d C : ℝ) : Prop :=
  let r:=Real.sqrt (denominator b (blowdown y))
  ∃ (s : Bool) (z : C2), y∈chartSet b s ∧ encodeFlat s (r • z)=coordinates b s y ∧
    flatNorm z=1 ∧ InteriorAt α d C P.a P.S r z ∧ ∀ x∈closedBall (0:E) d,
      lead s (location z x)≠0 ∧ ∃ f : affineDomain, f.val=encodeFlat s (r • location z x) ∧
        ∀ v : C2, P.energy (chartParam b s f) (((ChartIndex.cap b s).atParam f).components.symm
          (fderiv ℂ (encodeFlat s) (r • location z x) v))=shellEnergy P.a P.S r (location z x) v

theorem shell_cover {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ τ d C : ℝ, 0<τ ∧ 0<d ∧ 0<C ∧ ∀ (P : BackgroundScale) (b : Tip) (y : Resolved),
      radius b (blowdown y)<gateRadius → denominator b (blowdown y)<coreRadius^2/4 →
      0<denominator b (blowdown y) → (P.a/Real.sqrt (denominator b (blowdown y)))^4≤τ →
      OnShell P b y α d C := by
  obtain ⟨τ,h,C,hτ,hh,hC,cubes,H⟩ := relative_interior hα hα'
  obtain ⟨d,hd,dom⟩ := lead_cubes
  refine ⟨τ,min h d,C,hτ,lt_min hh hd,hC,?_⟩
  intro P b y hr hden pos hrel
  let r:=Real.sqrt (denominator b (blowdown y))
  have hp : 0<r := Real.sqrt_pos.mpr pos
  have hsq : r^2=denominator b (blowdown y) := Real.sq_sqrt pos.le
  obtain ⟨s,z,hy,hz,unit,hl⟩ := regular_lift b y hr (hden.trans (by core_bound)) pos
  have hk : z∈centers := by change 1/2≤flatNorm z ∧ flatNorm z≤2; rw [unit]; norm_num
  refine ⟨s,z,hy,hz,unit,?_,?_⟩
  · intro Ω w h₁ U J h₁p hfit
    exact H hp P.hS hrel z hk Ω w h₁p (hfit.trans (min_le_left _ _))
  · intro x hx
    have hn := dom s z hl x (closedBall_subset_closedBall (min_le_right _ _) hx)
    have bound := (cubes z hk x (closedBall_subset_closedBall (min_le_left _ _) hx)).2
    have hg : r^2*flatNorm (location z x)<coreRadius^2 := by
      have e := mul_lt_mul_of_pos_left bound (sq_pos_of_pos hp)
      rw [hsq] at e ⊢
      exact e.trans ((lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mp hden)
    exact ⟨hn,kummer_energy P b s hp hn hg⟩

private theorem relative_small {a r τ : ℝ} (hr : 0<r) (hτ : 0<τ)
    (h : a^2*(1+τ⁻¹)≤r^2) : (a/r)^4≤τ := by
  let L:=1+τ⁻¹
  have hl : 1≤L := le_add_of_nonneg_right (inv_nonneg.mpr hτ.le)
  have hp : 0≤L := zero_le_one.trans hl
  have h₁ : 1≤τ*L := by dsimp [L]; rw [mul_add,mul_inv_cancel₀ hτ.ne']; linarith
  have h₂ : 1≤τ*L^2 := h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hp (sub_nonneg.mpr hl)]) hτ.le)
  have hs := mul_self_le_mul_self (mul_nonneg (sq_nonneg a) hp) h
  have hs' : a^4*L^2≤r^4 := by nlinarith only [hs]
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hr _)).mpr
  calc
    a^4≤a^4*(τ*L^2) := le_mul_of_one_le_right (by positivity) h₂
    _ = τ*(a^4*L^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' hτ.le

/-- A local chart and its verified estimate for every point in the indicated
Kummer neighborhood. All six constants are chosen before the scale and tip. -/
theorem core_or_shell {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ L B d₁ C₁ d₂ C₂ : ℝ, 0<L ∧ 0<B ∧ 0<d₁ ∧ 0<C₁ ∧ 0<d₂ ∧ 0<C₂ ∧
      ∀ (P : BackgroundScale), P.a^2*B<min P.S (coreRadius^2) → ∀ (b : Tip) (y : Resolved),
      radius b (blowdown y)<gateRadius → denominator b (blowdown y)<coreRadius^2/4 →
      InCore P b y α L d₁ C₁ ∨ OnShell P b y α d₂ C₂ := by
  obtain ⟨τ,d₂,C₂,hτ,hd₂,hC₂,shell⟩ := shell_cover hα hα'
  let L:=1+τ⁻¹
  have hL : 0<L := add_pos zero_lt_one (inv_pos.mpr hτ)
  obtain ⟨d₁,C₁,B,hd₁,hC₁,hB,core⟩ := CenteredCap.kummer_core_interior L hα hα'
  refine ⟨L,B,d₁,C₁,d₂,C₂,hL,hB,hd₁,hC₁,hd₂,hC₂,?_⟩
  intro P small b y hr hd
  by_cases inner : denominator b (blowdown y)≤P.a^2*L
  · exact Or.inl (core P b y hr (hd.trans (by core_bound)) inner small)
  · have outer := lt_of_not_ge inner
    have pos := (mul_pos (sq_pos_of_pos P.ha) hL).trans outer
    apply Or.inr (shell P b y hr hd pos ?_)
    apply relative_small (Real.sqrt_pos.mpr pos) hτ
    rw [Real.sq_sqrt pos.le]
    exact outer.le

theorem small_family_cover {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ ε L d₁ C₁ d₂ C₂ : ℝ, 0<ε ∧ 0<L ∧ 0<d₁ ∧ 0<C₁ ∧ 0<d₂ ∧ 0<C₂ ∧
      ∀ R∈Ioo (0:ℝ) ε, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧
        ∀ (b : Tip) (y : Resolved), radius b (blowdown y)<gateRadius →
          denominator b (blowdown y)<coreRadius^2/4 → InCore P b y α L d₁ C₁ ∨ OnShell P b y α d₂ C₂ := by
  obtain ⟨L,B,d₁,C₁,d₂,C₂,hL,_,hd₁,hC₁,hd₂,hC₂,H⟩ := core_or_shell hα hα'
  obtain ⟨ε,hε,scales⟩ := small_background_scales
  have c₁ : Continuous (fun R : ℝ => R^14*B) := by fun_prop
  have c₂ : Continuous (fun R : ℝ => R^16*B) := by fun_prop
  have e₁ : ∀ᶠ R:ℝ in 𝓝 0, R^14*B<1 := c₁.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have e₂ : ∀ᶠ R:ℝ in 𝓝 0, R^16*B<coreRadius^2 := c₂.continuousAt.eventually_lt continuousAt_const (by core_bound)
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp (e₁.and e₂)
  refine ⟨min ε η,L,d₁,C₁,d₂,C₂,lt_min hε hη,hL,hd₁,hC₁,hd₂,hC₂,?_⟩
  intro R hR
  obtain ⟨P,ha,hS⟩ := scales R ⟨hR.1,hR.2.trans_le (min_le_left _ _)⟩
  have hm := hη' (show R∈ball (0:ℝ) η by simpa [Real.dist_eq,abs_of_pos hR.1] using hR.2.trans_le (min_le_right _ _))
  refine ⟨P,ha,hS,H P ?_⟩
  rw [ha,hS]
  apply lt_min
  · calc (R^8)^2*B = (R^14*B)*R^2 := by ring
         _ < 1*R^2 := mul_lt_mul_of_pos_right hm.1 (sq_pos_of_pos hR.1)
         _ = _ := one_mul _
  · simpa only [←pow_mul] using hm.2

theorem transition_coefficients :
    ∃ t₀ d M : ℝ, 0<t₀ ∧ 0<d ∧ 0≤M ∧ ∀ {R h α : ℝ}, 0<R → R^28≤t₀ →
      0<α → α≤1 → 0<h → h≤d → ∀ z∈centers,
      CoefficientBounds (coefficients (R^8) (R^2) R z) 0 h α (R^28*M) := by
  obtain ⟨t₀,d,M,ht,hd,hM,_,H⟩ := shell_coefficients
  refine ⟨t₀,d,M,ht,hd,hM,?_⟩
  intro R h α hR hsmall hα hα' hh hfit z hz
  have e : (R^8/R)^4=R^28 := by field_simp [hR.ne']
  rw [←e]
  exact H (a:=R^8) (S:=R^2) (r:=R) hR (sq_pos_of_pos hR) (by rwa [e]) hα hα' hh hfit z hz

end Ricci5.Kummer.Annular
