import Ricci5.KummerCoreArithmetic
import Ricci5.KummerAnnularCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Across the whole compact Kummer surface the remaining points lie in
genuine flat torus windows of a common positive coordinate radius. -/
noncomputable section
open Set Metric Topology Filter
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Schauder

def nearTips : Set FlatQuotient := ⋃ b : Tip,
  {p | radius b p<gateRadius ∧ denominator b p<coreRadius^2/4}

private theorem nearTips_open : IsOpen nearTips := isOpen_iUnion (fun b =>
  (isOpen_lt (continuous_radius b) continuous_const).inter (isOpen_lt (continuous_denominator b) continuous_const))

def flatBase (S : ℝ) : Set FlatQuotient := ⋂ b : Tip,
  ({p | radius b p≤gateRadius/2 ∧ denominator b p≤2*S}:Set FlatQuotient)ᶜ

private theorem flatBase_open (S : ℝ) : IsOpen (flatBase S) := isOpen_iInter_of_finite (fun b =>
  ((isClosed_le (continuous_radius b) continuous_const).inter (isClosed_le (continuous_denominator b) continuous_const)).isOpen_compl)

private def buffer : ℝ := coreRadius^2/32

private theorem outside_flat {q : FlatQuotient} (hq : q∉nearTips) : q∈flatBase buffer := by
  apply mem_iInter.mpr
  intro b hb
  apply hq (mem_iUnion.mpr ⟨b,?_⟩)
  exact ⟨hb.1.trans_lt (by core_bound),hb.2.trans_lt (by unfold buffer; core_bound)⟩

private theorem exterior_of_flat {S : ℝ} (hS : S≤buffer) {y : Resolved} (h : blowdown y∈flatBase buffer) :
    y∈exterior S := by
  intro b hb
  exact (mem_iInter.mp h b) ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left hS (by norm_num))⟩

private theorem regular_outside {q : FlatQuotient} (h : q∉nearTips) : q∈regular := by
  rintro ⟨b,rfl⟩
  exact h (mem_iUnion.mpr ⟨b,by
    change radius b (tipPoint b)<_ ∧ denominator b (tipPoint b)<_
    rw [radius_tip,(denominator_zero_iff _ _).mpr rfl]
    core_bound⟩)

private theorem wrap_origin : wrap (0:E)=0 := wrap_origin_eq

private theorem regular_cubes :
    ∃ d : ℝ, 0<d ∧ ∀ t : Torus, quotientPoint t∉nearTips → ∀ x∈closedBall (0:E) d,
      ‖toBasis x‖<regularRadius t ∧ quotientPoint (t+wrap x)∈flatBase buffer := by
  let K : Set Torus := quotientPoint ⁻¹' nearTipsᶜ
  have qc : Continuous quotientPoint := continuous_quotient_mk'
  have hk : IsCompact K := (nearTips_open.isClosed_compl.preimage qc).isCompact
  let O : Set (Torus × E) := {u | ‖toBasis u.2‖<regularRadius u.1 ∧ quotientPoint (u.1+wrap u.2)∈flatBase buffer}
  have hr : Continuous regularRadius := continuous_const.min ((continuous_id.dist continuous_neg).div_const _)
  have ho : IsOpen O := (isOpen_lt (toBasis.continuous.comp continuous_snd).norm (hr.comp continuous_fst)).inter
    ((flatBase_open buffer).preimage (qc.comp (continuous_fst.add (continuous_wrap.comp continuous_snd))))
  have sub : K ×ˢ ({0}:Set E)⊆O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : x=0 := hx
    change ‖toBasis (0:E)‖<regularRadius t ∧ quotientPoint (t+wrap 0)∈flatBase buffer
    rw [map_zero,norm_zero,wrap_origin,add_zero]
    exact ⟨radius_pos_of_regular (regular_outside ht),outside_flat ht⟩
  obtain ⟨U,V,_,hv,hU,hV,H⟩ := generalized_tube_lemma hk isCompact_singleton ho sub
  obtain ⟨d,hd,hfit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hV (mem_singleton 0)))
  exact ⟨d,hd,fun t ht x hx => H (a:=(t,x)) ⟨hU ht,hfit hx⟩⟩

def FlatInterior (α d C : ℝ) : Prop := ∀ (O : Set E) (u : I → E → ℝ) {h U J : ℝ},
  0<h → h≤d → 0≤U → 0≤J → IsOpen O → closedBall (0:E) h⊆O → (∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) →
  (∀ j x, x∈closedBall (0:E) h → |u j x|≤U) → (∀ k, HolderOn (coordinateRows u k) (closedBall 0 h) α J) →
  ∀ j i, ScaledBounds (chartGrad u j i) (closedBall 0 (h/2)) h α (C*(U+h^(1+α)*J))

private theorem flat_estimate {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℝ, FlatInterior α d C := by
  obtain ⟨ε,C,hε,hC,H⟩ := variable_interior hα hα'
  refine ⟨C,hC,?_⟩
  intro d O u h U J hh _ hU hJ ho inc reg hu hj
  let zero : Coefficients := fun _ _ _ _ => 0
  apply H O 0 zero u hh hU hJ ho inc reg _ hu
  · intro k x hx y hy
    simpa [zero,chartVariableRows,chartError] using hj k x hx y hy
  · intro k j i
    exact ⟨fun _ _ => by simpa [zero] using hε.le,fun x _ y _ => by
      simpa [zero] using mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg (x-y)) α)⟩

def InWindow (P : BackgroundScale) (y : Resolved) (α d C : ℝ) : Prop :=
  FlatInterior α d C ∧ ∃ (t : Torus) (p : windowDomain t), p.val=0 ∧ windowParam t p=y ∧
    ∀ x∈closedBall (0:E) d, ∃ f : windowDomain t, f.val=complexCoordinates x ∧ windowParam t f∈exterior P.S ∧
      ∀ v : E, P.energy (windowParam t f) (((ChartIndex.window t).atParam f).components.symm
        (complexCoordinates v))=∑ i, (v i)^2

theorem exterior_windows {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ (P : BackgroundScale), P.S≤coreRadius^2/32 → ∀ y : Resolved,
      blowdown y∉nearTips → InWindow P y α d C := by
  obtain ⟨d,hd,window⟩ := regular_cubes
  obtain ⟨C,hC,est⟩ := flat_estimate hα hα'
  refine ⟨d,C,hd,hC,?_⟩
  intro P hS y hy
  obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
  have hrep : quotientPoint t=blowdown y := ht
  have hreg : quotientPoint t∈regular := hrep.symm ▸ regular_outside hy
  let p : windowDomain t := ⟨(0,0),window_origin hreg⟩
  have bw (x : E) : baseWindow t (complexCoordinates x)=quotientPoint (t+wrap x) :=
    congrArg (fun u => quotientPoint (t+wrap u)) (complexCoordinates.left_inv x)
  have fy : windowParam t p=y := by
    change lift Hopf.north (baseWindow t (0,0))=y
    have eqn : baseWindow t (0,0)=blowdown y := by
      change baseWindow t (complexCoordinates 0)=_
      rw [bw,wrap_origin,add_zero,hrep]
    rw [eqn,lift_regular_inverse _ (regular_outside hy)]
  refine ⟨est d,t,p,rfl,fy,?_⟩
  intro x hx
  obtain ⟨small,flat⟩ := window t (hrep ▸ hy) x hx
  have dom : complexCoordinates x∈windowDomain t := by
    change ‖toBasis (complexCoordinates.symm (complexCoordinates x))‖<regularRadius t
    simpa using small
  let f : windowDomain t := ⟨_,dom⟩
  have hb : blowdown (windowParam t f)=baseWindow t (complexCoordinates x) := rfl
  have ex := exterior_of_flat (S:=P.S) (y:=windowParam t f) hS (by rwa [hb,bw])
  refine ⟨f,rfl,ex,?_⟩
  intro v
  have e := P.energy_in_frame ((ChartIndex.window t).atParam f) ex
    (((ChartIndex.window t).atParam f).components.symm (complexCoordinates v))
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  apply e.trans
  change flatNorm (Hopf.first v,Hopf.second v)=_
  simp [flatNorm,Hopf.first,Hopf.second,Complex.normSq_apply,Fin.sum_univ_four]
  ring

/-- Uniform local first derivative estimates for a covering of the entire
resolved Kummer surface for the designated family. -/
theorem kummer_surface_interior {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ ε L d₁ C₁ d₂ C₂ d₃ C₃ : ℝ, 0<ε ∧ 0<L ∧ 0<d₁ ∧ 0<C₁ ∧ 0<d₂ ∧ 0<C₂ ∧ 0<d₃ ∧ 0<C₃ ∧
      ∀ R∈Ioo (0:ℝ) ε, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧ ∀ y : Resolved,
        (∃ b : Tip, InCore P b y α L d₁ C₁) ∨ (∃ b : Tip, OnShell P b y α d₂ C₂) ∨ InWindow P y α d₃ C₃ := by
  obtain ⟨ε,L,d₁,C₁,d₂,C₂,hε,hL,hd₁,hC₁,hd₂,hC₂,H⟩ := small_family_cover hα hα'
  obtain ⟨d₃,C₃,hd₃,hC₃,W⟩ := exterior_windows hα hα'
  refine ⟨min ε (coreRadius/8),L,d₁,C₁,d₂,C₂,d₃,C₃,lt_min hε (by core_bound),
    hL,hd₁,hC₁,hd₂,hC₂,hd₃,hC₃,?_⟩
  intro R hR
  obtain ⟨P,ha,hS,J⟩ := H R ⟨hR.1,hR.2.trans_le (min_le_left _ _)⟩
  refine ⟨P,ha,hS,?_⟩
  intro y
  by_cases near : blowdown y∈nearTips
  · obtain ⟨b,hb⟩ := mem_iUnion.mp near
    obtain core | shell := J b y hb.1 hb.2
    · exact Or.inl ⟨b,core⟩
    · exact Or.inr (Or.inl ⟨b,shell⟩)
  · apply Or.inr (Or.inr (W P ?_ y near))
    rw [hS]
    have h := hR.2.trans_le (min_le_right _ _)
    norm_num [coreRadius] at h ⊢
    nlinarith [mul_self_le_mul_self hR.1.le h.le]

end Ricci5.Kummer.Annular
