import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShellGradientRows
import Ricci5.KummerUniformHodgeSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform first- and second-derivative estimates for a scalar potential on
the actual compact resolution. The data use only values of its scalar
Monge--Ampère linearization on the three geometric types of coordinate cubes. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Annular ChartCompactness Wirtinger

/-- A scalar is multiplied by the two spatial dilations and by the
normalization of the one-form. Exterior windows use ordinary coordinates. -/
def scalarRowFactor (P : BackgroundScale) (δ : ℝ) : LocalPatch → ℝ
  | .core .. => P.a^2*multiplier P.a δ
  | .shell _ _ r _ => r^2*multiplier r δ
  | .window _ => 1

private theorem coordinate_unique {P : BackgroundScale} {x : E} {v w : Resolved} {c : LocalPatch}
    (hv : AtCoordinate P v x c) (hw : AtCoordinate P w x c) : v=w := by
  cases c <;> obtain ⟨f,rfl,hf⟩ := hv <;> obtain ⟨g,rfl,hg⟩ := hw
  all_goals
    have e : f=g := Subtype.ext (hf.symm.trans hg)
    rw [e]

private theorem core_coord {P : BackgroundScale} {b : Tip} {s : Bool} {p : C2} {x : E} {v : Resolved}
    (hv : v∈chartSet b s) (hp : coordinates b s v=CapHodgeScale.linear P.a (CenteredCap.location p x)) :
    AtCoordinate P v x (.core b s p) := by
  let q := (affineChart b s) ⟨v,hv⟩
  refine ⟨q,?_,hp.symm⟩
  exact congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨v,hv⟩)

theorem scalar_row_sample (P : BackgroundScale) (δ : ℝ) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {c : LocalPatch} {h : ℝ} (ok : Admissible P h c)
    {x : E} (hx : x∈closedBall (0:E) h) :
    ∃ v : Resolved, AtCoordinate P v x c ∧ ∀ k,
      c.rows P δ (scalarGradient P (fun z => (f z:ℂ))) k x=
        scalarRowFactor P δ c*(if k=0 then 2*Forms.mongeLinear P f v else 0) := by
  cases c with
  | core b s p =>
    have hp : radiusSq (CapHodgeScale.linear P.a (CenteredCap.location p x))≤P.S := by
      rw [CapHodgeScale.linear_apply,CapScale.dilate_radius]
      exact ok.2.2 x hx
    obtain ⟨v,hv,coord,_⟩ := core_scaled_gradient_rows P δ hf b s p x hp 0
    have atv := core_coord hv coord
    refine ⟨v,atv,?_⟩
    intro k
    obtain ⟨y,hy,cy,he⟩ := core_scaled_gradient_rows P δ hf b s p x hp k
    rwa [coordinate_unique (core_coord hy cy) atv] at he
  | shell b s r z =>
    obtain ⟨leadBound,radBound,_⟩ := ok.2.2.2 x hx
    have hl₀ : lead s (location z x)≠0 := norm_pos_iff.mp (P.ha.trans_le leadBound)
    have hl : lead s (r • location z x)≠0 := by
      have e : lead s (r • location z x)=r • lead s (location z x) := by cases s <;> rfl
      rw [e]; exact smul_ne_zero (P.ha.trans_le ok.1).ne' hl₀
    have dom : encodeFlat s (r • location z x)∈affineDomain := by
      change radiusSq _<coreRadius^2
      rw [(encode_pullbacks s hl).1,flatNorm_scale]
      exact radBound.trans_lt (by core_bound)
    let q : affineDomain := ⟨_,dom⟩
    exact ⟨chartParam b s q,⟨q,rfl,rfl⟩,fun k => shell_scaled_gradient_rows P δ hf b s r z x hl q rfl k⟩
  | window t =>
    obtain ⟨q,coord,active⟩ := ok x hx
    refine ⟨windowParam t q,⟨q,rfl,coord.symm⟩,fun k => ?_⟩
    simpa only [scalarRowFactor,one_mul] using window_scaled_gradient_rows P δ hf t x q coord active k

/-- Weighted supremum and Hölder bounds for a real source sampled at actual
surface points. This definition has no reference to the potential or its jets. -/
def ScalarForcingBound (P : BackgroundScale) (δ α : ℝ) (g : Resolved → ℝ) (B : ℝ) : Prop :=
  ∀ c h, 0<h → h≤1 → Admissible P h c →
    (∀ x∈closedBall (0:E) h, ∀ y, AtCoordinate P y x c →
      |scalarRowFactor P δ c*(2*g y)|≤B/rowWeight δ h c) ∧
    (∀ x∈closedBall (0:E) h, ∀ x'∈closedBall (0:E) h, ∀ y y',
      AtCoordinate P y x c → AtCoordinate P y' x' c →
      |scalarRowFactor P δ c*(2*g y)-scalarRowFactor P δ c*(2*g y')|≤
        (B/(rowWeight δ h c*h^α))*‖x-x'‖^α)

theorem gradient_forcing_iff (P : BackgroundScale) (δ α : ℝ) {B : ℝ} (hB : 0≤B) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) :
    ForcingBound P δ α (physicalForcing P δ (scalarGradient P (fun z => (f z:ℂ)))) B ↔
    ScalarForcingBound P δ α (Forms.mongeLinear P f) B := by
  constructor
  · intro H c h hh small ok
    obtain ⟨value,holder⟩ := H c h hh small ok 0
    have eqn (x) (hx : x∈closedBall (0:E) h) (y) (hc : AtCoordinate P y x c) :
        physicalForcing P δ (scalarGradient P (fun z => (f z:ℂ))) c 0 x=
          scalarRowFactor P δ c*(2*Forms.mongeLinear P f y) := by
      obtain ⟨v,hv,e⟩ := scalar_row_sample P δ hf ok hx
      simpa only [physicalForcing,coordinate_unique hv hc,eq_self,ite_true] using e 0
    exact ⟨fun x hx y hy => eqn x hx y hy ▸ value x hx,fun x hx x' hx' y y' hy hy' => by
      simpa only [eqn x hx y hy,eqn x' hx' y' hy'] using holder x hx x' hx'⟩
  · intro H c h hh small ok k
    obtain ⟨value,holder⟩ := H c h hh small ok
    have wn := (rowWeight_pos δ hh c).le
    have cst := div_nonneg hB (mul_nonneg wn (Real.rpow_nonneg hh.le α))
    constructor
    · intro x hx
      obtain ⟨y,hy,e⟩ := scalar_row_sample P δ hf ok hx
      unfold physicalForcing
      rw [e k]
      split_ifs <;> first | exact value x hx y hy | simpa using div_nonneg hB wn
    · intro x hx x' hx'
      obtain ⟨y,hy,e⟩ := scalar_row_sample P δ hf ok hx
      obtain ⟨y',hy',e'⟩ := scalar_row_sample P δ hf ok hx'
      unfold physicalForcing
      rw [e k,e' k]
      by_cases hk : k=0
      · simpa only [if_pos hk] using holder x hx x' hx' y y' hy hy'
      · simpa only [if_neg hk,mul_zero,sub_self,abs_zero] using
          (mul_nonneg cst (Real.rpow_nonneg (norm_nonneg (x-x')) α))

/-- The same constants work as the Kummer neck shrinks. The only input
on the right is the scalar source measured in the physical charts. -/
theorem uniform_scalar_schauder {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε d C₀ C₁ : ℝ, 0<ε ∧ 0<d ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ), d≤h ∧ h≤1 ∧ Admissible P h c ∧
      (∃ x∈closedBall (0:E) (h/4), AtCoordinate P y x c) ∧ ∀ {f : Resolved → ℝ},
      ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f → ∀ {B : ℝ}, 0≤B →
      ScalarForcingBound P δ α (Forms.mongeLinear P f) B →
        let u := scalarGradient P (fun z => (f z:ℂ))
        (∀ z : Resolved, Real.sqrt (mass P δ u z)≤C₀*B) ∧ GradientBound P δ α u c h (C₁*B) := by
  obtain ⟨ε,d,C₀,C₁,hε,hd,h₀,h₁,est⟩ := uniform_hodge_schauder hδ hδ' hα hα'
  refine ⟨ε,d,C₀,C₁,hε,hd,h₀,h₁,?_⟩
  intro P small y
  obtain ⟨c,h,hh,h1,ok,coord,A⟩ := est P small y
  refine ⟨c,h,hh,h1,ok,coord,?_⟩
  intro f hf B hB source
  let u := scalarGradient P (fun z => (f z:ℂ))
  have hu := scalarGradient_smooth P (realPotential_smooth hf)
  have normBd : smoothForcingNorm P (hδ'.le.trans zero_le_one) hα.le hα'.le hu≤B := by
    apply lp.norm_le_of_forall_le hB
    exact (forcingBound_iff_samples hB).mp ((gradient_forcing_iff P δ α hB hf).mpr source)
  obtain ⟨sup,grad⟩ := A hu
  exact ⟨fun z => (sup z).trans (mul_le_mul_of_nonneg_left normBd h₀.le),
    grad.mono le_rfl (mul_le_mul_of_nonneg_left normBd h₁.le)⟩

end Ricci5.Kummer.Variational
