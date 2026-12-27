import Ricci5.KummerCoreArithmetic
import Ricci5.KummerCapBackground
import Ricci5.KummerTensorTransitions

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The sixteen small closed cores and the open flat exterior. The cap formula
has become exactly Euclidean before it meets any chart used for the exterior. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer
open CanonicalForm CapMetric Radial

def closedCore (S : ℝ) (b : Tip) : Set Resolved := {y |
  radius b (blowdown y)≤gateRadius/2 ∧ denominator b (blowdown y)≤2*S}
def exterior (S : ℝ) : Set Resolved := {y | ∀ b, y∉closedCore S b}

theorem closedCore_closed (S : ℝ) (b : Tip) : IsClosed (closedCore S b) :=
  (isClosed_le ((continuous_radius _).comp continuous_blowdown) continuous_const).inter
    (isClosed_le ((continuous_denominator _).comp continuous_blowdown) continuous_const)

theorem exterior_open (S : ℝ) : IsOpen (exterior S) := by
  have he : exterior S=⋂ b, (closedCore S b)ᶜ := by ext y; simp [exterior]
  rw [he]
  exact isOpen_iInter_of_finite (fun b => (closedCore_closed S b).isOpen_compl)

theorem exterior_regular {S : ℝ} (hS : 0<S) {y : Resolved} (hy : y∈exterior S) : blowdown y∈regular := by
  rintro ⟨b,hb⟩
  apply hy b
  change radius b (blowdown y)≤_ ∧ denominator b (blowdown y)≤_
  rw [←hb,radius_tip,(denominator_zero_iff _ _).mpr rfl]
  exact ⟨by core_bound,by linarith⟩

theorem exterior_shift (S : ℝ) (c : Tip) (y : Resolved) : resolvedShift c y∈exterior S ↔ y∈exterior S := by
  have h (p : Resolved) (hp : p∈exterior S) : resolvedShift c p∈exterior S := by
    intro b hb
    apply hp (c+b)
    simpa only [closedCore,mem_setOf_eq,blowdown_shift,radius_translate,denominator_translate] using hb
  exact ⟨fun hy => (resolvedShift_involutive c y) ▸ h _ hy,h _⟩

theorem cap_radius_data (b : Tip) (s : Bool) (p : affineDomain) :
    radius b (blowdown (chartParam b s p))=‖wrap (linePoint s p.val)‖ ∧
    denominator b (blowdown (chartParam b s p))=radiusSq p.val := by
  have hm := (line_mass s p.val).trans_lt p.property
  refine ⟨?_,(core_data b hm).2.2.1.trans (line_mass s p.val)⟩
  change ‖halfPeriod b+(halfPeriod b+wrap (linePoint s p.val))‖=_
  rw [half_center]

private theorem wrapped_small {x : Hopf.Source} (hx : Hopf.mass x < (coreRadius/2)^2) :
    ‖wrap x‖ < gateRadius/2 := by
  rw [div_eq_mul_one_div gateRadius]
  apply wrap_bound_part
  rw [←div_eq_mul_one_div]
  apply (pi_norm_lt_iff (half_pos coreRadius_pos)).mpr
  intro i
  simpa only [Real.norm_eq_abs,abs_of_pos (half_pos coreRadius_pos)] using
    sq_lt_sq.mp ((Hopf.component_le_mass x i).trans_lt hx)

theorem half_core_sq : (coreRadius/2)^2 < coreRadius^2 :=
  pow_lt_pow_left₀ (half_lt_self coreRadius_pos) (half_pos coreRadius_pos).le (by decide)

theorem exterior_cap_flat {S : ℝ} (hfit : 2*S<(coreRadius/2)^2) (b : Tip) (s : Bool)
    (p : affineDomain) (hy : chartParam b s p∈exterior S) : 2*S<radiusSq p.val := by
  by_contra! h
  apply hy b
  obtain ⟨hr,hd⟩ := cap_radius_data b s p
  change radius b _≤_ ∧ denominator b _≤_
  rw [hr,hd]
  refine ⟨(wrapped_small ?_).le,h⟩
  exact (line_mass s p.val).trans_lt (h.trans_lt hfit)

namespace ChartIndex

def active (S : ℝ) : ChartIndex → Set Resolved
  | window _ => exterior S
  | cap _ _ => univ

theorem active_open (S : ℝ) (i : ChartIndex) : IsOpen (i.active S) := by
  cases i; exact exterior_open S; exact isOpen_univ

def background (a S : ℝ) : ChartIndex → ComplexPlane → ComplexPlane → ℝ
  | window _ => fun _ => flatNorm
  | cap _ _ => backgroundEnergy a S

theorem background_on_exterior (i : ChartIndex) (a : ℝ) {S : ℝ} (hS : 0<S) (hfit : 2*S<(coreRadius/2)^2)
    (p : i.domain) (hy : i.param p∈exterior S) (v : C2) : i.background a S p v=i.flatEnergyAt p v := by
  cases i with
  | window => rfl
  | cap b s =>
    obtain ⟨hq,hd⟩ := outer_model a hS (exterior_cap_flat hfit b s p hy)
    exact congrArg₂ (fun Q D => energy Q D p v) hq hd

theorem active_shift (i : ChartIndex) (S : ℝ) (c : Tip) (y : Resolved) :
    resolvedShift c y∈(i.shifted c).active S ↔ y∈i.active S := by
  cases i
  · exact exterior_shift S c y
  · exact Iff.rfl

theorem background_shifted (i : ChartIndex) (a S : ℝ) (c : Tip) (p v : ComplexPlane) :
    (i.shifted c).background a S p v=i.background a S p v := by cases i <;> rfl

end ChartIndex

theorem active_charts_cover {S : ℝ} (hfit : 2*S<(coreRadius/2)^2) (y : Resolved) :
    ∃ (i : ChartIndex) (p : i.domain), i.param p=y ∧ y∈i.active S := by
  by_cases h : y∈exterior S
  · rcases two_kinds_of_charts y with ⟨t,p,hp⟩|⟨b,s,p,hp⟩
    · exact ⟨.window t,p,hp,h⟩
    · exact ⟨.cap b s,p,hp,mem_univ _⟩
  · obtain ⟨b,hb⟩ : ∃ b, y∈closedCore S b := by
      by_contra! he
      exact h he
    have small₁ : radius b (blowdown y)<gateRadius := hb.1.trans_lt (by norm_num [gateRadius])
    have small₂ : denominator b (blowdown y)<coreRadius^2 := (hb.2.trans_lt hfit).trans half_core_sq
    rcases charts_cover_core b y small₁ small₂ with hn|hs
    · exact ⟨.cap b false,affineChart b false ⟨y,hn⟩,congrArg Subtype.val ((affineChart b false).left_inv ⟨y,hn⟩),mem_univ _⟩
    · exact ⟨.cap b true,affineChart b true ⟨y,hs⟩,congrArg Subtype.val ((affineChart b true).left_inv ⟨y,hs⟩),mem_univ _⟩

end Ricci5.Kummer
