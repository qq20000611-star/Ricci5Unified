import Ricci5.KummerRegularPair
import Ricci5.KummerWindowOrientation
import Ricci5.KummerWindowNoCap
import Ricci5.KummerShellCenter
import Ricci5.KummerShellOrientation
import Ricci5.KummerWindowRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform short transitions on every window and all shells except
those meeting a cap center at bounded scale relative to the background. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

def InnerTest (P : BackgroundScale) (p : Resolved → SchauderPatch) (D : ℝ)
    (c : LocalPatch) (x : E) : Prop :=
  match c with
  | .core .. => True
  | .shell b _ r a => r ≤ D*P.a ∧ ∃ y : Resolved,
      quotientPoint (halfPeriod b + wrap (r • (coord a + x))) = blowdown y ∧ CapPatch (p y)
  | .window .. => False

theorem outer_transitions {ν δ s : ℝ} (lo : 0 < ν) (hd : 0 < δ) (hs : 0 < s) (le : s ≤ δ) :
    ∃ D θ H : ℝ, 0 < D ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < H ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → ∀ c h, 0 < h → h ≤ 1 → Admissible P h c →
      ∀ j, ∀ x ∈ closedBall (0:E) h, ∀ z ∈ closedBall (0:E) h, ‖x-z‖ < θ*h →
        ¬ InnerTest P p D c x → ReadsPair P p ν s H c h j x z := by
  obtain ⟨K,hk,scale⟩ := SchauderPatch.uniform_scale hd
  obtain ⟨F,_,window⟩ := uniform_window_radius
  let D := max 2 F * K
  have pos : 0 < D := mul_pos (lt_max_of_lt_left (by norm_num)) hk
  let θ := min 1 (s/D)
  let H := max (D/s) (D^(ν+2))
  have hot : D*θ ≤ s := by rw [mul_comm]; exact (le_div_iff₀ pos).mp (min_le_right _ _)
  have cost : D ≤ H*s := (div_le_iff₀ hs).mp (le_max_left _ _)
  have norm : D^(ν+2) ≤ H := le_max_right _ _
  refine ⟨D,θ,H,pos,lt_min one_pos (div_pos hs pos),min_le_left _ _,
    (div_pos pos hs).trans_le (le_max_left _ _),?_⟩
  intro P p small valid c h hh one ad j x hx z hz close outside
  have bound (y : Resolved) {a : ℝ} (ha : a ≤ max 2 F) :
      a*GaugeWeight.radiusAt P.a y ≤ D*(p y).scale P := by
    have rp := P.ha.trans_le (GaugeWeight.radius_lower P.ha y)
    rw [show D = max 2 F * K from rfl,mul_assoc]
    exact mul_le_mul ha (scale P small y _ (valid y)) rp.le (by positivity)
  cases c with
  | core => exact (outside trivial).elim
  | window t =>
    obtain ⟨q,eq,ext⟩ := ad x hx
    obtain ⟨q',eq',_⟩ := ad z hz
    let y := windowParam t q
    have nc : ¬ CapPatch (p y) := by
      have v := valid y
      cases e : p y with
      | cap b i a =>
        rw [e] at v
        exact fun _ => no_cap_window ext v.1
      | flat => exact id
      | cone => exact id
    refine regular_test_pair lo hs le hh pos hot cost norm close (valid y) nc hh
      ((window hh ad x hx q eq).trans (bound y (le_max_right _ _))) ?_
    intro v hv
    obtain ⟨e,he,orient⟩ := window_orientation eq eq' hv
    refine ⟨e,e • (z-x),he,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,he,one_mul,norm_sub_rev]
    · intro u
      rw [rowWeight,show 1 - -(ν+1) = ν+2 by ring]
      exact ⟨congrArg (h^(ν+2) * ·) (orient u j).1,congrArg (h^(ν+2) * ·) (orient u j).2⟩
  | shell b i r a =>
    obtain ⟨y,eq,size⟩ := shell_center ad hx
    have sc := size.trans (bound y (le_max_left _ _))
    have nc : ¬ CapPatch (p y) := by
      intro cap
      have e : (p y).scale P = P.a := by
        cases e : p y <;> rw [e] at cap
        · rfl
        · exact cap.elim
        · exact cap.elim
      rw [e] at sc
      exact outside ⟨sc,y,eq,cap⟩
    have hr := P.ha.trans_le ad.1
    refine regular_test_pair lo hs le hh pos hot cost norm close (valid y) nc hr sc ?_
    intro v hv
    obtain ⟨e,he,orient⟩ := shell_orientation ad hx hz (hv.trans eq.symm) (ν+2)
    refine ⟨e,e • (r • (z-x)),he,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,he,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
        norm_sub_rev]
      exact mul_le_of_le_one_left (by positivity) one
    · intro u
      rw [rowWeight,one_mul,one_mul]
      exact orient u j

end Ricci5.Kummer.RealGeometry
