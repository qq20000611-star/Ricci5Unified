import Ricci5.KummerOrbitApplyRows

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


theorem massOf_nonneg {E : Type} [NormedAddCommGroup E] (K : Set C2) (χ : C2 → ℝ) (B : C2 → E) :
    0 ≤ massOf K χ B := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Commute all but the final derivative past the variable row operator.
Each error has at most l.length derivatives on the unknown. -/
theorem commute_mass {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : Continuous χ) {P : C2 → WedgeRows} {Z : C2 → Two}
    (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ P x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {w : C2} (hw : ‖w‖ ≤ 1) {D : ℝ} (dp : 0 ≤ D)
    (bound : ∀ a b : List C2, Short a → Short b → a ≠ [] →
      a.length + b.length = l.length + 1 →
      massOf K χ (applyRows (jetList a P) (jetList b Z)) ≤ D) :
    massOf K χ (along w (applyRows P (jetList l Z))) ≤
      4^l.length * (massOf K χ (jetList (l ++ [w]) (applyRows P Z)) + 4^l.length * D) := by
  induction l generalizing Z with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,List.nil_append,jetList]
    exact le_add_of_nonneg_right dp
  | cons v l ih =>
    obtain ⟨hv,hs⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hl
    have dP := fun x hx => jet_smooth [v] (hp x hx)
    have dZ := fun x hx => jet_smooth [v] (hz x hx)
    have recu := ih dZ hs (by
      intro a b ha hb ne len
      exact bound a (v::b) ha (hb.cons hv) ne (by simp only [List.length_cons];omega))
    refine recu.trans ?_
    have sh : Short (l++[w]) := by
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hs a h
      · rwa [List.mem_singleton.mp h]
    have err := apply_mass hk hc dP hz sh (D:=D) (by
      intro a b ha hb len
      exact bound (v::a) b (ha.cons hv) hb (by simp) (by simp at len ⊢;omega))
    have cmp := mass_sub_le hk hc
      (fun x hx => jet_smooth (v::(l++[w])) (apply_reg (hp x hx) (hz x hx)))
      (fun x hx => jet_smooth (l++[w]) (apply_reg (dP x hx) (hz x hx)))
      (fun x hx => jet_smooth (l++[w]) (apply_reg (hp x hx) (dZ x hx))) (by
        intro x hx
        rw [Pi.sub_apply]
        exact eq_sub_of_add_eq (apply_split (hp x hx) (hz x hx) v (l++[w])).symm)
    rw [List.length_append,List.length_singleton,pow_succ] at err
    rw [List.cons_append,List.length_cons,pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cmp,err,massOf_nonneg K χ (jetList (v::(l++[w])) (applyRows P Z)),
      mul_nonneg (by positivity : (0:ℝ) ≤ 4^l.length) dp]

end Ricci5.Kummer.Forms.IndependentMarking
