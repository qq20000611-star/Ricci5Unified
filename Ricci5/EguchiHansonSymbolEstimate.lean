import Ricci5.EguchiHansonPoleEstimate
import Ricci5.EguchiHansonScaleFactors

/-! The radial symbol dr ∧ F is bounded by C/r² solely from regularity
of the compactified first-order data. No decay of the quaternion field
or L² estimate for the field is built into this statement. -/
noncomputable section
open Set MeasureTheory
open scoped Quaternion Classical
namespace Ricci5.EguchiHanson.Link
open PeriodForm

structure CompactPair (a : ℝ) (q : Coeff) (u b : Family) : Prop where
  jets : StripJets u b
  traces : Traces b
  imag : ∀ x∈inside, (q x).re=0
  components : ∀ x∈inside,
    let ω := quaternionForm a (point a x.1 x.2) (q x)
    (fun i => u x.1 i x.2)=rpull (speed a x.1) ω ∧ (fun i => b x.1 i x.2)=apull ω

def symbol (a : ℝ) (q : Coeff) (y : EulerShell) : ℍ :=
  if y∈regularBox a then rootProfile a (pull a y).1 • q (pull a y) else 0

private theorem norm_xyz {q : ℍ} {L M : ℝ} (hl : 0<L) (hm : 0≤M) (hq : q.re=0)
    (i : |L*q.imI|≤M) (j : |L*q.imJ|≤M) (k : |L*q.imK|≤M) : L*‖q‖≤2*M := by
  have bound (x : ℝ) (h : |L*x|≤M) : (L*x)^2≤M^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have a : (L*‖q‖)^2≤(2*M)^2 := by
    rw [mul_pow, pow_two ‖q‖,←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',hq]
    linarith only [bound _ i,bound _ j,bound _ k,sq_nonneg M]
  nlinarith only [a,hm]

variable {a : ℝ} {u b : Family} {q : Coeff}

theorem CompactPair.symbol_bound (h : CompactPair a q u b) (ha : 0<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ y : EulerShell, 1≤y.1 → ‖symbol a q y‖≤C/y.1^2 := by
  obtain ⟨M,hm,est⟩ := h.jets.bounded
  refine ⟨4*M,by positivity,?_⟩
  intro y hy
  by_cases m : y∈regularBox a
  · let x := pull a y
    have hx : x∈inside := pull_inside ha m
    have eq : radial a x.1=y.1 := radial_shrink ha m.1
    have st := Real.sin_pos_of_mem_Ioo hx.2.1
    obtain ⟨hl,hs,hs',rel⟩ := scale ha hx.1
    obtain ⟨a0,a2,a1⟩ := est x (inside_strip hx)
    have rows := radial_quaternion ha hx (h.imag x hx)
    dsimp only at rows
    rw [←(h.components x hx).1] at rows
    obtain ⟨i,j,k⟩ := rows
    have bi : |halfProduct a x.1*(q x).imI|≤M := by
      rw [i,abs_neg,abs_mul,abs_of_pos hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans a0
    have bj : |halfProduct a x.1*(q x).imJ|≤M := by
      apply le_of_mul_le_mul_right _ st
      rw [←abs_of_pos st,←abs_mul,j,abs_mul,abs_of_pos hs,abs_of_pos st]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans a1
    have bk : |halfProduct a x.1*(q x).imK|≤M := by rw [k]; exact a2
    have norm := norm_xyz hl hm (h.imag x hx) bi bj bk
    have rp : 0<y.1 := ha.trans m.1
    rw [symbol,if_pos m,norm_smul,Real.norm_eq_abs,abs_of_pos hs,le_div_iff₀ (by positivity)]
    rw [eq] at rel
    change rootProfile a x.1*‖q x‖*y.1^2≤_
    linarith only [norm,mul_le_mul_of_nonneg_right rel (norm_nonneg (q x))]
  · rw [symbol,if_neg m,norm_zero]
    positivity

theorem CompactPair.toRegular (h : CompactPair a q u b) (ha : 0<a)
    (test : StationaryTest a (hodgeD a u b) (symbol a q)) : RegularPair a q u b := by
  obtain ⟨_,hc,bd⟩ := h.symbol_bound ha
  exact ⟨h.jets.toCylinder ha (test.vanish ha hc bd),h.traces,h.imag,h.components⟩

end Ricci5.EguchiHanson.Link
