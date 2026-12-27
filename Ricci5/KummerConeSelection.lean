import Ricci5.KummerCoreArithmetic
import Ricci5.KummerConcentrationBounds
import Ricci5.KummerChartTailCompactness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A covector on the punctured double cover, independent of the chosen
nonzero coordinate once the physical point is in the affine domain. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular ChartCompactness

abbrev PuncturedLift := ↥({z : C2 | z≠0} : Set C2)
abbrev RegularLift := ↥((range halfPeriod)ᶜ : Set Torus)

def sideOf (z : PuncturedLift) : Bool := if z.val.1=0 then true else false

theorem sideOf_valid (z : PuncturedLift) : lead (sideOf z) z.val≠0 := by
  by_cases h : z.val.1=0
  · simp only [sideOf,h,if_pos,lead]
    exact fun hz => z.property (Prod.ext h hz)
  · simp [sideOf,h,lead]

def puncturedCoeffs (r δ : ℝ) (u : OneForm) (b : Tip) (z : PuncturedLift) := coneNormal r δ u b (sideOf z) z.val

theorem normalized_lifts_equal (P : BackgroundScale) (δ : ℝ) (u : OneForm) (b : Tip) {r : ℝ} (hr : 0<r)
    {z : C2} {s s' : Bool} (h : lead s z≠0) (h' : lead s' z≠0) (hd : r^2*flatNorm z<coreRadius^2) :
    coneNormal r δ u b s z=coneNormal r δ u b s' z := by
  have overlap (h₀ : z.1≠0) (h₁ : z.2≠0) : coneNormal r δ u b true z=coneNormal r δ u b false z := by
    obtain ⟨f,hf,_⟩:=kummer_energy P b true hr (show lead true z≠0 from h₁) hd
    have eqn:=lift_independent u b (p:=r • z) (smul_ne_zero hr.ne' h₀) (smul_ne_zero hr.ne' h₁) (hf ▸ f.property)
    simp only [coneNormal,dilation,eqn]
  cases s <;> cases s' <;> first | rfl | exact overlap h' h | exact (overlap h h').symm

theorem punctured_eq_eventually {P : ℕ → BackgroundScale} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (rp : ∀ n,0<r n) (δ : ℝ) (u : ℕ → OneForm) (b : Tip) {z : ℕ → PuncturedLift} {p : PuncturedLift}
    (hz : Tendsto z atTop (𝓝 p)) (s : Bool) (hl : ∀ n,lead s (z n).val≠0) :
    (fun n => puncturedCoeffs (r n) δ (u n) b (z n)) =ᶠ[atTop]
      (fun n => coneNormal (r n) δ (u n) b s (z n).val) := by
  have zc:=((flatNorm_continuous.comp continuous_subtype_val).tendsto p).comp hz
  have small : Tendsto (fun n => (r n)^2*flatNorm (z n).val) atTop (𝓝 0) := by simpa using (hr.pow 2).mul zc
  filter_upwards [small.eventually_lt_const core_sq_pos] with n hn
  exact normalized_lifts_equal (P n) δ (u n) b (rp n) (sideOf_valid _) (hl n) hn

end Ricci5.Kummer.Concentration
