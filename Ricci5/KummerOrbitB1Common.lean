import Ricci5.KummerOrbitB1Readings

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
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1CommonTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


/-! A single bound for the six Hölder estimates with the same chart,
parameter, length unit and derivative orders. -/
namespace Length
variable {l c C ε : ℝ} {d : ModeConstants c C} {n k : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every derivative of spatial order at most k, including its α-Hölder
seminorm, after n relative derivatives. The norm of an iterated derivative
is the multilinear operator norm. -/
def HolderJet (n k : ℕ) (F : Labels → C2 → E) (u : Labels) (B : ℝ) : Prop :=
  ∀ j ≤ k, ∀ x ∈ ball (0:C2) (1/4),
    ‖iteratedFDeriv ℝ n (fun v => iteratedFDeriv ℝ j (F v) x) u‖ ≤ B ∧
    ∀ y ∈ ball (0:C2) (1/4), ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun v => iteratedFDeriv ℝ j (F v) x) u -
        iteratedFDeriv ℝ n (fun v => iteratedFDeriv ℝ j (F v) y) u‖ ≤ B * dist x y ^ α

omit flatShapeData in
theorem HolderJet.mono {F : Labels → C2 → E} {u : Labels} {A B : ℝ}
    (h : HolderJet n k F u A) (le : A ≤ B) : HolderJet n k F u B := by
  intro j hj x hx
  obtain ⟨a,b⟩ := h j hj x hx
  exact ⟨a.trans le,fun y hy α hα =>
    (b y hy α hα).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

def SixEstimates (l B : ℝ) (i : GluingChart d ε) (u : Labels) (n k : ℕ) : Prop :=
  let a := l*i.z.a
  let s := scaleRadius l i.z.a i.z.y
  HolderJet n k i.tripleError u (B * (a^(117/32:ℝ) / s^(5/4:ℝ))) ∧
  HolderJet n k i.metricError u (B * (a^(117/32:ℝ) / s^(5/4:ℝ))) ∧
  (∀ b : Tip,
    HolderJet n k ((l^2)⁻¹ • (i.mode b).omega) u (B * (a^2 / s^4)) ∧
    HolderJet n k ((l^2)⁻¹ • (i.mode b).tensor) u (B * (a^2 / s^4))) ∧
  ∀ b side (cap : i.z.i = .cap b side)
    (size : 2 * radiusAt i.z.a i.z.y ^ 2 < relativeFloor c * i.z.a),
    let e : EHChart d ε := ⟨i,b,side,cap,size⟩
    HolderJet n k e.formGap u (B * a^2) ∧
    HolderJet n k e.tensorGap u (B * a^2)

theorem PhysicalBounds.common (h : PhysicalBounds l d ε) (hl : 0 < l) (n k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : GluingChart d ε) u, u ∈ d.ball →
      SixEstimates l B i u n k := by
  obtain ⟨b₁,h₁,f₁⟩ := h.triple n k
  obtain ⟨b₂,h₂,f₂⟩ := h.metric n k
  obtain ⟨b₃,h₃,f₃⟩ := h.omega n k
  obtain ⟨b₄,h₄,f₄⟩ := h.tensor n k
  obtain ⟨b₅,h₅,f₅⟩ := h.innerForm n k
  obtain ⟨b₆,h₆,f₆⟩ := h.innerTensor n k
  let B := 1+b₁+b₂+b₃+b₄+b₅+b₆
  refine ⟨B,by unfold B;positivity,?_⟩
  intro i u hu
  have gp : 0 ≤ gluingWeight l i := by
    have pos := i.z.ha
    have r := pos.trans_le (radius_lower pos i.z.y)
    unfold gluingWeight scaleRadius
    positivity
  refine ⟨HolderJet.mono (f₁ i u hu)
    (mul_le_mul_of_nonneg_right (show b₁ ≤ B by unfold B;linarith) gp),
    HolderJet.mono (f₂ i u hu)
    (mul_le_mul_of_nonneg_right (show b₂ ≤ B by unfold B;linarith) gp),?_,?_⟩
  · intro b
    have mp : 0 ≤ modeWeight l (i,b) := by unfold modeWeight;positivity
    exact ⟨HolderJet.mono (f₃ (i,b) u hu)
      (mul_le_mul_of_nonneg_right (show b₃ ≤ B by unfold B;linarith) mp),
      HolderJet.mono (f₄ (i,b) u hu)
      (mul_le_mul_of_nonneg_right (show b₄ ≤ B by unfold B;linarith) mp)⟩
  · intro b side cap size e
    have ip : 0 ≤ innerWeight l e := sq_nonneg _
    exact ⟨HolderJet.mono (f₅ e u hu)
      (mul_le_mul_of_nonneg_right (show b₅ ≤ B by unfold B;linarith) ip),
      HolderJet.mono (f₆ e u hu)
      (mul_le_mul_of_nonneg_right (show b₆ ≤ B by unfold B;linarith) ip)⟩

variable {P : BackgroundScale} {R a : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

def CommonBounds (l : ℝ) (d : ModeConstants c C) (ε : ℝ) (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ n k, 0 < B n k ∧ ∀ (i : GluingChart d ε) u, u ∈ d.ball → SixEstimates l (B n k) i u n k

theorem PhysicalBounds.common_bounds (h : PhysicalBounds l d ε) (hl : 0 < l) :
    ∃ B, CommonBounds l d ε B := by
  choose B pos all using h.common hl
  exact ⟨B,fun n k => ⟨pos n k,all n k⟩⟩

/-- A frozen chart about every point of this very family, simultaneous
in the relative parameter, component and both derivative orders. -/
def EstimateCover (l a : ℝ) (B : ℕ → ℕ → ℝ) (h : GluingFamily d ε p s) : Prop :=
  ∀ y : Resolved, ∃ (z : ScaleChart (relativeFloor c) (shiftFactor c C))
    (za : z.a = R^8) (hm : z.M.atlas = P) (w : z.width d.θ)
    (ac : z.site.active z.M.collarAtlas),
    z.y = y ∧ l*z.a = a ∧ z.site.coord y = 0 ∧
    Readings l (h.chart z za hm w ac) ∧
    ∀ u ∈ d.ball, ∀ n k, SixEstimates l (B n k) (h.chart z za hm w ac) u n k

theorem CommonBounds.cover {B} (h : CommonBounds l d ε B) (hl : 0 < l) (e : l*R^8 = a)
    (g : GluingFamily d ε p s) : EstimateCover l a B g := by
  intro y
  obtain ⟨z,za,hm,zy,w,ac⟩ := g.at_point y
  exact ⟨z,za,hm,w,ac,zy,by rw [za,e],zy ▸ z.center_site.2,readings hl _,
    fun u hu n k => (h n k).2 _ u hu⟩

end Length

end Ricci5.Kummer.Forms.IndependentMarking
