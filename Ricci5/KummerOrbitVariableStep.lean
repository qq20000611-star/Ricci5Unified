import Ricci5.KummerOrbitVariableCut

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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def VariableStep (P : C2 → WedgeRows) (U : Set C2) (F : Fin 3 → C2 → Period)
    (B Z : C2 → ChartTriple) : Prop :=
  (∀ x ∈ U, ContDiffAt ℝ ∞ B x) ∧ (∀ j, FlatSystem 0 U (rowField Z j)) ∧
    ∃ L : Period →L[ℝ] Period, (∀ v, ‖L v‖ ≤ 2 * ‖v‖) ∧ ∀ j x, x ∈ U →
    F j =ᶠ[𝓝 x] applyRows P (rowField Z j) + L ∘ bilField (crossRow j) B B

theorem SolvesBalanceStep.variable_step {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    {p : Labels} (hn : A * intersection p * Aᵀ = 1)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    VariableStep (M.scaledRows i o r t) (M.zoomDomain i o r t) (M.zoomSeed i o r t A)
      (chartTriple i o r t a) (chartTriple i o r t b) := by
  have dx (x) (hx : x ∈ M.zoomDomain i o r t) : zoom o r t x ∈ i.domain := i.chart_target ▸ hx.1
  refine ⟨fun x hx => chartTriple_smooth a (dx x hx),?_,chartCorrection i A,correction_norm i hn,
    fun j _ hx => eq.seed_germ i o hr ht j hx⟩
  intro j x hx
  obtain ⟨sm,cl⟩ := scaledExact_regular (b.property j) (dx x hx)
  exact ⟨sm,cl,fderiv_const_apply (0:Period)⟩

def SourceJets (R : ℝ) (F : Fin 3 → C2 → Period) (E : ℝ) : Prop :=
  ∀ j (l : List C2), Short l → l ≠ [] → l.length ≤ 8 →
    (∫ x in closedBall (0:C2) R, ‖jetList l (F j) x‖^2 ∂windowHaar) ≤ E

theorem VariableStep.bound {P : C2 → WedgeRows} {U : Set C2} {B Z : C2 → ChartTriple}
    {F : Fin 3 → C2 → Period} (e : VariableStep P U F B Z)
    {K : Set C2} (hk : IsCompact K) (sub : K ⊆ U) (ps : ∀ x ∈ K, ContDiffAt ℝ ∞ P x)
    {χ : C2 → ℝ} (hc : Continuous χ) {l : List C2} (hs : Short l) (len : l.length ≤ 8)
    {S D E : ℝ} (sp : 0 ≤ S) (dp : 0 ≤ D) (low : JetSmall K B S)
    (high : JetMassBound K χ B l.length D) (j : Fin 3) (source : massOf K χ (jetList l (F j)) ≤ E) :
    massOf K χ (jetList l (applyRows P (rowField Z j))) ≤ 2*E + 2*(productCost*S*D) := by
  obtain ⟨L,bd,eq⟩ := e.2.2
  let Q := bilField (crossRow j) B B
  let V := applyRows P (rowField Z j)
  have hb := fun x hx => e.1 x (sub hx)
  have vs := fun x hx => apply_reg (ps x hx) (e.2.1 j x (sub hx)).1
  have qs (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ Q x := bil_reg _ (hb x hx) (hb x hx)
  have ds := fun x hx => L.contDiff.contDiffAt.comp x (qs x hx)
  have fs (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (F j) x :=
    ((vs x hx).add (ds x hx)).congr_of_eventuallyEq (eq j x (sub hx))
  have diff : EqOn (jetList l V) (jetList l (F j) - jetList l (L ∘ Q)) K := by
    intro x hx
    have g : F j =ᶠ[𝓝 x] V + L ∘ Q := eq j x (sub hx)
    rw [Pi.sub_apply,(jet_germ l g).self_of_nhds,jet_add l (vs x hx) (ds x hx),add_sub_cancel_right]
  refine (mass_sub_le hk hc (fun x hx => jet_smooth l (fs x hx))
    (fun x hx => jet_smooth l (ds x hx)) (fun x hx => jet_smooth l (vs x hx)) diff).trans
    (add_le_add (mul_le_mul_of_nonneg_left source (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have m := mass_compare hk hc (fun x hx => jet_smooth l (ds x hx))
    (fun x hx => jet_smooth l (qs x hx)) (D:=2^2)
    (fun x hx => by rw [jet_linear l L (qs x hx),←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (bd _) 2)
  refine m.trans ((mul_le_mul_of_nonneg_left (cross_jet_bound hk hc hb hs len sp low high j)
    (sq_nonneg _)).trans ?_)
  have le := Finset.single_le_sum (f:=fun k => bilinearSize (crossRow k))
    (fun _ _ => bilinearSize_nonneg _) (Finset.mem_univ j)
  have pos := bilinearSize_nonneg (crossRow j)
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) len
  unfold productCost
  rw [show (2:ℝ)^2 * (4^l.length * (bilinearSize (crossRow j)^2 * S * (3*D))) =
    12 * 4^l.length * bilinearSize (crossRow j)^2 * S * D by ring]
  gcongr

end Ricci5.Kummer.Forms.IndependentMarking
