import Ricci5.KummerOrbitQuadraticJet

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

def WindowStep (P : WedgeRows) (U : Set C2) (B Z : C2 → ChartTriple) : Prop :=
  (∀ x ∈ U, ContDiffAt ℝ ∞ B x) ∧ (∀ j, FlatSystem 0 U (rowField Z j)) ∧
    ∀ j (l : List C2), l ≠ [] → ∀ x ∈ U,
      ‖jetList l (P ∘ rowField Z j) x‖ ≤
        2 * ‖jetList l (bilField (crossRow j) B B) x‖

theorem jet_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : List C2) :
    jetList l (0 : C2 → E) = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [jetList,show along v (0 : C2 → E) = 0 by funext x;simp [along]]
    exact ih

theorem SolvesBalanceStep.window_step {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (N : IndependentMarking) (w : Torus) [Nonempty (ChartIndex.window w).domain]
    (o : C2) {r : ℝ} (hr : 0 < r) :
    WindowStep (N.localRows (.window 0) 0) (M.zoomDomain (.window w) o r r)
      (chartTriple (.window w) o r r a) (chartTriple (.window w) o r r b) := by
  let i := ChartIndex.window w
  let U := M.zoomDomain i o r r
  let P := N.localRows (.window 0) 0
  let B := chartTriple i o r r a
  let Z := chartTriple i o r r b
  have dx (x) (hx : x ∈ U) : zoom o r r x ∈ i.domain := i.chart_target ▸ hx.1
  refine ⟨fun x hx => chartTriple_smooth a (dx x hx),?_,?_⟩
  · intro j x hx
    obtain ⟨sm,cl⟩ := scaledExact_regular (b.property j) (dx x hx)
    exact ⟨sm,cl,fderiv_const_apply (0:Period)⟩
  intro j l ne x hx
  have hu := M.zoomDomain_open i o r r
  let S := M.zoomSeed i o r r A j
  have z : jetList l S x = 0 := by
    cases l with
    | nil => contradiction
    | cons v m =>
      have e : along v S =ᶠ[𝓝 x] 0 := by
        filter_upwards [hu.mem_nhds hx] with y hy
        exact DFunLike.congr_fun (M.flat_seed_deriv h w o r A j hy) v
      rw [jetList,(jet_germ m e).self_of_nhds,jet_zero];rfl
  let Q := bilField (crossRow j) B B
  let L := chartCorrection i A
  have ge : S =ᶠ[𝓝 x] (P ∘ rowField Z j) + L ∘ Q := by
    filter_upwards [eq.seed_germ i o hr hr j hx] with y hy
    have e : M.scaledRows i o r r y = P := congrArg Prod.fst (flat_row_jet M N w o y hr)
    simp only [Pi.add_apply,e] at hy
    exact hy
  have db : ContDiffAt ℝ ∞ B x := chartTriple_smooth a (dx x hx)
  have dz : ContDiffAt ℝ ∞ (rowField Z j) x := (scaledExact_regular (b.property j) (dx x hx)).1
  have dq : ContDiffAt ℝ ∞ Q x := bil_reg _ db db
  rw [(jet_germ l ge).self_of_nhds,jet_add l (P.contDiff.contDiffAt.comp x dz)
    (L.contDiff.contDiffAt.comp x dq),jet_linear l L dq] at z
  change ‖jetList l (P ∘ rowField Z j) x‖ ≤ 2 * ‖jetList l Q x‖
  rw [eq_neg_of_add_eq_zero_left z,norm_neg]
  exact correction_norm i hn _

def productCost : ℝ := 12 * 4^8 * (∑ j : Fin 3, bilinearSize (crossRow j))^2

theorem productCost_nonneg : 0 ≤ productCost := by unfold productCost;positivity

theorem WindowStep.bound {P : WedgeRows} {U K : Set C2} {B Z : C2 → ChartTriple}
    (e : WindowStep P U B Z) (hk : IsCompact K) (sub : K ⊆ U)
    {χ : C2 → ℝ} (hc : Continuous χ) {l : List C2} (hs : Short l)
    (ne : l ≠ []) (len : l.length ≤ 8)
    {S D : ℝ} (sp : 0 ≤ S) (dp : 0 ≤ D) (low : JetSmall K B S)
    (high : JetMassBound K χ B l.length D) (j : Fin 3) :
    massOf K χ (jetList l (P ∘ rowField Z j)) ≤ productCost * S * D := by
  have hb := fun x hx => e.1 x (sub hx)
  have hz := fun x hx => (e.2.1 j x (sub hx)).1
  have m := mass_compare hk hc (fun x hx => jet_smooth l (P.contDiff.contDiffAt.comp x (hz x hx)))
    (fun x hx => jet_smooth l (bil_reg (crossRow j) (hb x hx) (hb x hx))) (D:=2^2)
    (fun x hx => by rw [←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) (e.2.2 j l ne x (sub hx)) 2)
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
