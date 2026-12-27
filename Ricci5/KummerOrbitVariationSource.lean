import Ricci5.KummerOrbitGramScaleJet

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
local instance instVariationSourceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {ι : Type} {d D B ε : ℝ}

def variationCross (x : ChartTriple × ChartTriple) : Fin 3 → Period :=
  fun j => crossRow j x.1 x.2

theorem variationCross_smooth : ContDiff ℝ ∞ variationCross := by
  apply contDiff_pi.mpr
  intro j
  exact ((crossRow j).contDiff.comp contDiff_fst).clm_apply contDiff_snd

theorem patch_normalized_sup (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, UniformJetSup
      (removeWeight (fun z : ScalePatch d D B ε => z.b.weight) ScalePatch.X) n := by
  obtain ⟨ε,ep,est⟩ := scale_patch_orders hd hD B
  refine ⟨ε,ep,?_⟩
  intro n r hr
  obtain ⟨R,lt,hh⟩ := exists_between hr.2
  obtain ⟨K,kp,hK⟩ := est R ⟨hr.1.trans lt,hh⟩ n
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro z l hs hl x hx
  have h := closedBall_subset_ball hr.2 hx
  obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions
    (f:=z.X) (fun y hy => (z.reg y hy).contDiffWithinAt) l hs hl
  have b : ‖jetList l z.X x‖ ≤ K * z.b.weight := by
    rw [e x h]
    let L := iteratedFDeriv ℝ m z.X x
    exact (L.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans
        (hK z m hm x (closedBall_subset_ball lt hx)).1)
  let L := z.b.weight⁻¹ • ContinuousLinearMap.id ℝ ChartTriple
  change ‖jetList l (L ∘ z.X) x‖ ^ 2 ≤ _
  rw [jet_linear l L (show ContDiffAt ℝ ∞ z.X x from z.reg x h)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖z.b.weight⁻¹ • jetList l z.X x‖ ≤ K
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr z.b.weight_pos),
    inv_mul_le_iff₀ z.b.weight_pos,mul_comm]
  exact b

theorem normalized_gram_sup (δ : ι → ℝ) (dp : ∀ i, 0 < δ i)
    (G : ι → C2 → Fin 3 → Period) (n : ℕ) {K : ℝ} (kp : 0 ≤ K)
    (bd : ∀ i j, ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n →
      ContDiffAt ℝ ∞ (fun y => G i y j) x ∧ ‖jetList l (fun y => G i y j) x‖ ≤ K * δ i) :
    let F := fun i => (δ i)⁻¹ • G i
    (∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (F i) x) ∧ UniformJetSup F n := by
  intro F
  have sg (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (G i) x :=
    contDiffAt_pi.mpr fun j => (bd i j x hx [] (by simp [Short]) (Nat.zero_le _)).1
  refine ⟨fun i x hx => contDiffAt_const.smul (sg i x hx),?_⟩
  intro r hr
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  have h := closedBall_subset_ball hr.2 hx
  let L := (δ i)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → Period)
  change ‖jetList l (L ∘ G i) x‖ ^ 2 ≤ _
  rw [jet_linear l L (sg i x h)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (G i) x‖ ≤ K
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dp i)),inv_mul_le_iff₀ (dp i),mul_comm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg kp (dp i).le)).mpr
  intro j
  let P : (Fin 3 → Period) →L[ℝ] Period := ContinuousLinearMap.proj j
  exact (congrArg norm (jet_linear l P (sg i x h)).symm).le.trans (bd i j x h l hs hl).2


theorem variation_source_mass (δ : ι → ℝ) (dp : ∀ i, 0 < δ i)
    (X V : ι → C2 → ChartTriple) (G Z : ι → C2 → Fin 3 → Period)
    (c : ι → ℝ) (hc : ∀ i, c i ∈ Icc (0:ℝ) 1)
    (sx : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (sv : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (V i) x)
    (n : ℕ) (bx : UniformJetSup (removeWeight δ X) n) (bv : UniformJetSup V n)
    {K : ℝ} (kp : 0 ≤ K)
    (bd : ∀ i j, ∀ x ∈ modeBall, ∀ l, Short l → l.length ≤ n →
      ContDiffAt ℝ ∞ (fun y => G i y j) x ∧ ‖jetList l (fun y => G i y j) x‖ ≤ K * δ i)
    (eq : ∀ i x, x ∈ modeBall → ∀ j, Z i x j =
      (δ i)⁻¹ • -(crossRow j (X i x) (V i x) + c i • G i x j)) :
    UniformMass Z n := by
  let A := removeWeight δ X
  let Q := fun i => c i • G i
  let F := fun i => (δ i)⁻¹ • Q i
  have sa (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (A i) x :=
    contDiffAt_const.smul (sx i x hx)
  have bq (i j) (x) (hx : x ∈ modeBall) (l) (hs : Short l) (hl : l.length ≤ n) :
      ContDiffAt ℝ ∞ (fun y => Q i y j) x ∧ ‖jetList l (fun y => Q i y j) x‖ ≤ K * δ i := by
    obtain ⟨sm,h⟩ := bd i j x hx l hs hl
    let L := c i • ContinuousLinearMap.id ℝ Period
    refine ⟨L.contDiff.contDiffAt.comp x sm,?_⟩
    change ‖jetList l (L ∘ fun y => G i y j) x‖ ≤ _
    rw [jet_linear l L sm]
    simp only [L,_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,
      Real.norm_of_nonneg (hc i).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i).2).trans h
  obtain ⟨sf,bf⟩ := normalized_gram_sup δ dp Q n kp bq
  have ca := bx.compact (fun i x hx => (sa i x hx).contDiffWithinAt)
  have cv := bv.compact (fun i x hx => (sv i x hx).contDiffWithinAt)
  let W := fun i x => variationCross (A i x,V i x)
  have sw (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (W i) x :=
    variationCross_smooth.contDiffAt.comp x ((sa i x hx).prodMk (sv i x hx))
  have cw : CompactJets W n := (ca.prod cv).post variationCross_smooth
  have bw := cw.sup (fun i x hx => (sw i x hx).contDiffWithinAt)
  let N := -(ContinuousLinearMap.id ℝ (Fin 3 → Period))
  have e (i) (x) (hx : x ∈ modeBall) : Z i =ᶠ[𝓝 x] N ∘ (W i + F i) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    funext j
    rw [eq i y hy j]
    simp only [N,Function.comp_apply,_root_.neg_apply,ContinuousLinearMap.id_apply,
      W,variationCross,F,Q,A,removeWeight,Pi.neg_apply,Pi.add_apply,
      Pi.smul_apply,smul_neg,smul_add,map_smul,_root_.smul_apply]
  have ss (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (W i + F i) x :=
    (sw i x hx).add (sf i x hx)
  apply UniformJetSup.mass _ (fun i x hx =>
    (N.contDiff.contDiffAt.comp x (ss i x hx)).congr_of_eventuallyEq (e i x hx))
  intro r hr
  obtain ⟨B,bp,bb⟩ := bw r hr
  obtain ⟨D,dd,db⟩ := bf r hr
  refine ⟨2*(B+D),by positivity,?_⟩
  intro i l hs hl x hx
  have h := closedBall_subset_ball hr.2 hx
  rw [(jet_germ l (e i x h)).self_of_nhds,jet_linear l N (ss i x h),
    jet_add l (sw i x h) (sf i x h)]
  simp only [N,_root_.neg_apply,ContinuousLinearMap.id_apply,norm_neg]
  have a := bb i l hs hl x hx
  have b : ‖jetList l (F i) x‖^2 ≤ D := db i l hs hl x hx
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [a,b,sq_nonneg (‖jetList l (W i) x‖ - ‖jetList l (F i) x‖)]

end Ricci5.Kummer.Forms.IndependentMarking
