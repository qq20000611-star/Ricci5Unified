import Ricci5.KummerOrbitFirstPatch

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
local instance instTangentPostTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ι → ℝ} {U X : ι → C2 → E}


def InteriorList (δ : ι → ℝ) (X : ι → C2 → E) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i l, Short l → l.length ≤ n →
    ∀ x ∈ closedBall (0:C2) r, ‖jetList l (X i) x‖ ≤ C * δ i

theorem InteriorList.pair {Y : ι → C2 → F}
    (h : InteriorList δ X) (g : InteriorList δ Y)
    (p : ∀ i, 0 < δ i)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (t : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Y i) x) :
    InteriorList δ (fun i x => (X i x,Y i x)) := by
  intro r hr n
  obtain ⟨A,ap,ha⟩ := h r hr n
  obtain ⟨B,bp,hb⟩ := g r hr n
  refine ⟨max A B,ap.trans (le_max_left _ _),?_⟩
  intro i l hs hl x hx
  have m := closedBall_subset_ball hr.2 hx
  rw [jet_prod_finite ((s i x m).of_le (by simp)) ((t i x m).of_le (by simp)) l hl,
    Prod.norm_def,max_mul_of_nonneg _ _ (p i).le]
  exact max_le_max (ha i l hs hl x hx) (hb i l hs hl x hx)

theorem UniformJetSup.toList (h : ∀ n, UniformJetSup X n) :
    InteriorList (fun _ => 1) X := by
  intro r hr n
  obtain ⟨A,_,ha⟩ := h n r hr
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,?_⟩
  intro i l hs hl x hx
  rw [mul_one]
  exact Real.le_sqrt_of_sq_le (ha i l hs hl x hx)

theorem weighted_local_post [FiniteDimensional ℝ E] {Ω : Set E}
    {Φ : E → F} (sm : ∀ x ∈ Ω, ContDiffAt ℝ ∞ Φ x)
    (p : ∀ i, 0 < δ i) (up : ∀ i, δ i ≤ 1)
    (a : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧
      ∀ i x, x ∈ closedBall (0:C2) r → U i x ∈ K ∧ U i x + X i x ∈ K)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (su : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x)
    (u : InteriorList (fun _ => 1) U) (b : InteriorList δ X) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ (postGap Φ U X) r n := by
  have reg (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (postGap Φ U X i) x := by
    obtain ⟨r,lt,hi⟩ := exists_between (show dist x 0 < 1/2 from hx)
    obtain ⟨K,_,sub,mem⟩ := a r ⟨dist_nonneg.trans_lt lt,hi⟩
    obtain ⟨m,h⟩ := mem i x (mem_closedBall.mpr lt.le)
    exact ((sm _ (sub h)).comp x ((su i x hx).add (s i x hx))).sub
      ((sm _ (sub m)).comp x (su i x hx))
  intro R hR k
  apply weighted_interior p reg _ hR
  intro r hr
  obtain ⟨K,hk,sub,mem⟩ := a r hr
  obtain ⟨C,cp,bd⟩ := b r hr (k+1)
  obtain ⟨G,_,bg⟩ := u r hr (k+1)
  have sk : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x := fun x hx => sm x (sub hx)
  obtain ⟨L,lp,est⟩ := compact_jet_difference (k+1) hk sk (G+C)
  refine ⟨(L*C)^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  have m := closedBall_subset_ball hr.2 hx
  have sf := su i x m
  have sg : ContDiffAt ℝ ∞ (U i + X i) x := sf.add (s i x m)
  obtain ⟨hf,hg⟩ := mem i x hx
  have jets : PointJets (k+1) (U i) (U i+X i) x (G+C) (C*δ i) := by
    intro w sh len
    rw [jet_add w sf (s i x m),add_sub_cancel_left]
    have h := bg i w sh len x hx
    rw [mul_one] at h
    have z := bd i w sh len x hx
    exact ⟨h.trans (le_add_of_nonneg_right cp),(norm_add_le _ _).trans
      (add_le_add h (z.trans (mul_le_of_le_one_right cp (up i)))),z⟩
  have h := est _ _ _ hf hg sf sg _ (mul_nonneg cp (p i).le) jets l hs hl
  let T : F →L[ℝ] F := (δ i)⁻¹ • ContinuousLinearMap.id ℝ F
  change ‖jetList l (T ∘ postGap Φ U X i) x‖^2 ≤ _
  rw [jet_linear l T (reg i x m)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (Φ ∘ (U i + X i) - Φ ∘ U i) x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p i)),inv_mul_le_iff₀ (p i),
    jet_sub_finite (((sk _ hg).comp x sg).of_le (by simp))
      (((sk _ hf).comp x sf).of_le (by simp)) l hl]
  exact h.trans (le_of_eq (by ring))


def tangentPost (Φ : E → F) (w : E × E) := fderiv ℝ Φ w.1 w.2

def pairedField (U V : ι → C2 → E) := fun i x => (U i x,V i x)

theorem weighted_tangent_post [FiniteDimensional ℝ E] {K : Set E} {V Y : ι → C2 → E}
    (hk : IsCompact K) {Φ : E → F} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x)
    (p : ∀ i, 0 < δ i) (up : ∀ i, δ i ≤ 1)
    (a : ∀ i x, x ∈ modeBall → U i x ∈ K ∧ U i x + X i x ∈ K)
    (su : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x)
    (sv : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (V i) x)
    (sx : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    (sy : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Y i) x)
    (u : ∀ n, UniformJetSup U n) (v : ∀ n, UniformJetSup V n)
    (b : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ X r n)
    (c : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ Y r n) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ
      (postGap (tangentPost Φ) (pairedField U V) (pairedField X Y)) r n := by
  have bu := UniformJetSup.toList u
  have bv := UniformJetSup.toList v
  have bx : InteriorList δ X := fun _ hr n => weighted_list_bound sx b hr n
  have by' : InteriorList δ Y := fun _ hr n => weighted_list_bound sy c hr n
  refine weighted_local_post (Ω:=K ×ˢ (univ : Set E)) ?_ p up ?_
    (fun i x hx => (sx i x hx).prodMk (sy i x hx))
    (fun i x hx => (su i x hx).prodMk (sv i x hx))
    (bu.pair bv (fun _ => one_pos) su sv) (bx.pair by' p sx sy)
  · intro x hx
    exact (((sm x.1 hx.1).fderiv_right (m:=∞) (by simp)).comp x contDiffAt_fst).clm_apply
      contDiffAt_snd
  intro r hr
  obtain ⟨A,ap,ha⟩ := bv r hr 0
  obtain ⟨B,bp,hb⟩ := by' r hr 0
  refine ⟨K ×ˢ closedBall (0:E) (A+B),hk.prod (isCompact_closedBall _ _),
    fun _ h => ⟨h.1,mem_univ _⟩,?_⟩
  intro i x hx
  obtain ⟨m,t⟩ := a i x (closedBall_subset_ball hr.2 hx)
  have av : ‖V i x‖ ≤ A := by simpa [jetList] using ha i [] (by simp [Short]) le_rfl x hx
  have ay : ‖Y i x‖ ≤ B := (hb i [] (by simp [Short]) le_rfl x hx).trans
    (mul_le_of_le_one_right bp (up i))
  exact ⟨⟨m,mem_closedBall_zero_iff.mpr (av.trans (le_add_of_nonneg_right bp))⟩,
    ⟨t,mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add av ay))⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
