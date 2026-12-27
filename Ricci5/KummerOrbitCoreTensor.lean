import Ricci5.KummerOrbitCoreEquation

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
local instance instCoreTensorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ι → ℝ} {X : ι → C2 → E}

theorem InteriorList.scale_one (h : InteriorList (fun _ => 1) X)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    {t : ι → ℝ} (le : ∀ i, |t i| ≤ δ i) :
    InteriorList δ (fun i => t i • X i) := by
  intro r hr n
  obtain ⟨A,ap,bd⟩ := h r hr n
  refine ⟨A,ap,?_⟩
  intro i l hs hl x hx
  let T : E →L[ℝ] E := t i • ContinuousLinearMap.id ℝ E
  change ‖jetList l (T ∘ X i) x‖ ≤ _
  rw [jet_linear l T (s i x (closedBall_subset_ball hr.2 hx))]
  change ‖t i • jetList l (X i) x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  have a := bd i l hs hl x hx
  rw [mul_one] at a
  exact mul_le_mul a (le i) (abs_nonneg _) ap

theorem InteriorList.normalized (h : InteriorList δ X) (p : ∀ i, 0 < δ i)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x) (n : ℕ) :
    UniformJetSup (fun i => (δ i)⁻¹ • X i) n := by
  intro r hr
  obtain ⟨C,_,bd⟩ := h r hr n
  refine ⟨C ^ 2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  let T : E →L[ℝ] E := (δ i)⁻¹ • ContinuousLinearMap.id ℝ E
  change ‖jetList l (T ∘ X i) x‖^2 ≤ _
  rw [jet_linear l T (s i x (closedBall_subset_ball hr.2 hx))]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (X i) x‖ ≤ _
  rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (p i),inv_mul_le_iff₀ (p i),mul_comm]
  exact bd i l hs hl x hx

theorem InteriorList.orders (h : InteriorList δ X) (p : ∀ i, 0 < δ i)
    (s : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (X i) x)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) : WeightedInterior δ X r k :=
  weighted_interior p s (h.normalized p s (k+1)) hr

variable {B C : ι → C2 → ChartTriple} {U V : ι → C2 → Two}

def coreTensorGap (B C : C2 → ChartTriple) (U V : C2 → Two) (δ : ℝ) :=
  fun x => δ • (tensorSlots (B x,U x) - tensorSlots (C x,V x))

theorem core_tensor_post {G : ℝ}
    (p : ∀ i, 0 < δ i) (up : ∀ i, δ i ≤ 1)
    (a : ∀ i x, x ∈ modeBall → C i x ∈ unitRegion G ∧ B i x ∈ unitRegion G)
    (sc : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (C i) x)
    (sv : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (V i) x)
    (sb : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (B i) x)
    (su : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (U i) x)
    (c : ∀ n, UniformJetSup C n)
    (v : ∀ n, CompactJets (fun i => δ i • V i) n)
    (b : InteriorList δ (fun i => B i - C i))
    (e : ∀ n, CompactJets (fun i => U i - V i) n) :
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n,
      WeightedInterior δ (fun i => δ i • (U i - V i)) r n ∧
      WeightedInterior δ (fun i => coreTensorGap (B i) (C i) (U i) (V i) (δ i)) r n := by
  let _ := two_finite
  let D := fun i => B i - C i
  let Z := fun i => U i - V i
  let H := fun i => δ i • V i
  let Y := fun i => δ i • Z i
  have sh (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (H i) x := (sv i x hx).const_smul (δ i)
  have sz (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (Z i) x := (su i x hx).sub (sv i x hx)
  have sy (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (Y i) x := (sz i x hx).const_smul (δ i)
  have sd (i x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (D i) x := (sb i x hx).sub (sc i x hx)
  have bv : InteriorList (fun _ => 1) H := UniformJetSup.toList fun n =>
    (v n).sup fun i x hx => (sh i x hx).contDiffWithinAt
  have bz : InteriorList (fun _ => 1) Z := UniformJetSup.toList fun n =>
    (e n).sup fun i x hx => (sz i x hx).contDiffWithinAt
  have by' : InteriorList δ Y := bz.scale_one sz (t:=δ) (fun i => (abs_of_pos (p i)).le)
  let T := postGap tensorSlots (fun i x => (C i x,H i x)) (fun i x => (D i x,Y i x))
  have eq : T = fun i => coreTensorGap (B i) (C i) (U i) (V i) (δ i) := by
    funext i x
    have l : C i x + D i x = B i x := add_sub_cancel _ _
    have m : H i x + Y i x = δ i • U i x := by
      simp only [H,Y,Z,Pi.smul_apply,Pi.sub_apply,←smul_add,add_sub_cancel]
    change tensorSlots (C i x + D i x,H i x + Y i x) - tensorSlots (C i x,δ i • V i x) = _
    rw [l,m,tensorSlots_smul,tensorSlots_smul,←smul_sub]
    rfl
  intro r hr n
  refine ⟨by'.orders p sy hr n,?_⟩
  rw [←eq]
  refine weighted_local_post (Ω:=unitRegion G ×ˢ (univ : Set Two))
    (Φ:=tensorSlots) (U:=fun i x => (C i x,H i x)) (X:=fun i x => (D i x,Y i x))
    (fun _ hx => tensorSlots_smooth (unitRegion_unit hx.1)) p up ?_
    (fun i x hx => (sd i x hx).prodMk (sy i x hx))
    (fun i x hx => (sc i x hx).prodMk (sh i x hx))
    ((UniformJetSup.toList c).pair bv (fun _ => one_pos) sc sh) (b.pair by' p sd sy) r hr n
  intro ρ hρ
  obtain ⟨A,_,ha⟩ := bv ρ hρ 0
  obtain ⟨F,fp,hf⟩ := by' ρ hρ 0
  refine ⟨unitRegion G ×ˢ closedBall (0:Two) (A+F),(unitRegion_compact G).prod
    (isCompact_closedBall _ _),fun _ h => ⟨h.1,mem_univ _⟩,?_⟩
  intro i x hx
  obtain ⟨m,t⟩ := a i x (closedBall_subset_ball hρ.2 hx)
  have av : ‖H i x‖ ≤ A := by simpa [jetList] using ha i [] (by simp [Short]) le_rfl x hx
  have ay : ‖Y i x‖ ≤ F := (hf i [] (by simp [Short]) le_rfl x hx).trans
    (mul_le_of_le_one_right fp (up i))
  have ed : C i x + D i x = B i x := add_sub_cancel _ _
  exact ⟨⟨m,mem_closedBall_zero_iff.mpr (av.trans (le_add_of_nonneg_right fp))⟩,
    ⟨by change C i x + D i x ∈ unitRegion G; rwa [ed],mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add av ay))⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
