import Ricci5.KummerOrbitMixedEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 300000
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
local instance instMixedLocalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {c : JetConstants} {k : ℕ}

theorem normalized_cap_mass {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ι → ℝ) (dp : ∀ i, 0 < δ i) (G : ι → C2 → E) (n : ℕ)
    (bd : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ K : ℝ, 0 ≤ K ∧
      ∀ i, ∀ x ∈ closedBall (0:C2) r, JetCap n (G i) x (K*δ i)) :
    UniformMass (fun i => (δ i)⁻¹ • G i) n := by
  have sg (i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (G i) x := by
    obtain ⟨r,h,hr⟩ := exists_between (show dist x 0 < 1/2 from hx)
    obtain ⟨_,_,cap⟩ := bd r ⟨dist_nonneg.trans_lt h,hr⟩
    exact (cap i x (mem_closedBall.mpr h.le)).1
  apply UniformJetSup.mass _ (fun i x hx => (sg i x hx).const_smul _)
  intro r hr
  obtain ⟨K,kp,cap⟩ := bd r hr
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  let L := (δ i)⁻¹ • ContinuousLinearMap.id ℝ E
  change ‖jetList l (L ∘ G i) x‖ ^ 2 ≤ _
  rw [jet_linear l L (cap i x hx).1]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (G i) x‖ ≤ K
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dp i)),inv_mul_le_iff₀ (dp i),mul_comm]
  exact (cap i x hx).2 l hs hl

set_option maxHeartbeats 350000 in
theorem normalized_local_mass {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ι → ℝ) (dp : ∀ i, 0 < δ i)
    (G : ι → C2 → Fin 3 → E) (n : ℕ)
    (bd : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ K : ℝ, 0 ≤ K ∧
      ∀ i j, ∀ x ∈ closedBall (0:C2) r, JetCap n (fun y => G i y j) x (K*δ i)) :
    UniformMass (fun i => (δ i)⁻¹ • G i) n := by
  apply normalized_cap_mass δ dp G n
  intro r hr
  obtain ⟨K,kp,cap⟩ := bd r hr
  refine ⟨K,kp,?_⟩
  intro i x hx
  have sg : ContDiffAt ℝ ∞ (G i) x := contDiffAt_pi.mpr fun j => (cap i j x hx).1
  refine ⟨sg,?_⟩
  intro l hs hl
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg kp (dp i).le)).mpr
  intro j
  let P : (Fin 3 → E) →L[ℝ] E := ContinuousLinearMap.proj j
  exact (congrArg norm (jet_linear l P sg).symm).le.trans ((cap i j x hx).2 l hs hl)

theorem MixedIndex.ne (i : MixedIndex c (k+1)) : i.l ≠ [] := by
  have h := i.len
  intro e
  rw [e,List.length_nil] at h
  omega

theorem MixedIndex.symbol_eq (i : MixedIndex c (k+1)) (x : C2) (hx : x ∈ modeBall) :
    i.patch.symbol x (i.Y x) = relativeSource i.a.M i.a.A i.a.T i.l i.a.u i.b.site x := by
  have h : i.b.model x = i.b.site.background i.a.M i.a.A (i.a.u,x) := by
    unfold ScaleChart.model
    rw [i.h.em,i.h.ea]
    rfl
  change coupledSymbol (i.b.model x) (solutionField i.a.T i.a.u i.b.site x) _ = _
  rw [h]
  exact (i.a.law i.l i.ne).eq i.b.site (i.a.act i.h) (i.a.u,x) ⟨i.a.hu,hx⟩

theorem mixed_local_source (sp : SpatialOrder c k) (n : ℕ) :
    UniformMass (fun i : MixedIndex c (k+1) =>
      applyTriple i.patch.symbol (removeWeight MixedIndex.δ MixedIndex.Y i)) n := by
  let I := MixedIndex c (k+1)
  let G := fun i : I => applyTriple i.patch.symbol i.Y
  have e : (fun i : I => applyTriple i.patch.symbol (removeWeight MixedIndex.δ MixedIndex.Y i)) =
      fun i : I => (i.δ)⁻¹ • G i := by
    funext i x
    exact map_smul (i.patch.symbol x) i.δ⁻¹ (i.Y x)
  rw [e]
  apply normalized_local_mass MixedIndex.δ (fun i => i.b.weight_pos) G n
  intro r hr
  obtain ⟨B,bp,low⟩ := sp r hr n
  refine ⟨productCap crossRow (k+1) n B (c.bg (k+1) n) +
    productCap symRow (k+1) n B B + c.gr (k+1) n,add_nonneg (add_nonneg
      (productCap_nonneg _ _ _ bp (c.bgp _ _)) (productCap_nonneg _ _ _ bp bp)) (c.grp _ _),?_⟩
  intro i j x hx
  have m := closedBall_subset_ball hr.2 hx
  have z := i.a.data.source_cap c.dp i.a.joint i.b.site (i.a.act i.h) i.a.hu m j i.l i.hs
    i.ne i.b.weight_pos (i.b.weight_le_one i.h.small) bp (c.bgp i.l.length n)
    (fun t ht len => low i.a i.b i.h t ht (by rw [i.len] at len;omega) x hx)
    (fun t ht len => i.a.bg i.b i.h i.l.length n t ht len x m)
    (i.a.gr i.b i.h n i.l i.hs i.ne j x m)
  rw [i.len] at z
  apply z.germ
  filter_upwards [isOpen_ball.mem_nhds m] with y hy
  exact congrFun (i.symbol_eq y hy) j

end Ricci5.Kummer.Forms.IndependentMarking
