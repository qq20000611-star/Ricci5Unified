import Ricci5.KummerSchauderRescaling
import Mathlib.Geometry.Manifold.PartitionOfUnity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Intrinsically local domain of the flat coordinate estimate. A smooth
representative is extended across the boundary without altering any germ
on the closed outer box. All radius factors are stated in physical coordinates. -/
noncomputable section
open Set Metric Topology Filter
open scoped Manifold
namespace Ricci5.Kummer.Schauder

theorem extend_near_closed {O K : Set E} (hO : IsOpen O) (hK : IsClosed K) (hsub : K⊆O)
    {f : E → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ∃ v : Field, ∀ x∈K, v.val =ᶠ[𝓝 x] f := by
  obtain ⟨b,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ,E)) hO.isClosed_compl hK
    (Set.disjoint_left.mpr fun x hx h => hx (hsub h))
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun x => b x) := b.contMDiff.contDiff
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => b x*f x) := by
    apply contDiff_iff_contDiffAt.mpr; intro x
    by_cases hx : x∈O
    · exact hb.contDiffAt.mul ((hf x hx).contDiffAt (hO.mem_nhds hx))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [eventually_nhdsSet_iff_forall.mp hzero x hx] with y hy
      simp [hy]
  refine ⟨⟨_,hs⟩,fun x hx => ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.mp hone x hx] with y hy
  rw [hy,one_mul]

def coordinateRows (u : I → E → ℝ) (k : I) (x : E) :=
  FlatCone.rows (fun i j => LocalMetric.partialDeriv (u j) i x) k

private theorem physical_point (o : E) {r : ℝ} (hr : 0<r) {p : E} (hp : p∈closedBall o (r/2)) :
    ∃ x∈closedBall (0:E) (1/2), zoomPoint o r x=p := by
  refine ⟨r⁻¹ • (p-o),mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
    exact (div_le_iff₀ hr).mpr (by have h : ‖p-o‖≤r/2 := (mem_closedBall.mp hp : dist p o≤r/2); linarith)
  · rw [zoomPoint,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]; abel

/-- Local smooth coordinate representatives and local source bounds suffice
on any open chart containing the outer cube. No prescribed extension, cutoff
constant or information about the field outside the chart enters the estimate. -/
theorem local_chart_hodge {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (O : Set E) (u : I → E → ℝ) (o : E) {r U J : ℝ},
      0<r → 0≤U → 0≤J → IsOpen O → closedBall o (r*3)⊆O →
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) →
      (∀ j p, p∈closedBall o (r*3) → |u j p|≤U) →
      (∀ k, HolderOn (coordinateRows u k) (closedBall o (r*3)) α J) →
      ∀ j i, (∀ p∈closedBall o (r/2), r*|LocalMetric.partialDeriv (u j) i p|≤C*(U+r^(1+α)*J)) ∧
      (∀ p∈closedBall o (r/2), ∀ q∈closedBall o (r/2),
        r^(1+α)*|LocalMetric.partialDeriv (u j) i p-LocalMetric.partialDeriv (u j) i q|≤
          C*(U+r^(1+α)*J)*‖p-q‖^α) := by
  obtain ⟨C,hC,H⟩ := scaled_hodge ha ha'
  refine ⟨C,hC,?_⟩
  intro O u o r U J hr hU hJ hO hsub hu hsup hrows
  choose v hv using fun j => extend_near_closed hO isClosed_closedBall hsub (hu j)
  have hd (j i : I) {z : E} (hz : z∈closedBall o (r*3)) :
      (v j).d i z=LocalMetric.partialDeriv (u j) i z := LocalMetric.partial_germ_eq (hv j z hz) i
  have he (k : I) {z : E} (hz : z∈closedBall o (r*3)) :
      hodgeRow v k z=coordinateRows u k z := by
    rw [hodgeRow_eq,coordinateRows]; simp only [hd _ _ hz]
  have h := H v o hr hU hJ (fun j p hp => (hv j p hp).self_of_nhds.symm ▸ hsup j p hp)
    (fun k x hx y hy => by rw [he k hx,he k hy]; exact hrows k x hx y hy)
  have inc : closedBall o (r/2)⊆closedBall o (r*3) := closedBall_subset_closedBall (by linarith)
  intro j i
  constructor
  · intro p hp
    obtain ⟨x,hx,ep⟩ := physical_point o hr hp
    simpa only [ep,hd _ _ (inc hp)] using (h j i).1 x hx
  · intro p hp q hq
    obtain ⟨x,hx,ep⟩ := physical_point o hr hp
    obtain ⟨y,hy,eq⟩ := physical_point o hr hq
    have d := zoom_distance o hr.le x y
    rw [ep,eq] at d
    have bound := (h j i).2 x hx y hy
    rw [ep,eq,hd _ _ (inc hp),hd _ _ (inc hq)] at bound
    rw [Real.rpow_add hr,Real.rpow_one] at bound
    rw [Real.rpow_add hr,Real.rpow_one,d,Real.mul_rpow hr.le (norm_nonneg _)]
    calc
      _ = (r*|LocalMetric.partialDeriv (u j) i p-LocalMetric.partialDeriv (u j) i q|)*r^α := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

end Ricci5.Kummer.Schauder
