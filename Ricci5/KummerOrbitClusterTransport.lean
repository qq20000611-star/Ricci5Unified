import Ricci5.KummerOrbitJetCluster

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
local instance instClusterTransportTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {s t : ModeSite} {x : C2} {w : ℕ → OrbitSeq} {z : ℕ → C2}

theorem ModeSite.pull_germ (M : IndependentMarking) {a : OrbitSeq} (cv : AllFrames a)
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) :
    s.correction a =ᶠ[𝓝 x] fun y =>
      pullTriple (s.matrix t (s.point y),t.correction a (t.coord (s.point y))) := by
  filter_upwards [isOpen_ball.mem_nhds hx, (s.point_continuous.continuousAt
    (isOpen_ball.mem_nhds hx)).eventually (t.open_region.mem_nhds ht)] with y hy ty
  funext j
  have eq := correction_change M cv (s.mem_region hy) ty j
  rwa [s.coord_point hy] at eq

theorem ModeSite.reverse_regular (M : IndependentMarking) {a : OrbitSeq} (cv : AllFrames a)
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region)
    (sm : ContDiffAt ℝ ∞ (s.correction a) x) :
    ContDiffAt ℝ ∞ (t.correction a) (t.coord (s.point x)) := by
  have h : t.point (t.coord (s.point x)) ∈ s.region := by
    rw [t.point_coord ht]
    exact s.mem_region hx
  obtain ⟨b,d⟩ := change_smooth (s:=t) (t:=s) ht.2 h
  have r : ContDiffAt ℝ ∞ (s.correction a) ((s.coord ∘ t.point) (t.coord (s.point x))) := by
    rwa [Function.comp_apply,t.point_coord ht,s.coord_point hx]
  have g := d.prodMk (r.comp _ b)
  exact ((pullTriple_smooth _).comp _ g).congr_of_eventuallyEq (pull_germ M cv ht.2 h)

theorem ModeSite.cluster_transport (M : IndependentMarking) (cw : ∀ n, AllFrames (w n))
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) (hz : Tendsto z atTop (𝓝 x))
    (lim : JetCluster 4 (t.correction ∘ w) ((t.coord ∘ s.point) ∘ z)) :
    JetCluster 4 (s.correction ∘ w) z := by
  obtain ⟨b,d⟩ := change_smooth hx ht
  have h := (JetCluster.fixed (d.of_le (m:=(↑(4:ℕ))) (by simp)) hz).prod
    (JetCluster.comp (f:=fun _ => t.coord ∘ s.point) (p:=t.correction ∘ w)
      lim (JetCluster.fixed (b.of_le (by simp)) hz))
  obtain ⟨y,hy⟩ := h.value
  have g := (JetCluster.fixed ((pullTriple_smooth y).of_le (m:=(↑(4:ℕ))) (by simp)) hy).comp (z:=z) (f:=fun n y => ((s.matrix t ∘ s.point) y, ((t.correction ∘ w) n ∘ t.coord ∘ s.point) y)) h
  apply g.congr
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx),hz.eventually
    ((s.point_continuous.continuousAt (isOpen_ball.mem_nhds hx)).eventually
      (t.open_region.mem_nhds ht))] with n hn tn
  exact pull_germ M (cw n) hn tn


theorem shared_cluster {M : IndependentMarking} (shared : SharedPatches M w)
    (cw : ∀ n, AllFrames (w n)) (hx : x ∈ modeBall) (hz : Tendsto z atTop (𝓝 x))
    (sm : ∀ n, ∀ y ∈ modeBall, ContDiffAt ℝ ∞ (s.correction (w n)) y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ JetCluster 4 (s.correction ∘ w ∘ ψ) (z ∘ ψ) := by
  obtain ⟨φ,t,D,m,ht,dom,reg⟩ := shared (s.point x)
  obtain ⟨C,_,bd⟩ := quantitative_patch
  let v := w ∘ φ
  let q := z ∘ φ
  let y := (t.coord ∘ s.point) ∘ q
  have cv (n) : AllFrames (v n) := cw _
  have sp (n) : SpatialBound (t.correction (v n)) (Real.sqrt (C*D)) :=
    bd M t.i t.o _ _ D dom _ (cv n) (reg n)
  have l : Tendsto q atTop (𝓝 x) := hz.comp m.tendsto_atTop
  have near : ∀ᶠ n in atTop, q n ∈ modeBall ∧ s.point (q n) ∈ t.region :=
    l.eventually (inter_mem (isOpen_ball.mem_nhds hx) ((s.point_continuous.continuousAt
      (isOpen_ball.mem_nhds hx)).eventually (t.open_region.mem_nhds ht)))
  let _ := two_finite
  have reg4 : ∀ᶠ n in atTop, ContDiffAt ℝ (↑(4:ℕ)) ((t.correction ∘ v) n) (y n) := by
    filter_upwards [near] with n hn
    exact (ModeSite.reverse_regular M (cv n) hn.1 hn.2 (sm (φ n) _ hn.1)).of_le (by simp)
  obtain ⟨σ,a,h⟩ := cluster_of_bounds (D:=Real.sqrt (C*D)) reg4 (by
    filter_upwards [near] with n hn
    exact (sp n).four (Real.sqrt_nonneg _) hn.2.2)
  exact ⟨φ ∘ σ,m.comp a,ModeSite.cluster_transport (w:=v ∘ σ) (s:=s) (t:=t)
    M (fun _ => cv _) hx ht (l.comp a.tendsto_atTop) h⟩


theorem uniform_of_cluster {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ι → C2 → E} {k : ℕ}
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall)
    (compact : ∀ (v : ℕ → ι) {x : C2}, x ∈ modeBall → ∀ z : ℕ → C2, Tendsto z atTop (𝓝 x) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ JetCluster k (B ∘ v ∘ ψ) (z ∘ ψ)) :
    UniformJetSup B k := by
  intro r hr
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  by_contra! bad
  have high (n : ℕ) := bad n (Nat.cast_nonneg n)
  choose v l hs hl z hz big using high
  obtain ⟨x,hx,φ,m,h⟩ := (isCompact_closedBall (0:C2) r).tendsto_subseq hz
  obtain ⟨ψ,p,c⟩ := compact (v ∘ φ) (sub hx) (z ∘ φ) h
  obtain ⟨L,t⟩ := c.jets
  let q := φ ∘ ψ
  let D := fun n : ℕ => ∑ j : Fin (k+1), ‖iteratedFDeriv ℝ j.val (B (v (q n))) (z (q n))‖^2
  have lim : Tendsto D atTop (𝓝 (∑ j : Fin (k+1), ‖L j.val‖^2)) :=
    tendsto_finsetSum _ (fun j _ => ((t j.val (by omega)).norm.pow 2))
  have lower (n : ℕ) : (q n : ℝ) < D n := by
    obtain ⟨i,hi,_,u,hu,e⟩ := all_list_directions (sm (v (q n))) _ (hs (q n)) (hl (q n))
    refine (big (q n)).trans_le ?_
    rw [e _ (sub (hz (q n)))]
    have op (A : ContinuousMultilinearMap ℝ (fun _ : Fin i => C2) E) :
        ‖A u‖ ≤ ‖A‖ :=
      (A.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hu j)))
    refine (pow_le_pow_left₀ (norm_nonneg _) (op _) 2).trans ?_
    exact Finset.single_le_sum (f:=fun j : Fin (k+1) =>
      ‖iteratedFDeriv ℝ j.val (B (v (q n))) (z (q n))‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨i,by omega⟩ : Fin (k+1)))
  have inf : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (m.comp p).tendsto_atTop
  exact not_tendsto_atTop_of_tendsto_nhds lim
    (tendsto_atTop_mono (fun n => (lower n).le) inf)

end Ricci5.Kummer.Forms.IndependentMarking
