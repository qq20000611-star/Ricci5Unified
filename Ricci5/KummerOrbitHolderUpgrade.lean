import Ricci5.KummerOrbitHolderDoubling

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


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}

theorem VariationData.restrict (a : VariationData M A T P S)
    {V : Set Labels} (sub : V ⊆ S) (ne : V.Nonempty) (cp : IsCompact V) (co : Convex ℝ V) :
    VariationData M A T P V := by
  refine ⟨⟨a.bal.atlas,cp,co,fun u hu => a.bal.frames u (sub hu),
    fun u hu => a.bal.matrix u (sub hu),fun u hu => a.bal.data u (sub hu)⟩,?_,
    fun u hu v hv => a.row u (sub hu) v (sub hv),fun u hu => a.sol u (sub hu),
    fun u hu => a.joint u (sub hu),?_,fun b => (a.cv b).mono (Set.prod_mono sub Subset.rfl),?_⟩
  · obtain ⟨L,lp,h⟩ := a.en
    exact ⟨L,lp,fun u hu v hv => h u (sub hu) v (sub hv)⟩
  · intro y
    obtain ⟨b,hb,act⟩ := a.sites y
    exact ⟨b,hb,fun v hv => act v (sub hv)⟩
  intro b act
  obtain ⟨u,hu⟩ := ne
  have all (v) (_ : v ∈ S) : b.active (M v) := by
    have h := act u hu
    unfold ModeSite.active zoomDomain activeChart at h ⊢
    rwa [a.bal.atlas,←a.bal.atlas u]
  obtain ⟨X,h,L,lp,l⟩ := a.cubic b all
  exact ⟨X,⟨fun v hv => h.reads v (sub hv),fun v hv => h.regular v (sub hv),
    h.joint.mono (Set.prod_mono sub Subset.rfl),h.third.mono (Set.prod_mono sub Subset.rfl)⟩,
    L,lp,fun v hv w hw => l v (sub hv) w (sub hw)⟩

variable {d : ℝ}

theorem VariationData.improved (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d) :
    CorrectionHolder M T (closedBall 0 (d/2)) (24/25:ℝ) := by
  intro b act K hk sub
  have all (v) (_ : v ∈ closedBall (0:Labels) d) : b.active (M v) := by
    have h := act 0 (mem_closedBall_self (by positivity))
    unfold ModeSite.active zoomDomain activeChart at h ⊢
    rwa [a.bal.atlas,←a.bal.atlas 0]
  obtain ⟨L,_,h⟩ := a.pointwise_power (a.cubic.holder a.bal.compact)
    (by constructor <;> norm_num) b all hk sub
  rw [show ((3:ℝ)/5+1)*(3/5) = 24/25 by norm_num] at h
  obtain ⟨X,m,_⟩ := a.cubic b all
  obtain ⟨_,N,_,np,bd⟩ := m.bounds a.bal.compact hk sub
  let ρ := min (d/4) (1/2)
  have rp : 0 < ρ := by unfold ρ;positivity
  obtain ⟨C,cp,far,step⟩ := doubling_constant (L:=L) (β:=24/25) rp
    (add_nonneg np np) (by constructor <;> norm_num)
  refine ⟨C,cp,?_⟩
  intro v hv w hw x hx
  have s : closedBall (0:Labels) (d/2) ⊆ closedBall 0 d := closedBall_subset_closedBall (by linarith)
  have inside : closedBall w (2*ρ) ⊆ closedBall 0 d := by
    intro y hy
    rw [mem_closedBall]
    linarith only [dist_triangle y w 0,mem_closedBall.mp hy,mem_closedBall.mp hw,
      show ρ ≤ d/4 from min_le_left _ _]
  have norm (z) (hz : z ∈ closedBall (0:Labels) d) :
      ‖b.correction (correctionOrbit T z) x‖ ≤ N := ((bd x hx).2 z hz).1
  have est := (h x hx).first rp (by linarith only [show ρ ≤ 1/2 from min_le_right _ _])
    (by norm_num) cp far step (s hw) inside
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (norm _ hz) (norm _ (s hw))))
    (v-w) (by rw [add_sub_cancel];exact s hv)
  rwa [add_sub_cancel] at est

theorem VariationData.superlinear (a : VariationData M A T P (closedBall 0 d)) (dp : 0 < d)
    (b : ModeSite) (act : ∀ u ∈ closedBall (0:Labels) (d/2), b.active (M u))
    {K : Set C2} (hk : IsCompact K) (sub : K ⊆ modeBall) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ParallelPower
      (fun v => b.correction (correctionOrbit T v) x) (closedBall 0 (d/2)) (147/125) C := by
  have z := a.restrict (closedBall_subset_closedBall (by linarith : d/2 ≤ d))
    (nonempty_closedBall.mpr (by positivity)) (isCompact_closedBall _ _) (convex_closedBall _ _)
  rw [show (147:ℝ)/125 = (24/25+1)*(3/5) by norm_num]
  exact z.pointwise_power (a.improved dp) (by constructor <;> norm_num) b act hk sub

end Ricci5.Kummer.Forms.IndependentMarking
