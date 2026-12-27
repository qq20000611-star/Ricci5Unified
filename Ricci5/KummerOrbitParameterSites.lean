import Ricci5.KummerOrbitParameterJoint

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


theorem constant_subsequence {E : Type} [Finite E] (a : ℕ → E) :
    ∃ (e : E) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, a (φ n) = e := by
  obtain ⟨e,h⟩ := Finite.exists_infinite_fiber a
  refine ⟨e,Nat.exists_strictMono_subsequence (P:=fun n => a n = e) ?_⟩
  intro n
  by_contra! bad
  exact (Set.infinite_coe_iff.mp h) ((Set.finite_Iic n).subset fun m hm =>
    le_of_not_gt fun gt => bad m gt hm)

theorem site_center (M : IndependentMarking) (y : Resolved) (i : ChartIndex)
    [inst : Nonempty i.domain] (o : C2) {r t D : ℝ} (eq : i.chart.symm o = y)
    (hr : 0 < r) (ht : 0 < t) (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t)
    {w : ℕ → OrbitSeq} (φ : ℕ → ℕ) (mono : StrictMono φ)
    (reg : ∀ n k : ℕ, SmoothWindow (chartTriple i o r t (w (φ n) (k+1))) D) :
    ∃ (ψ : ℕ → ℕ) (s : ModeSite) (L : ℝ), StrictMono ψ ∧ y ∈ s.region ∧
      closedBall (0:C2) 2 ⊆ M.zoomDomain s.i s.o s.r s.t ∧
      ∀ n k : ℕ, SmoothWindow (chartTriple s.i s.o s.r s.t (w (ψ n) (k+1))) L := by
  have sub : modeBall ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let s : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun x hx => i.chart_target ▸ (sub hx).1⟩
  have e : s.point 0 = y := by change i.chart.symm (zoom o r t 0) = y; simp [zoom,eq]
  exact ⟨φ,s,D,mono,e ▸ s.mem_region (x:=0) (mem_ball_self (by norm_num)),dom,reg⟩

theorem share_sites {N : IndependentMarking} {w : ℕ → OrbitSeq} {R θ H D : ℝ}
    (hr : 0 < R) (hp : 0 < θ)
    (cap : ∀ n, N.CapOrbitJets (w n) (R^8) (1/64) H)
    (far : ∀ y, y ∉ capZone → N.OuterWindow R θ y)
    (win : ∀ n k, N.WindowBounds (w n (k+1)) D) : SharedPatches N w := by
  intro y
  have rp := (pow_pos hr 8).trans_le (radius_lower (pow_pos hr 8) y)
  by_cases hy : y ∈ capZone
  · have get (n : ℕ) : ∃ c : Tip × Bool, ∃ p : affineDomain,
        ∃ _ : Nonempty (ChartIndex.cap c.1 c.2).domain,
          chartParam c.1 c.2 p = y ∧
          closedBall (0:C2) 2 ⊆ N.zoomDomain (.cap c.1 c.2) p.val (1/64)
            (1/64 * radiusAt (R^8) y^2) ∧
          ∀ k, SmoothWindow (chartTriple (.cap c.1 c.2) p.val (1/64)
            (1/64 * radiusAt (R^8) y^2) (w n (k+1))) (H * localError (R^8) y) := by
      obtain ⟨b,s,p,inst,e,_,_,dom,reg⟩ := cap n y hy
      exact ⟨(b,s),p,inst,e,dom,fun k => reg (k+1)⟩
    choose c f using get
    obtain ⟨b,φ,mono,same⟩ := constant_subsequence c
    have all := fun n => f (φ n)
    simp only [same] at all
    obtain ⟨p,inst,e,dom,_⟩ := all 0
    let i := ChartIndex.cap b.1 b.2
    apply site_center N y i p.val (D:=H * localError (R^8) y)
      ((i.chart_symm_param p).trans e) (by norm_num)
      (mul_pos (by norm_num) (pow_pos rp 2)) dom φ mono
    intro n k
    obtain ⟨q,_,eq,_,reg⟩ := all n
    have pq : p.val = q.val := (i.chart_param p).symm.trans
      ((congrArg i.chart (e.trans eq.symm)).trans (i.chart_param q))
    rw [pq]
    exact reg k
  · obtain ⟨_,b,inst,o,e,dom⟩ := far y hy
    have pos := mul_pos hp rp
    exact site_center N y (.window b) o (w:=w) e pos pos dom id strictMono_id
      (fun n k => win n k b o pos dom)

end Ricci5.Kummer.Forms.IndependentMarking
