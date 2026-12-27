import Ricci5.KummerFullPeriodSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single fixed exterior atlas and relative parameter ball for the entire closed definite approximate triple, its periods and its normalized wedge defect. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Metric Gram PoleFrame
namespace IndependentMarking

theorem weighted_relative_triple {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (B : ℝ) :
    ∃ (r d : ℝ) (D : ℕ → ℝ) (K : ℕ → Fin 3 → Fin 3 → ℝ),
    0 < r ∧ 0 < d ∧ (∀ n, 0 < D n) ∧ (∀ n i j, 0 < K n i j) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Tip → Period, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : (Tip → Period) → IndependentMarking) (P : BackgroundScale),
    (∀ v, (M v).atlas = P) ∧
    ∀ u ∈ ball (0:Tip → Period) d,
      (M u).Realizes (relativePeriod (R^8) p u) s ∧
      (∀ i e, ContDiff ℝ (⊤ : ℕ∞) (bundled ((M u).field e i)) ∧
        extDeriv (bundled ((M u).field e i))=0) ∧
      (∀ i x, ∃ A : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 → e≠0 →
        0<pf ((M u).field e i x) (A ∘ oriented)) ∧
      ∀ b, magnitude (p b+u b) ∈ Ioo (c/2) (2*C) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ((M v).tip b).rotation) u ∧
        (∀ n, ‖iteratedFDeriv ℝ n (fun v => ((M v).tip b).rotation) u‖ ≤ D n) ∧
        ∀ w ∈ closedBall (0:ℍ) B,
          (∀ side x, radiusSq x = R^2 * Quaternion.normSq w →
            ∃ A : C2 ≃L[ℝ] C2, let Q := fromCap ((M u).tip b) b side x A
            (normalized Q).det=1 ∧ ∀ i j, tracefree (normalized Q) i j = fullSource R p b i j (u,w)) ∧
          ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fullSource R p b i j) (u,w) ∧
            ∀ n, R^(5/4:ℝ) * ‖iteratedFDeriv ℝ n (fullSource R p b i j) (u,w)‖ ≤
              K n i j * (R^8)^(117/32:ℝ) := by
  obtain ⟨ε,d,D,ep,dp,Dp,get⟩ := relative_periods hc hC
  obtain ⟨t,tp,est⟩ := weighted_source_all_directions (half_pos hc) (2*C) B
  choose K kp bound using est
  have nb (n : ℕ) (hn : n ≠ 0) (l : ℝ) (hl : 0 < l) :
      ∀ᶠ R : ℝ in 𝓝 0, R^n < l :=
    (continuous_id.pow n).continuousAt.eventually_lt continuousAt_const (by simpa [hn] using hl)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp
    ((nb 8 (by decide) ε ep).and (nb 28 (by decide) t tp))
  refine ⟨r,d,D,K,rp,dp,Dp,kp,?_⟩
  intro R hR p hp
  have hit := inc (mem_ball_zero_iff.mpr ((Real.norm_of_nonneg hR.1.le).trans_lt hR.2))
  obtain ⟨s,M,P,fixed,sol⟩ := get (R^8) ⟨pow_pos hR.1 _,hit.1⟩ p hp
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu
  obtain ⟨eq,info⟩ := sol u hu
  refine ⟨eq,fun i e => (M u).smooth_closed e i,(M u).definite,?_⟩
  intro b
  obtain ⟨dom,mag,_,sm,bnd⟩ := info b
  refine ⟨mag,sm,bnd,?_⟩
  intro w hw
  refine ⟨fun side x hx => (M u).source_on_cap hR.1 eq b dom side x w hx,?_⟩
  intro i j
  have mem : (p b + u b,w) ∈ region (c/2) (2*C) B := ⟨⟨mag.1.le,mag.2.le⟩,hw⟩
  have e := bound 0 i j R hR.1 hit.2.le _ mem
  refine ⟨(full_bound (p:=p) (u:=u) (b:=b) e.1 0).1,?_⟩
  intro n
  exact (mul_le_mul_of_nonneg_left (full_bound (p:=p) (u:=u) (b:=b) e.1 n).2
    (Real.rpow_nonneg hR.1.le _)).trans (bound n i j R hR.1 hit.2.le _ mem).2

end IndependentMarking

end Ricci5.Kummer.Forms
