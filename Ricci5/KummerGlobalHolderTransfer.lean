import Ricci5.KummerPhysicalChartTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Turn marked interior Hölder estimates into estimates in every
physical chart. Both endpoints are genuine points of the same K3. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration FibreWeight

theorem global_holder_from_marked {α d : ℝ} (hα : 0≤α) (hd : 0<d) :
    ∃ C : ℝ, 1≤C ∧ ∀ {P : BackgroundScale}, P.a≤1 → P.a^2≤P.S → seedError P≤1/2 →
      ∀ {g : Resolved → ℝ} {A H : ℝ}, 0≤A → 0≤H → (∀ p, |g p|≤A) →
      (∀ p : Resolved, ∃ (m : LocalPatch) (r : ℝ), d≤r ∧ r≤1 ∧ Admissible P r m ∧
        (∃ z∈closedBall (0:E) (r/4), AtCoordinate P p z m) ∧
        ∀ z∈closedBall (0:E) (r/2), ∀ z'∈closedBall (0:E) (r/2), ∀ p q,
          AtCoordinate P p z m → AtCoordinate P q z' m → |g p-g q|≤H*‖z'-z‖^α) →
      ∀ {c : LocalPatch} {h : ℝ}, h≤1 → Admissible P h c →
        ∀ x∈closedBall (0:E) h, ∀ y∈closedBall (0:E) h, ∀ p q,
          AtCoordinate P p x c → AtCoordinate P q y c →
            |g p-g q|≤(H+2*A)*(C/P.a^46)^α*‖y-x‖^α := by
  obtain ⟨K,one,transport⟩ := physical_chart_transport
  let C := max K (4*K/d)
  have KC : K≤C := le_max_left _ _
  refine ⟨C,one.trans KC,?_⟩
  intro P ha hs se g A H hn hH bound charts c h h1 ok x hx y hy p q px qy
  obtain ⟨m,r,dr,r1,om,⟨z,hz,pz⟩,localBd⟩ := charts p
  have hr := hd.trans_le dr
  let D := ‖y-x‖
  have dn : 0≤D := norm_nonneg _
  have a46 : 0<P.a^46 := pow_pos P.ha _
  have kn : 0≤K := zero_le_one.trans one
  have cn := kn.trans KC
  have kp : 0≤K/P.a^46 := div_nonneg kn a46.le
  have cp : 0≤C/P.a^46 := div_nonneg cn a46.le
  change |g p-g q|≤(H+2*A)*(C/P.a^46)^α*D^α
  rw [mul_assoc,←Real.mul_rpow cp dn]
  by_cases near : K/P.a^46*D<r/4
  · obtain ⟨w,hw,qw,dist⟩ := transport ha hs se h1 hr r1 ok om x hx y hy z hz p q px qy pz near
    have zh := closedBall_subset_closedBall (x:=(0:E)) (by linarith : r/4≤r/2) hz
    have osc := localBd z zh w hw p q pz qw
    have dC := dist.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right KC a46.le) dn)
    exact osc.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow (norm_nonneg _) dC hα)
      (Real.rpow_nonneg (norm_nonneg _) _) (by linarith))
  · have far : d≤4*(K/P.a^46*D) := by linarith only [dr,le_of_not_gt near]
    have hC : 4*K≤C*d := (div_le_iff₀ hd).mp (le_max_right _ _)
    have lift := mul_le_mul_of_nonneg_right hC (div_nonneg dn a46.le)
    have far' : d≤(C/P.a^46*D)*d := by
      calc
        _ ≤ 4*(K/P.a^46*D) := far
        _ = (4*K)*(D/P.a^46) := by ring
        _ ≤ (C*d)*(D/P.a^46) := lift
        _ = _ := by ring
    have d1 : 1≤C/P.a^46*D := (le_mul_iff_one_le_left hd).mp far'
    have pow1 : 1≤(C/P.a^46*D)^α := Real.one_le_rpow d1 hα
    have osc := (abs_sub (g p) (g q)).trans (add_le_add (bound p) (bound q))
    exact osc.trans ((show A+A≤H+2*A by linarith).trans
      (le_mul_of_one_le_right (by linarith) pow1))

end Ricci5.Kummer.Variational
