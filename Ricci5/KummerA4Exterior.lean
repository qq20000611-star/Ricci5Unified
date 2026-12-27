import Ricci5.KummerA4Local

/-! # A uniform positive exterior lower bound and late spatial slices -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

theorem seed_late (p : Params) (hz : z ∈ Ioo 0 Real.pi) (d : 0 < m) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ x, |seed p (.pair z hz) 1 0 .v (t,x) - q z x ^ p.n| < m := by
  let b := Pattern.pair z hz
  have s := seed_regular p b 1 0
  obtain ⟨G,_,a⟩ := s.global
  have t : Tendsto (fun t => G*(p.T-t)) (𝓝[<] p.T) (𝓝 0) := by
    simpa using! (show Continuous (fun t => G*(p.T-t)) by fun_prop).continuousWithinAt
      (s:=Iio p.T) (x:=p.T) |>.tendsto
  filter_upwards [late_time p,t.eventually (gt_mem_nhds d)] with t l k x
  have h := (rect_strip p).time (u:=(p.T,x)) (y:=(t,x)) p.last l.1
    s.forward.deriv.time (a.sup .t)
  change |seed p (.pair z hz) 1 0 .v (t,x) - seed p (.pair z hz) 1 0 .v (p.T,x)| ≤
    G*|t-p.T| at h
  rw [seed_pair,one_mul,Params.d_zero,abs_sub_comm t,abs_of_pos (sub_pos.mpr l.2.1)] at h
  exact h.trans_lt k

theorem exterior (p : Params) (hz : z ∈ Ioo 0 Real.pi) (d : 0 < r) :
    ∃ l ε : ℝ, 0 < l ∧ 0 < ε ∧ ε ≤ 1 ∧ (∀ x ∈ away z r, l ≤ |q z x|) ∧
      ∀ᶠ t in 𝓝[<] p.T, ∀ e : Errors p (.pair z hz), ‖e‖ ≤ ε →
        ∀ x ∈ away z r, ε ≤ corePair e 0 .v (t,x) := by
  obtain ⟨l,i,k⟩ := q_gap hz d
  let ε := min 1 (l^p.n/3)
  have g : 0 < ε := by unfold ε; positivity
  refine ⟨l,ε,i,g,min_le_left _ _,k,?_⟩
  filter_upwards [late_time p,seed_late p hz g] with t h a e b x w
  have s := (abs_lt.mp (a x)).1
  have j := (X.global_pi e 0).sup .v (t,x) h.1
  have u := pow_le_pow_left₀ i.le (k x w) p.n
  rw [Params.n,pow_mul |q z x|,sq_abs,←pow_mul,←Params.n] at u
  change ε ≤ seed p (.pair z hz) 1 0 .v (t,x) + fields e 0 .v (t,x)
  linarith [(abs_le.mp j).1,show ε ≤ l^p.n/3 from min_le_right _ _]

structure Late (p : Params) (r t : ℝ) : Prop where
  mem : t ∈ p.I
  time : t < p.T
  small : par p t ≤ 1
  rad : par p t ≤ r

theorem late (p : Params) (d : 0 < r) : ∀ᶠ t in 𝓝[<] p.T, Late p r t := by
  filter_upwards [late_time p,(par_lim p).eventually (Ioo_mem_nhdsGT d)] with t h a
  exact ⟨h.1,h.2.1,h.2.2.2,a.2.le⟩

theorem Late.fit (a : Late p r t) (v : |x-c| ≤ r) : p.ρ c (t,x) ≤ 2*r := by
  have h := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at h
  have i := par_pos a.time
  have q := i.trans_le a.rad
  rw [←sq_le_sq₀ (p.ρ_nn c _) (by positivity),Params.ρ_sq c (show (t,x) ∈ p.strip from a.mem)]
  simp only
  rw [←par_sq a.time.le]
  nlinarith [a.rad]

end Mirror

end Ricci5.Kummer.Terminal
