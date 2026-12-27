import Ricci5.KummerA3WeightRatio

/-! # Convergence of the weight for any family of rescaled points -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
open LogScale
variable {D : ℕ → Type*} {s : Scales D} {C : ℝ}
variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {x y : ∀ i, D (m i)}
variable {r t b : ι → ℝ} {ρ w : ℝ}

theorem frozen_weight
    (ha : Tendsto (fun i => s.a (m i) (y i) / s.a (m i) (x i)) l (𝓝 1))
    (hA : Tendsto (fun i => s.A (m i) (y i) / s.A (m i) (x i)) l (𝓝 1))
    (hr : ∀ i, 0 ≤ r i) (ht : ∀ i, 0 ≤ t i) (hw : 0 < w)
    (h : Tendsto (fun i => (s.a (m i) (y i) + t i) / (s.a (m i) (x i) + r i)) l (𝓝 w)) :
    Tendsto (fun i => s.ω (m i) (y i) (t i) / s.ω (m i) (x i) (r i)) l (𝓝 (w ^ (-s.σ))) := by
  have v := hA.mul ((ha.div h hw.ne').rpow_const (p:=s.σ) (Or.inl (by positivity)))
  rw [one_mul,one_div,←Real.rpow_neg_eq_inv_rpow] at v
  exact v.congr fun i => (weight_ratio (s:=s) (n:=m i) (u:=x i) (v:=y i) (hr i) (ht i)).symm

theorem weight_freezes (hc : 0 ≤ C) (hm : Tendsto m l atTop)
    (p : ∀ᶠ i in l, s.Connects s.a C (m i) (x i) (y i))
    (hr : ∀ i, 0 ≤ r i) (ht : ∀ i, 0 ≤ t i) (hw : 0 < w)
    (h : Tendsto (fun i => (s.a (m i) (y i) + t i) / (s.a (m i) (x i) + r i)) l (𝓝 w)) :
    Tendsto (fun i => s.ω (m i) (y i) (t i) / s.ω (m i) (x i) (r i)) l (𝓝 (w ^ (-s.σ))) :=
  frozen_weight (frozen _ hc hm p) (frozen_A hc hm p) hr ht hw h

theorem flat_weight
    (ha : Tendsto (fun i => s.a (m i) (y i) / s.a (m i) (x i)) l (𝓝 1))
    (hA : Tendsto (fun i => s.A (m i) (y i) / s.A (m i) (x i)) l (𝓝 1))
    (hr : ∀ i, 0 ≤ r i) (ht : ∀ i, 0 ≤ t i) (hp : 0 < ρ) (hw : 0 < w)
    (ba : Tendsto (fun i => s.a (m i) (x i) / b i) l (𝓝 0))
    (br : Tendsto (fun i => r i / b i) l (𝓝 ρ))
    (bt : Tendsto (fun i => t i / b i) l (𝓝 w)) :
    Tendsto (fun i => s.ω (m i) (y i) (t i) / s.ω (m i) (x i) (r i)) l
      (𝓝 ((w / ρ) ^ (-s.σ))) := by
  apply frozen_weight ha hA hr ht (div_pos hw hp)
  have pb : ∀ᶠ i in l, b i ≠ 0 := by
    filter_upwards [br.eventually (lt_mem_nhds hp)] with i h
    exact fun e => by simp [e] at h
  have lim := ((ha.mul ba).add bt).div (ba.add br) (by simpa using hp.ne')
  rw [mul_zero,zero_add,zero_add] at lim
  refine lim.congr' (pb.mono fun i hi => ?_)
  simp only [Pi.div_apply]
  rw [←mul_div_assoc,div_mul_cancel₀ _ (s.pos _ _).ne',←add_div,←add_div,
    div_div_div_cancel_right₀ hi]

end Scales

end Ricci5.Kummer.MovingCap
