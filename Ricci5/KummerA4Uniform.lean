import Ricci5.KummerA4Full

/-! # Simultaneous Schauder bounds at the event and global gauge scales -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

def Data.factor (d : Data p hz) := max 1 (max d.m⁻¹ d.l⁻¹)

theorem Data.factor_ge (d : Data p hz) : 1 ≤ d.factor := le_max_left _ _

theorem Data.near_gauge (d : Data p hz) (a : (Pattern.pair z hz).atEvent c)
    (i : u ∈ p.strip) (v : p.ρ c u ≤ 2*d.r) : p.ρ c u ≤ d.factor * σ p z u := by
  have k := (d.near.both c a).gauge u i v
  calc
    _ ≤ d.m⁻¹ * σ p z u := by rw [←div_eq_inv_mul,le_div_iff₀ d.near.gap,mul_comm]; exact k
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (σ_nn _ _ _)

theorem Data.far_gauge (d : Data p hz) (i : u ∈ p.strip) (v : u.2 ∈ away z d.r) :
    1 ≤ d.factor * σ p z u := by
  have k : d.l ≤ σ p z u := by
    refine (d.sep _ v).trans ?_
    rw [←sq_le_sq₀ (abs_nonneg _) (σ_nn _ _ _),sq_abs,σ_sq z i]
    exact le_add_of_nonneg_right (sub_nonneg.mpr i.2)
  calc
    1 ≤ d.l⁻¹ * σ p z u := by rw [←div_eq_inv_mul,le_div_iff₀ d.far,one_mul]; exact k
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (σ_nn _ _ _)

structure Bounds (d : Data p hz) (C : ℝ) : Prop where
  pos : 0 < C
  both : ∀ e : Errors p (.pair z hz), ‖e‖ ≤ 1 → ∀ i, BothU p (.pair z hz) (corePair e i) p.n C
  full : ∀ t, d.Ready t → ∀ e : Errors p (.pair z hz), ‖e‖ ≤ 1 → ∀ x i,
    Full (cyl p (t,x) (p.κ*σ p z (t,x))) (corePair e i) p.α p.n (σ p z (t,x)) C

theorem Data.bounds (d : Data p hz) : ∃ C, Bounds d C := by
  obtain ⟨M,i,b⟩ := core_bounds p (.pair z hz)
  have k : 1 ≤ d.factor^p.n := one_le_pow₀ d.factor_ge
  have v := mul_le_mul_of_nonneg_right k i.le
  rw [one_mul] at v
  refine ⟨d.factor^p.n*M,i.trans_le v,fun e w j => ((b e w j).2).mono v,?_⟩
  intro t h e w x j
  obtain ⟨y,f,n,rfl⟩ := circle_repr x
  have a : (t,y) ∈ p.strip := h.mem
  have g : σ p z (t,y+n • (2*Real.pi)) = σ p z (t,y) := (σ_circ p z t).zsmul n y
  rw [g]
  apply Full.translate _ (fun s t m => (core_period e j s t m).zsmul n)
  have v₁ := σ_pos z (u:=(t,y)) h.time
  rcases dichotomy hz d.r f with ⟨c,l,k⟩|k
  · have m := h.centre k
    have q := ((b e w j).2 c l m).reweight i.le v₁ m.pos.le d.factor_ge
      (d.near_gauge l a (h.fit k))
    exact q.restrict (cyl_inc _ _ (mul_pos p.aperture.1 v₁).le
      (mul_le_mul_of_nonneg_left (σ_le p l _) p.aperture.1.le))
  exact (((b e w j).1.weight p.n).reweight i.le v₁ zero_le_one d.factor_ge
    (d.far_gauge a k)).restrict (fun _ s => s.1)

end Mirror

end Ricci5.Kummer.Terminal
