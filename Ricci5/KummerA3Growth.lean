import Ricci5.KummerA3Caloric
import Ricci5.KummerA3Liouville

/-! # End weights, the fixed interior estimate and the classical operator -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N] [BorelSpace N] [SecondCountableTopology N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {b : Atlas N W E} {J : Set ℝ} {g : ℝ × ℝ × N → W}
variable {σ B : ℝ}

def Growth (a : End N) (b : Atlas N W E) (J : Set ℝ)
    (g : ℝ × ℝ × N → W) (σ B : ℝ) : Prop :=
  ∀ t ∈ J, ∀ z x, ‖b.u (g (t,z,x))‖ ≤ B * a.R x ^ (-σ)

omit [BorelSpace N] [SecondCountableTopology N] in
theorem Growth.finite {s : ℝ} (hs : s ≤ 0) (pos : 0 < σ) (hB : 0 ≤ B)
    (exhaust : ∀ r, IsCompact {x | a.R x ≤ r}) (q : b.Caloric (Icc s 0) g)
    (init : ∀ z x, b.u (g (s,z,x)) = 0) (h : Growth a b (Icc s 0) g σ B)
    (z : ℝ) (x : N) : b.u (g (0,z,x)) = 0 := by
  refine q.finite hs init ⟨B^2,?_⟩ ?_ z x
  · intro t ht y v
    refine pow_le_pow_left₀ (norm_nonneg _) ((h t ht y v).trans ?_) 2
    exact mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos
      (a.core v) (neg_nonpos.mpr pos.le))
  · intro ε he
    have lim : Tendsto (fun r : ℝ => (B * r ^ (-σ))^2) atTop (𝓝 0) := by
      simpa using! ((tendsto_rpow_neg_atTop pos).const_mul B).pow 2
    obtain ⟨r,hr⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds he))
    refine ⟨_,exhaust r,?_⟩
    intro t ht y v hv
    exact (pow_le_pow_left₀ (norm_nonneg _) (h t ht y v) 2).trans
      (hr _ (le_of_not_ge hv)).le

/-- The fixed local interior estimate at scale R and identification of
    the differential operator on smooth fields. The slice graph is not
    the closed L² graph. Membership of the differences in that graph
    is proved separately using the commutator. -/
structure Interior (b : Atlas N W E) (M : Operator a E) (σ : ℝ) where
  K : ℝ
  constant : 0 ≤ K
  near : N → Set N
  comparable : ∀ x, ∀ y ∈ near x, a.R x / 2 ≤ a.R y
  bound : ∀ {g}, b.Caloric (Iic 0) g → ∀ t ≤ 0, ∀ z x F,
    (∀ r ∈ Icc (t - a.R x ^ 2) t, ∀ w, |w-z| ≤ a.R x → ∀ y ∈ near x,
      ‖b.u (g (r,w,y))‖ ≤ F) →
    ‖b.dt (g (t,z,x))‖ + ‖b.dzz (g (t,z,x))‖ ≤ K * F / a.R x ^ 2
  smooth : ∀ {g B}, b.Caloric (Iic 0) g → Growth a b (Iic 0) g σ B →
    ∀ t ≤ 0, ∀ z, M.slice (fun x => b.u (g (t,z,x)))
      (fun x => b.lap x (g (t,z,x)) + b.V x (b.u (g (t,z,x))))

namespace Interior
variable (i : Interior b M σ) (q : b.Caloric (Iic 0) g) (h : Growth a b (Iic 0) g σ B)

def field (i : Interior b M σ) (q : b.Caloric (Iic 0) g)
    (h : Growth a b (Iic 0) g σ B) : PointHeat M b.c 0 where
  val t z x := b.u (g (t,z,x))
  time t z x := b.dt (g (t,z,x))
  axial t z x := b.dz (g (t,z,x))
  axial₂ t z x := b.dzz (g (t,z,x))
  con t ht z := q.cont ht z _
  ct t ht z := q.cont ht z _
  cz t ht z := q.cont ht z _
  czz t ht z := q.cont ht z _
  dt := q.time
  dz := q.axial
  dzz := q.twice
  slice t ht z := by
    constructor
    convert i.smooth q h t ht z using 1
    funext x
    exact sub_eq_zero.mp (q.pde t ht z x)

include i q h
omit [BorelSpace N] [SecondCountableTopology N] in
theorem scaled (pos : 0 < σ) (hB : 0 ≤ B) (t : ℝ) (ht : t ≤ 0) (z : ℝ) (x : N) :
    ‖b.dt (g (t,z,x))‖ + ‖b.dzz (g (t,z,x))‖ ≤
      envelope a σ (i.K * B * 2^σ) x := by
  have R := one_pos.trans_le (a.core x)
  calc
    _ ≤ i.K * (B * (a.R x/2)^(-σ)) / a.R x^2 := by
      apply i.bound q t ht
      intro r hr w _ y hy
      exact (h r (hr.2.trans ht) w y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (i.comparable x y hy)
          (neg_nonpos.mpr pos.le)) hB)
    _ = _ := by
      unfold envelope
      rw [Real.div_rpow R.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul,neg_add,Real.rpow_add R,Real.rpow_neg R.le,Real.rpow_neg R.le,
        Real.rpow_two]
      ring

omit [BorelSpace N] [SecondCountableTopology N] in
theorem estimates (pos : 0 < σ) (hB : 0 ≤ B) :
    PointHeat.Estimates (i.field q h) σ (i.K * B * 2^σ) := by
  have := i.constant
  refine ⟨pos,by positivity,?_,?_⟩
  · exact fun t ht z x => (le_add_of_nonneg_right (norm_nonneg _)).trans
      (i.scaled q h pos hB t ht z x)
  · exact fun t ht z x => (le_add_of_nonneg_left (norm_nonneg _)).trans
      (i.scaled q h pos hB t ht z x)

theorem ancient [a.μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] (k : Kernel M σ ι)
    (pos : 0 < σ) (hB : 0 ≤ B)
    (lim : ∀ j, Orthogonal a (k.Z j) (fun x => b.u (g (0,0,x))))
    (z : ℝ) (x : N) : b.u (g (0,z,x)) = 0 :=
  congrFun (ancient_liouville k b.positive (i.estimates q h pos hB) h lim 0 le_rfl z) x

end Interior

end Core
end Ricci5.Kummer.MovingCap
