import Ricci5.KummerA4Composition

/-! # A smaller terminal strip and radius preserving all norm parameters -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

/-- Restrict time at the bottom and decrease the axial radius only. -/
structure Short (p q : Params) : Prop where
  start : p.t₀ ≤ q.t₀
  last : q.T = p.T
  width : q.R ≤ p.R
  speed : q.a = p.a
  order : q.m = p.m
  holder : q.α = p.α
  gain : q.β = p.β
  aperture : q.κ = p.κ
  fit : (1+q.κ^2)*q.R^2 ≤ q.T-q.t₀

variable {q : Params}

theorem Short.times (e : Short p q) : q.I ⊆ p.I :=
  Icc_subset_Icc e.start e.last.le

theorem Short.strip (e : Short p q) : q.strip ⊆ p.strip := fun _ h => e.times h

theorem Short.holder_map (e : Short p q) {f : Fn} (a : Holder p f) : Holder q f := by
  obtain ⟨m,i,g⟩ := a
  exact ⟨m,i,by unfold GlobalF; rw [e.holder]; exact Source.restrict g e.strip⟩

theorem Short.path (e : Short p q) (a : Path p B z b) : Path q B z b :=
  ⟨by rw [e.last,a.terminal],fun _ i => (a.deriv _ (e.times i)).mono e.times⟩

theorem Short.drift (e : Short p q) (a : Drift p B G M) : Drift q B G M := by
  refine ⟨fun _ i => a.odd _ (e.strip i),fun _ i => a.per _ (e.times i),a.nn,
    a.bound.restrict e.strip,fun _ i => a.dx _ (e.times i),?_⟩
  unfold GlobalF; rw [e.holder]; exact Source.restrict a.slope e.strip

theorem shorten (p : Params) (a : 0 < r) :
    ∃ q : Params, Short p q ∧ q.R < r ∧ q.T-q.t₀ < r := by
  let δ := min (min p.R r) (min (p.T-p.t₀) 1) / 2
  have i := p.radius.1
  have h := sub_pos.mpr p.span
  have d : 0 < δ := by unfold δ; positivity
  have j : δ < min (min p.R r) (min (p.T-p.t₀) 1) := half_lt_self (by positivity)
  have m : 2*δ ≤ min (min p.R r) (min (p.T-p.t₀) 1) := by unfold δ; linarith
  simp only [lt_min_iff] at j
  have w := (le_min_iff.mp (le_min_iff.mp m).2).2
  let q := { p with
    t₀ := p.T-δ
    R := δ
    span := by linarith
    radius := ⟨d,j.2.2.le⟩ }
  have e : q.T-q.t₀ = δ := sub_sub_cancel _ _
  refine ⟨q,⟨by change p.t₀ ≤ p.T-δ; linarith [j.2.1],rfl,j.1.1.le,rfl,rfl,rfl,rfl,rfl,?_⟩,
    j.1.2,e.trans_lt j.1.2⟩
  rw [e]
  change (1+p.κ^2)*δ^2 ≤ δ
  have u := pow_le_pow_left₀ p.aperture.1.le p.aperture.2 2
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg δ)]

end Anchor

end Ricci5.Kummer.Terminal
