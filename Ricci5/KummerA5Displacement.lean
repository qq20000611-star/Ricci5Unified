import Ricci5.KummerA5Track

/-! # Separate estimates on the seed root and the correction-induced displacement -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x d m M r : ℝ}

theorem even_gap (p : Params) : p.w - (p.n:ℝ) = 1+p.β := by
  unfold Params.w Params.k; push_cast; ring

theorem seed_location (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] 0,
      |track (0 : Errors p b) c x r - x| ≤ C*r^(gain b) := by
  obtain ⟨d,m,u,_,l,h⟩ := stable_view a z 0
  have w := show 1 ≤ |x|+1 by linarith [abs_nonneg x]
  obtain ⟨A,k,t⟩ := seed_rate p a w 0 (j:=0) (by decide)
  refine ⟨A/m,by positivity,?_⟩
  filter_upwards [h _ u le_rfl,charts p c w] with r y j
  have e := (y (0 : Errors p b) (by simp)).1
  have s := e.track_spec l
  have v := e.slope x (self_segment _ u.le) _ s.1
  rw [s.2.1,zero_sub,abs_neg] at v
  have g := t (j 1 (by simp) x (by linarith))
  rw [(model_root a z).1,sub_zero] at g
  rw [div_mul_eq_mul_div,le_div_iff₀ l,mul_comm _ m]
  exact v.trans g

theorem relative_location (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (l : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M →
      |track e c x r - track (0 : Errors p b) c x r| ≤ C*M*r^((1:ℝ)+p.β) := by
  obtain ⟨d,m,u,t,n,h⟩ := stable_view a z M
  have w := show 1 ≤ |x|+1 by linarith [abs_nonneg x]
  let B := (|x|+1+1)^p.w
  have k : 0 < B := by unfold B; positivity
  refine ⟨B/m,by positivity,?_⟩
  filter_upwards [h _ u le_rfl,charts p c w] with r y j e i
  have f := (y (0 : Errors p b) (by simpa)).1
  have s := f.track_spec n
  have g := (y e i).1.track_spec n
  have v := f.slope _ s.1 _ g.1
  rw [s.2.1,sub_zero] at v
  have t₁ := in_segment.mp g.1
  have h₁ := abs_sub_le (track e c x r) x 0
  rw [sub_zero,sub_zero] at h₁
  have t₂ := j 1 (by simp) (track e c x r) (by linarith)
  have q := correction_rate t₂ a e i 0 (j:=0) (by decide)
  have z₁ : view e c 0 0 r 1 (track e c x r) = 0 := g.2.1
  rw [z₁,zero_sub,abs_neg,Params.d_zero,even_gap,Nat.cast_zero,sub_zero] at q
  apply le_of_mul_le_mul_left _ n
  exact (v.trans q).trans_eq (by change M*B*_ = _; field_simp)

theorem physical_displacement (a : b.atEvent c) (z : x ∈ rootsH p.a p.n) (l : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝[>] 0,
      |crossing (0 : Errors p b) c x r - (c+r*x)| ≤ C*r^(gain b+1) ∧
      ∀ e : Errors p b, ‖e‖ ≤ M →
        |crossing e c x r - crossing (0 : Errors p b) c x r| ≤ C*M*r^((2:ℝ)+p.β) := by
  obtain ⟨A,g,t⟩ := seed_location a z
  obtain ⟨B,k,h⟩ := relative_location a z l
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [t,h,self_mem_nhdsWithin] with r v w d
  have j : 0 < r := d
  constructor
  · rw [crossing,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos j,pow_succ]
    apply (mul_le_mul_of_nonneg_left v j.le).trans
    rw [mul_comm, mul_assoc]; gcongr; linarith
  intro e i
  rw [crossing,crossing,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos j,
    show (2:ℝ)+p.β = (1+p.β)+1 by ring,Real.rpow_add j,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_left (w e i) j.le).trans
  rw [mul_comm, mul_assoc (B*M)]; gcongr; linarith

end Ricci5.Kummer.Terminal
