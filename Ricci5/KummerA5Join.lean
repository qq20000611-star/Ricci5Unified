import Ricci5.KummerA5Old

/-! # Putting the near and far sums together and returning to every physical cylinder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {c M r s q α : ℝ} {f : Fn} {V : Chain} {n : ℕ} {D : Set Point} {U : Jet}

theorem Strong.assembly (a : Strong p c f M) (e : Input₁ p c p.base f M) (n : ℕ)
    (V : Chain) (j : ℕ) (h : j ≤ 2) :
    EqOn ((old p f V n + recent p f n) j) (chain (tuned p f V) j)
      (patch p c (level p n)) := by
  intro u l
  have z : flow p f j u = pastSum p f n j u + recent p f n j u := by
    rcases h.eq_or_lt with rfl|k
    · apply flow_split
      apply (summable_nat_add_iff n).mp
      have x := a.fine_value l (by decide) (le_refl 2)
      simp only [Nat.cast_ofNat,show 2+p.α-2 = p.α by ring] at x
      have d := level_pos p n
      simp only [Nat.add_comm _ n,scale_add p.base n]
      exact (geo_paid d p.holder.pos (a.amp_nn d)
        (fun i => x _ (scale_pos d i) (scale_le d i))).1
    exact e.cut (level_le _ _) (by omega) l
  simp only [old,tuned_chain p f V j h,Pi.add_apply,z]
  ring

theorem at_levels (p : Params) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f V M}, Strong p c f M → Matched p c p.base f V M → ∀ n,
      Full (patch p c (level p n)) (tuned p f V) p.α p.w (level p n) (C*M) := by
  obtain ⟨A,i,h⟩ := old_cost p c p.base
  obtain ⟨B,j,t⟩ := fine_cost p c
  have v := p.speed
  refine ⟨A+B+(1+p.a*(A+B)),by positivity,?_⟩
  intro f V M a e n
  have m := a.nn
  have b := ((h e n).add (t a e.input n)).congr (a.assembly e.input n V)
  have q := b.complete (level_pos p n) (by positivity)
    (a.boxes (level_pos _ n)) a.nn ((heat_tuned a.data V).mono Box.sub)
  exact q.mono (level_pos _ _) (le_of_eq (by ring))

theorem Full.scale_down (h : Full D U α q s M) (m : 0 ≤ M) (d : 0 < r)
    (u : 0 ≤ s) (e : s ≤ 2*r) (a : 0 ≤ α) (k : 2+α ≤ q) :
    Full D U α q r (2^q*M) := by
  have l (x : ℝ) (p₁ : 0 ≤ x) (p₂ : x ≤ q) : M*s^x ≤ 2^q*M*r^x := by
    have z := Real.rpow_le_rpow u e p₁
    rw [Real.mul_rpow (by norm_num) d.le] at z
    apply (mul_le_mul_of_nonneg_left z m).trans
    rw [←mul_assoc,mul_comm M]
    gcongr; norm_num
  have g := l (q-2-α) (by linarith) (by linarith)
  exact ⟨fun i => (h.sup i).mono (l _ (by linarith [deg_le i]) (by linarith [deg_nn i])),
    h.hess.mono g,h.rate.mono g,h.tick.mono g⟩

theorem terminal_estimate (p : Params) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f V M}, Strong p c f M → Matched p c p.base f V M →
      LocalU p c (tuned p f V) p.w (C*M) := by
  obtain ⟨A,d,h⟩ := at_levels p c
  refine ⟨(2^p.w*A)*2^p.w,by positivity,?_⟩
  intro f V M a e
  have m := a.nn
  rw [mul_right_comm]
  apply local_of_boxes (by positivity)
  intro r v b
  obtain ⟨n,t,l⟩ := choose_level v (b.trans p.base_two)
  rw [mul_assoc]
  exact ((h a e n).restrict (show patch p c r ⊆ patch p c (level p n)
    from fun _ u => u.inc t)).scale_down (by positivity) v (level_pos _ _).le l.le
      p.holder.pos.le (by linarith [p.large,p.holder.lt])

end Ricci5.Kummer.Terminal
