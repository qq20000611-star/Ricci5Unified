import Ricci5.KummerA4Minima
import Ricci5.KummerA5BaseForcing

/-! # Moving full solution estimates between radii and across the period seam -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {U : Jet} {D : Set Point} {u : Point}
  {r s q M K α : ℝ}

theorem cyl_self (i : u ∈ p.strip) (h : 0 < r) : u ∈ cyl p u r :=
  ⟨i,by simpa,by simp,by simp [sq_nonneg]⟩

theorem cyl_inc (p : Params) (u : Point) (h : 0 ≤ r) (e : r ≤ s) : cyl p u r ⊆ cyl p u s :=
  fun _ i => ⟨i.1,i.2.1.trans_le e,i.2.2.1,i.2.2.2.trans (pow_le_pow_left₀ h e _)⟩

theorem Full.reweight (h : Full D U p.α p.n s M) (m : 0 ≤ M) (d : 0 < r)
    (u : 0 ≤ s) (k : 1 ≤ K) (e : s ≤ K*r) :
    Full D U p.α p.n r (K^p.n*M) := by
  have v := zero_le_one.trans k
  have i : (4:ℝ) ≤ p.n := by exact_mod_cast p.n_ge
  have a := p.holder.pos
  have b := p.holder.lt
  have l (x : ℝ) (p₁ : 0 ≤ x) (p₂ : x ≤ p.n) : M*s^x ≤ K^p.n*M*r^x := by
    have z := Real.rpow_le_rpow u e p₁
    rw [Real.mul_rpow v d.le] at z
    apply (mul_le_mul_of_nonneg_left z m).trans
    rw [←mul_assoc,mul_comm M,←Real.rpow_natCast]
    gcongr
  have g := l (p.n-2-p.α) (by linarith) (by linarith)
  exact ⟨fun j => (h.sup j).mono (l _ (by linarith [deg_le j]) (by linarith [deg_nn j])),
    h.hess.mono g,h.rate.mono g,h.tick.mono g⟩

theorem GlobalU.weight (h : GlobalU p U M) (q : ℝ) : Full p.strip U p.α q 1 M := by
  exact ⟨fun i => by simpa using h.sup i,by simpa using h.hess,
    by simpa using h.rate,by simpa using h.tick⟩

theorem Full.translate {t x a : ℝ} (h : Full (cyl p (t,x) s) U α q r M)
    (e : ∀ j, ∀ t ∈ p.I, Function.Periodic (fun y => U j (t,y)) a) :
    Full (cyl p (t,x+a) s) U α q r M := by
  let F : Point → Point := fun u => (u.1,u.2-a)
  have i : MapsTo F (cyl p (t,x+a) s) (cyl p (t,x) s) := by
    intro u j
    exact ⟨j.1,by simpa only [F,sub_add_eq_sub_sub,sub_right_comm u.2 a x] using j.2.1,j.2.2⟩
  have l (j) {u} (k : u ∈ cyl p (t,x+a) s) : U j u = U j (F u) :=
    (e j u.1 k.1).sub_eq u.2 |>.symm
  have b (u v : Point) : distP (F u) (F v) = distP u v := by
    simp only [distP,F,sub_sub_sub_cancel_right]
  constructor
  · intro j u k
    rw [l j k]; exact h.sup j _ (i k)
  · intro u k v y g d f
    rw [l _ k,l _ y]; exact h.hess (i k) (i y) d ((b u v).trans_le f)
  · intro u k v y g d f
    rw [l _ k,l _ y]; exact h.rate (i k) (i y) d ((b u v).trans_le f)
  intro u k v y g d f w
  rw [l _ k,l _ y]; exact h.tick (i k) (i y) d f (by simp [F,w])

theorem core_bounds (p : Params) (b : Pattern) :
    ∃ M : ℝ, 0 < M ∧ ∀ e : Errors p b, ‖e‖ ≤ 1 → ∀ i : Fin 2,
      GlobalU p (corePair e i) M ∧ BothU p b (corePair e i) p.n M := by
  obtain ⟨K,h,a,l⟩ := (seed_background p b 1).bounds
  refine ⟨K+1,by positivity,fun e w i => ⟨?_,?_⟩⟩
  · exact Full.add (a i) (Full.mono (X.global_pi e i) zero_lt_one w)
  exact BothU.add (l i) fun c s _ u =>
    ((X.near_pi e i).mono w c s u).lower u.pos u.dup zero_le_one p.n_lt.le

end Ricci5.Kummer.Terminal
