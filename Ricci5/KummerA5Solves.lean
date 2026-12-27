import Ricci5.KummerA5Flat

/-! # Uniqueness of the finite adjustment from the weighted solution class -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c M N : ℝ} {f g : Fn} {U V : Jet}

theorem Initial.sub (a : Initial p b U) (d : Initial p b V) : Initial p b (U-V) :=
  (modes p b).sub_mem a d
theorem Initial.add (a : Initial p b U) (d : Initial p b V) : Initial p b (U+V) :=
  (modes p b).add_mem a d
theorem Initial.smul (a : Initial p b U) (r : ℝ) : Initial p b (r • U) :=
  (modes p b).smul_mem _ a

theorem synth_smooth (p : Params) (b : Pattern) (v : Coeff p) :
    ContDiff ℝ ∞ (synth p b v) := by
  change ContDiff ℝ ∞ (fun x => ∑ i : Fin (p.k+1), v i * b.mode i x)
  apply ContDiff.sum; intro i _
  unfold Pattern.mode; fun_prop

theorem LocalU.final_slice (a : LocalU p c U p.w M) :
    ∀ᶠ x in 𝓝[>] c, |U .v (p.T,x)| ≤ M * (x-c)^p.w := by
  filter_upwards [Ioo_mem_nhdsGT (show c < c+p.R by linarith [p.radius.1])] with x l
  have d := sub_pos.mpr l.1
  have e : p.ρ c (p.T,x) = x-c := by simp [Params.ρ,Real.sqrt_sq d.le]
  have y : Centre p c (p.T,x) := ⟨p.last,e.symm ▸ d,by rw [e]; linarith [l.2]⟩
  simpa only [e,deg,sub_zero] using (a y).sup .v _ y.self

theorem eliminate (v : Coeff p) (a : LocalU p b.center U p.w M)
    (d : ∀ i, EqOn (U i) (bundle p (fourier p b v) i) p.strip) : v = 0 := by
  have f : (fun x => U .v (p.T,x)) = synth p b v :=
    (funext (fun x => d .v (show (p.T,x) ∈ p.strip from p.last))).trans (fourier_final _ _ _)
  apply (table_bijective p b.atCenter).1
  ext j; rw [map_zero,Pi.zero_apply,table_deriv]
  apply zero_jet (w:=p.w) (C:=M) (lt_of_le_of_lt
    (show (j.val:ℝ) ≤ p.k by exact_mod_cast (show j.val ≤ p.k by omega)) p.k_lt)
    (synth_smooth _ _ _)
  rw [←f]; exact a.final_slice

theorem vanishes (w : Forward p U) (i : Initial p b U) (h : EqOn (heat p U) 0 p.strip)
    (l : LocalU p b.center U p.w M) : ∀ j, EqOn (U j) 0 p.strip := by
  obtain ⟨v,t⟩ := i.admits
  have k := w.unique (fourier_forward p b v) t (by rw [heat_bundle]; exact h)
  have e := eliminate v l k
  subst v
  intro j x s
  rw [k j s,map_zero]; cases j <;> simp [bundle]

theorem Solves.unique (u : Solves p b f U) (v : Solves p b g V) (h : EqOn f g p.strip) :
    ∀ j, EqOn (U j) (V j) p.strip := by
  obtain ⟨M,_,a⟩ := u.regular.localU
  obtain ⟨N,_,d⟩ := v.regular.localU
  have k : LocalU p b.center (U-V) p.w (M+N) :=
    fun _ l => (a _ b.atCenter l).sub (d _ b.atCenter l)
  have z := vanishes (u.regular.forward.sub v.regular.forward) (u.initial.sub v.initial)
    (fun x s => by rw [heat_sub,Pi.sub_apply,u.pde s,v.pde s,h s,sub_self]; rfl) k
  intro j x s; exact sub_eq_zero.mp (z j s)

theorem Solves.eq_adjusted (u : Solves p b f U) (a : Datum p b f) :
    ∀ j, EqOn (U j) (adjusted p b f j) p.strip :=
  u.unique a.solves (fun _ _ => rfl)

end Ricci5.Kummer.Terminal
