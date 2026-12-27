import Ricci5.ParabolicFiniteSlab

/-! An energy uniqueness test allowing a bounded lower-order coefficient.
The interval is partitioned solely for this estimate. There is no
smallness condition on the final time. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
namespace Ricci5.Parabolic

theorem zero_of_local_energy_growth {T D : ℝ} (hD : 0≤D)
    {F : ℝ → ℝ} (con : ContinuousOn F (Icc 0 T)) (nn : ∀ t, 0≤F t) (init : F 0=0)
    (growth : ∀ a b, 0≤a → a≤b → b≤T → ∀ M, (∀ r∈Icc a b, F r≤M) →
      F b-F a≤(b-a)*D*M) : ∀ t∈Icc (0:ℝ) T, F t=0 := by
  let h := 1/(D+1)
  have hp : 0<h := by unfold h; positivity
  have gain : h*D<1 := by
    rw [show h*D=D/(D+1) by unfold h; ring]
    exact (div_lt_one (by positivity : 0<D+1)).mpr (by linarith)
  have step (n : ℕ) : ∀ t∈Icc (0:ℝ) T, t≤n*h → F t=0 := by
    induction n with
    | zero =>
      intro t ht bound
      simp only [Nat.cast_zero,zero_mul] at bound
      exact (congrArg F (le_antisymm bound ht.1)).trans init
    | succ n ih =>
      intro t ht bound
      by_cases earlier : t≤n*h
      · exact ih t ht earlier
      let a := (n:ℝ)*h
      have nz : 0≤a := by unfold a; positivity
      have at' : a≤t := le_of_not_ge earlier
      have z := ih a ⟨nz,at'.trans ht.2⟩ le_rfl
      have sub := Icc_subset_Icc nz ht.2
      obtain ⟨s,hs,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr at') (con.mono sub)
      have b := growth a s nz hs.1 (hs.2.trans ht.2) (F s)
        (fun r hr => mx (show r∈Icc a t from ⟨hr.1,hr.2.trans hs.2⟩))
      have short : s-a≤h := by
        rw [Nat.cast_succ,add_mul,one_mul] at bound
        unfold a
        linarith [hs.2]
      have g := (mul_le_mul_of_nonneg_right short hD).trans_lt gain
      have van : F s≤0 := by
        by_contra! p
        linarith [mul_lt_mul_of_pos_right g p]
      exact le_antisymm ((show F t≤F s from mx (show t∈Icc a t from ⟨at',le_rfl⟩)).trans van) (nn t)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/h)
  exact fun t ht => step n t ht (ht.2.trans ((div_lt_iff₀ hp).mp hn).le)

end Ricci5.Parabolic
