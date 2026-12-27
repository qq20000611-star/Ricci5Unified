import Ricci5.FlatHeatMaximum

/-! Scalar parabolic comparison on the full (unbounded) axial line, for
upper-bounded subsolutions. Only left-hand time information is used at
the final face. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatHeat

theorem axial_maximum {c s T M K : ℝ} (hc : 0≤c) (ht : s≤T)
    {f ft fz fzz : ℝ → ℝ → ℝ}
    (con : ContinuousOn f.uncurry (Icc s T ×ˢ (univ : Set ℝ)))
    (bd : ∀ t∈Icc s T, ∀ z, f t z≤M) (initial : ∀ z, f s z≤K)
    (time : ∀ t∈Ioc s T, ∀ z, HasDerivAt (fun τ => f τ z) (ft t z) t)
    (first : ∀ t∈Ioc s T, ∀ z, HasDerivAt (f t) (fz t z) z)
    (second : ∀ t∈Ioc s T, ∀ z, HasDerivAt (fz t) (fzz t z) z)
    (pde : ∀ t∈Ioc s T, ∀ z, ft t z≤c*fzz t z) (x : ℝ) : f T x≤K := by
  have pert (ε : ℝ) (he : 0<ε) : f T x≤K+ε*(1+x^2+(2*c+1)*(T-s)) := by
    let Z := 1+|x|+|M-K|/ε
    have one : 1≤Z := by dsimp [Z]; linarith [div_nonneg (abs_nonneg (M-K)) he.le,abs_nonneg x]
    have shell : |x|≤Z := by dsimp [Z]; linarith [div_nonneg (abs_nonneg (M-K)) he.le]
    have large : M-K≤ε*Z^2 := by
      have t1 : |M-K|/ε≤Z := by dsimp [Z]; linarith [abs_nonneg x]
      have t2 := (div_le_iff₀ he).mp t1
      have t3 : Z≤Z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤Z by linarith)]
      nlinarith [le_abs_self (M-K),mul_le_mul_of_nonneg_left t3 he.le]
    let box' := Icc s T ×ˢ Icc (-Z) Z
    let g := fun p : ℝ×ℝ => f p.1 p.2-(K+ε*(1+p.2^2+(2*c+1)*(p.1-s)))
    have cont : ContinuousOn g box' := by
      exact (con.mono (prod_mono_right (subset_univ _))).sub (by fun_prop)
    have mem : (T,x)∈box' := ⟨⟨ht,le_rfl⟩,abs_le.mp shell⟩
    by_contra! fail
    have hp : 0<g (T,x) := sub_pos.mpr fail
    obtain ⟨⟨t,z⟩,hi,top⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(T,x),mem⟩ cont
    have high := hp.trans_le (top mem)
    change 0<f t z-(K+ε*(1+z^2+(2*c+1)*(t-s))) at high
    have times : t∈Icc s T := hi.1
    have penalty : 0≤(2*c+1)*(t-s) := mul_nonneg (by linarith) (sub_nonneg.mpr times.1)
    have htime : t∈Ioc s T := by
      refine ⟨lt_of_le_of_ne times.1 ?_,times.2⟩
      intro eqn; subst t; simp at high
      linarith [initial z,mul_nonneg he.le (sq_nonneg z)]
    have interior : z∈Ioo (-Z) Z := by
      have prohibit (hz : z^2=Z^2) : False := by
        rw [hz] at high
        linarith [bd t times z,mul_nonneg he.le penalty]
      exact ⟨lt_of_le_of_ne hi.2.1 (fun h => prohibit (by rw [←h,neg_sq])),
        lt_of_le_of_ne hi.2.2 (fun h => prohibit (by rw [h]))⟩
    have dt : HasDerivAt (fun τ => g (τ,z)) (ft t z-ε*(2*c+1)) t := by
      have d := (((((hasDerivAt_id t).sub_const s).const_mul (2*c+1)).const_add (1+z^2)).const_mul ε).const_add K
      simpa [g] using! (time t htime z).sub d
    have sign : 0≤ft t z-ε*(2*c+1) := by
      rw [←dt.deriv]
      exact past_derivative htime.1 dt.differentiableAt (fun τ hτ => top
        (show (τ,z)∈box' from ⟨⟨hτ.1,hτ.2.trans times.2⟩,hi.2⟩))
    have step (y : ℝ) : HasDerivAt (fun q => g (t,q)) (fz t y-ε*(2*y)) y := by
      have d := (((((hasDerivAt_id y).pow 2).const_add 1).add_const ((2*c+1)*(t-s))).const_mul ε).const_add K
      simpa [g] using! (first t htime y).sub d
    have D : deriv (fun q => g (t,q))=fun y => fz t y-ε*(2*y) := funext fun y => (step y).deriv
    have d2 : HasDerivAt (fun y => fz t y-ε*(2*y)) (fzz t z-ε*2) z := by
      simpa using! (second t htime z).sub (((hasDerivAt_id z).const_mul 2).const_mul ε)
    have peak : IsLocalMax (fun y => g (t,y)) z := by
      filter_upwards [isOpen_Ioo.mem_nhds interior] with y hy
      exact top (show (t,y)∈box' from ⟨hi.1,⟨hy.1.le,hy.2.le⟩⟩)
    have neg := FlatCone.line_second_nonpos peak (step z).continuousAt
    rw [D,d2.deriv] at neg
    nlinarith [pde t htime z,mul_nonpos_of_nonneg_of_nonpos hc neg]
  have lim : Tendsto (fun ε : ℝ => K+ε*(1+x^2+(2*c+1)*(T-s))) (𝓝[>] 0) (𝓝 K) := by
    have cc : Continuous (fun ε : ℝ => K+ε*(1+x^2+(2*c+1)*(T-s))) := by fun_prop
    simpa using! ((cc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with ε he using pert ε he

end Ricci5.Kummer.FlatHeat
