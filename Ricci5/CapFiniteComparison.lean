import Ricci5.CapAxialMaximum

/-! Finite-time comparison on a noncompact fibre times the axial line.
Uniform decay at transverse infinity localizes a positive violation to a
compact set. No radial exhaustion with controlled derivatives is needed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapHeat
open FlatHeat
variable {X : Type*} [TopologicalSpace X]
abbrev ScalarProfile (X : Type*) := ℝ → ℝ → X → ℝ
def region (X : Type*) (s T : ℝ) : Set (ℝ × ℝ × X) :=
  Icc s T ×ˢ ((univ : Set ℝ) ×ˢ univ)

structure CoreSubsolution (f : ScalarProfile X) (s T c B : ℝ) where
  ft : ScalarProfile X
  fz : ScalarProfile X
  fzz : ScalarProfile X
  cont : ContinuousOn (fun p => f p.1 p.2.1 p.2.2) (region X s T)
  initial : ∀ z x, f s z x≤0
  bound : ∃ M, ∀ t∈Icc s T, ∀ z x, f t z x≤M
  decay : ∀ ε : ℝ, 0<ε → ∃ K : Set X, IsCompact K ∧
    ∀ t∈Icc s T, ∀ z x, x∉K → f t z x≤ε
  time : ∀ t∈Ioc s T, ∀ z x, HasDerivAt (fun τ => f τ z x) (ft t z x) t
  first : ∀ t∈Ioc s T, ∀ z x, HasDerivAt (fun y => f t y x) (fz t z x) z
  second : ∀ t∈Ioc s T, ∀ z x, HasDerivAt (fun y => fz t y x) (fzz t z x) z
  pde : ∀ t∈Ioc s T, ∀ z x, IsMaxOn (f t z) univ x → ft t z x≤c*fzz t z x+B*f t z x

variable {s T c B : ℝ} {f : ScalarProfile X}
theorem core_maximum (hc : 0≤c) (ht : s≤T) (h : CoreSubsolution f s T c 0)
    (x : ℝ) (w : X) : f T x w≤0 := by
  obtain ⟨M,bd⟩ := h.bound
  have pert (ε : ℝ) (he : 0<ε) : f T x w≤ε*(1+x^2+(2*c+1)*(T-s)) := by
    obtain ⟨K,compact,small⟩ := h.decay ε he
    let Z := 1+|x|+|M|/ε
    have one : 1≤Z := by dsimp [Z]; linarith [div_nonneg (abs_nonneg (M)) he.le,abs_nonneg x]
    have shell : |x|≤Z := by dsimp [Z]; linarith [div_nonneg (abs_nonneg (M)) he.le]
    have large : M≤ε*Z^2 := by
      have t1 : |M|/ε≤Z := by dsimp [Z]; linarith [abs_nonneg x]
      have t2 := (div_le_iff₀ he).mp t1
      have t3 : Z≤Z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤Z by linarith)]
      nlinarith [le_abs_self (M),mul_le_mul_of_nonneg_left t3 he.le]

    let box' := Icc s T ×ˢ (Icc (-Z) Z ×ˢ insert w K)
    let g := fun p : ℝ×ℝ×X => f p.1 p.2.1 p.2.2-ε*(1+p.2.1^2+(2*c+1)*(p.1-s))
    have cont : ContinuousOn g box' := by
      exact (h.cont.mono (prod_mono_right (prod_mono (subset_univ _) (subset_univ _)))).sub (by fun_prop)
    have mem : (T,x,w)∈box' := ⟨⟨ht,le_rfl⟩,abs_le.mp shell,mem_insert _ _⟩
    by_contra! fail
    have hp : 0<g (T,x,w) := sub_pos.mpr fail
    obtain ⟨⟨t,z,y⟩,hi,top⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (compact.insert w))).exists_isMaxOn ⟨(T,x,w),mem⟩ cont
    have high := hp.trans_le (top mem)
    change 0<f t z y-ε*(1+z^2+(2*c+1)*(t-s)) at high
    have times : t∈Icc s T := hi.1
    have penalty : 0≤(2*c+1)*(t-s) := mul_nonneg (by linarith) (sub_nonneg.mpr times.1)
    have contact : IsMaxOn (f t z) univ y := by
      intro v _
      change f t z v≤f t z y
      by_cases hv : v∈K
      · have b := top (show (t,z,v)∈box' from ⟨hi.1,hi.2.1,mem_insert_of_mem _ hv⟩)
        exact (sub_le_sub_iff_right (ε*(1+z^2+(2*c+1)*(t-s)))).mp b
      · linarith [small t times z v hv,mul_nonneg he.le penalty,mul_nonneg he.le (sq_nonneg z)]
    have htime : t∈Ioc s T := by
      refine ⟨lt_of_le_of_ne times.1 ?_,times.2⟩
      intro eqn; subst t; simp at high
      linarith [h.initial z y,mul_nonneg he.le (sq_nonneg z)]
    have interior : z∈Ioo (-Z) Z := by
      have prohibit (hz : z^2=Z^2) : False := by
        rw [hz] at high
        linarith [bd t times z y,mul_nonneg he.le penalty]
      exact ⟨lt_of_le_of_ne hi.2.1.1 (fun h => prohibit (by rw [←h,neg_sq])),
        lt_of_le_of_ne hi.2.1.2 (fun h => prohibit (by rw [h]))⟩
    have dt : HasDerivAt (fun τ => g (τ,z,y)) (h.ft t z y-ε*(2*c+1)) t := by
      have d := ((((hasDerivAt_id t).sub_const s).const_mul (2*c+1)).const_add (1+z^2)).const_mul ε
      simpa [g] using! (h.time t htime z y).sub d
    have sign : 0≤h.ft t z y-ε*(2*c+1) := by
      rw [←dt.deriv]
      exact past_derivative htime.1 dt.differentiableAt (fun τ hτ => top
        (show (τ,z,y)∈box' from ⟨⟨hτ.1,hτ.2.trans times.2⟩,hi.2⟩))
    have step (r : ℝ) : HasDerivAt (fun q => g (t,q,y)) (h.fz t r y-ε*(2*r)) r := by
      have d := ((((hasDerivAt_id r).pow 2).const_add 1).add_const ((2*c+1)*(t-s))).const_mul ε
      simpa [g] using! (h.first t htime r y).sub d
    have D : deriv (fun q => g (t,q,y))=fun r => h.fz t r y-ε*(2*r) := funext fun r => (step r).deriv
    have d2 : HasDerivAt (fun r => h.fz t r y-ε*(2*r)) (h.fzz t z y-ε*2) z := by
      simpa using! (h.second t htime z y).sub (((hasDerivAt_id z).const_mul 2).const_mul ε)
    have peak : IsLocalMax (fun r => g (t,r,y)) z := by
      filter_upwards [isOpen_Ioo.mem_nhds interior] with r hr
      exact top (show (t,r,y)∈box' from ⟨hi.1,⟨hr.1.le,hr.2.le⟩,hi.2.2⟩)
    have neg := FlatCone.line_second_nonpos peak (step z).continuousAt
    rw [D,d2.deriv] at neg
    nlinarith [h.pde t htime z y contact,mul_nonpos_of_nonneg_of_nonpos hc neg]
  have lim : Tendsto (fun ε : ℝ => ε*(1+x^2+(2*c+1)*(T-s))) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ)))).mul_const (1+x^2+(2*c+1)*(T-s))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with ε he using pert ε he

/-- A bounded potential can be absorbed without a smallness condition on the time interval. -/
theorem finite_core_maximum (hc : 0≤c) (ht : s≤T) (hB : 0≤B)
    (h : CoreSubsolution f s T c B) (z : ℝ) (x : X) : f T z x≤0 := by
  let m := fun t => Real.exp (-B*(t-s))
  have pos (t : ℝ) : 0<m t := Real.exp_pos _
  have le (t : ℝ) (h : t∈Icc s T) : m t≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (sub_nonneg.mpr h.1))
  have small (t : ℝ) (ht : t∈Icc s T) (r b : ℝ) (hb : 0≤b) (hr : r≤b) : m t*r≤b :=
    (mul_le_mul_of_nonneg_left hr (pos t).le).trans (mul_le_of_le_one_left hb (le t ht))
  let g := fun t z x => m t*f t z x
  have H : CoreSubsolution g s T c 0 := by
    refine { ft := fun t z x => m t*(h.ft t z x-B*f t z x)
             fz := fun t z x => m t*h.fz t z x
             fzz := fun t z x => m t*h.fzz t z x
             cont := ?_, initial := ?_, bound := ?_, decay := ?_
             time := ?_, first := ?_, second := ?_, pde := ?_ }
    · exact (show ContinuousOn (fun p : ℝ × ℝ × X => m p.1) (region X s T) by unfold m; fun_prop).mul h.cont
    · exact fun y v => mul_nonpos_of_nonneg_of_nonpos (pos s).le (h.initial y v)
    · obtain ⟨M,bd⟩ := h.bound
      exact ⟨max M 0,fun t ht y v => small t ht _ _ (le_max_right _ _) ((bd t ht y v).trans (le_max_left _ _))⟩
    · intro ε he
      obtain ⟨K,k,hd⟩ := h.decay ε he
      exact ⟨K,k,fun t ht y v hv => small t ht _ _ he.le (hd t ht y v hv)⟩
    · intro t ht y v
      have d : HasDerivAt m (m t*(-B)) t := by
        simpa [m] using! (((hasDerivAt_id t).sub_const s).const_mul (-B)).exp
      convert d.mul (h.time t ht y v) using 1
      ring
    · exact fun t ht y v => (h.first t ht y v).const_mul _
    · exact fun t ht y v => (h.second t ht y v).const_mul _
    · intro t ht y v peak
      have top : IsMaxOn (f t y) univ v := by
        intro w hw
        exact (mul_le_mul_iff_right₀ (pos t)).mp (peak hw)
      have p := mul_le_mul_of_nonneg_left (h.pde t ht y v top) (pos t).le
      linarith
  exact nonpos_of_mul_nonpos_right (core_maximum hc ht H z x) (pos T)

end Ricci5.Kummer.CapHeat
