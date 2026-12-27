import Ricci5.FlatHeatBarrier

/-! Weighted heat comparison on the punctured four-dimensional normal
ball times the full real axis. The outer, initial, and growth bounds
enter independently, so a zero initial condition gives a sharp estimate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.FlatHeat
open Hopf FlatCone

/-- Hypotheses only on the punctured cylinder, including the lateral and
initial traces. No extension of the solution across the axis is imposed. -/
structure Subsolution (u : Field) (c s T B : ℝ) : Prop where
  continuous : ∀ Z a : ℝ, 0<a → ContinuousOn u (box s T Z a B)
  equation : ∀ t∈Ioc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x<B →
    RegularAt u t z x ∧ operator c u t z x≤0

theorem inner_radius {C d ε m : ℝ} (h : -1<d) (he : 0<ε) (hm : 0<m) :
    ∃ a : ℝ, 0<a ∧ a≤m ∧ C*a^d≤ε*a^(-1:ℝ) := by
  have hd : 0<d+1 := by linarith
  have cc : Continuous (fun t : ℝ => C*t^(d+1)) :=
    continuous_const.mul (Real.continuous_rpow_const hd.le)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), C*t^(d+1)<ε :=
    cc.continuousAt.eventually_lt continuousAt_const (by simpa [Real.zero_rpow hd.ne'] using! he)
  obtain ⟨r,hr,close⟩ := Metric.mem_nhds_iff.mp near
  let a := min m (r/2)
  have ha : 0<a := lt_min hm (by linarith)
  have sm : a<r := (min_le_right _ _).trans_lt (by linarith)
  have small : C*a^(d+1)<ε := close (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ha] using! sm)
  refine ⟨a,ha,min_le_left _ _,?_⟩
  rw [Real.rpow_add_one ha.ne'] at small
  rw [Real.rpow_neg_one,←div_eq_mul_inv,le_div_iff₀ ha]
  linarith

private theorem barrier_continuous (s T Z B d A K ε c : ℝ) {a : ℝ} (ha : 0<a) :
    ContinuousOn (outerBarrier s B d A K ε c) (box s T Z a B) := by
  intro p hp
  have massp : 0<mass p.2.2 := ha.trans_le hp.2.2.1
  have cm : ContinuousAt (fun q : Point => mass q.2.2) p :=
    mass_smooth.continuous.continuousAt.comp (continuous_snd.comp continuous_snd).continuousAt
  have cm' := cm.rpow_const (p:=d) (Or.inl massp.ne')
  have cp := cm.rpow_const (p:=(-1:ℝ)) (Or.inl massp.ne')
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun q : Point => K+A*(Real.exp (-(-(4*d*(d+1))/B)*(q.1-s))*mass q.2.2^d)+
    ε*mass q.2.2^(-1:ℝ)+ε*(1+q.2.1^2+(2*c+1)*(q.1-s))) p
  fun_prop (disch := assumption)

/-- A quantitative comparison on one compact box. On the open annulus the
heat residual may be nonzero. No estimates at smaller radii or earlier
times are required. -/
theorem box_upper_bound {u : Field} {c s T B d A C K Z a ε : ℝ}
    (hc : 0≤c) (ht : s≤T) (hd : -1<d) (hd' : d<0)
    (ha : 0≤A) (hC : 0≤C) (hK : 0≤K) (apos : 0<a) (he : 0<ε)
    (ap : C*a^d≤ε*a^(-1:ℝ)) (edge : C*a^d≤ε*Z^2)
    (con : ContinuousOn u (box s T Z a B))
    (pde : ∀ t∈Ioc s T, ∀ y∈Ioo (-Z) Z, ∀ q : Source, mass q∈Ioo a B →
      RegularAt u t y q ∧ operator c u t y q<ε)
    (growth : ∀ t∈Icc s T, ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q∈Icc a B → u (t,y,q)≤C*mass q^d)
    (initial : ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q∈Icc a B → u (s,y,q)≤A*mass q^d)
    (lateral : ∀ t∈Icc s T, ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q=B → u (t,y,q)≤K)
    (z : ℝ) (zZ : |z|≤Z) {x : Source} (ax : a≤mass x) (hb : mass x≤B) :
    u (T,z,x)≤outerBarrier s B d A K ε c (T,z,x) := by
  have hB := apos.trans_le (ax.trans hb)
  let k := -(4*d*(d+1))/B
  let v := outerBarrier s B d A K ε c
  let f : Field := u+(fun p => (-1:ℝ)*v p)
  have atBox : ∀ p∈box s T Z a B, f p≤0 := by
    apply strict_comparison hc
    · exact con.add (continuousOn_const.mul (barrier_continuous _ _ _ _ _ _ _ _ _ apos))
    · rintro ⟨t,y,q⟩ h face
      have ts := h.1
      have mq : 0<mass q := apos.trans_le h.2.2.1
      have decay_nn : 0≤ A*decay s k d (t,y,q) := mul_nonneg ha
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos mq _).le)
      have punc : 0≤ ε*puncture (t,y,q) := mul_nonneg he.le (Real.rpow_pos_of_pos mq _).le
      have time : 0≤(2*c+1)*(t-s) := mul_nonneg (by linarith) (sub_nonneg.mpr ts.1)
      have pen : ε*y^2≤ε*penalty s c (t,y,q) :=
        mul_le_mul_of_nonneg_left (by change y^2≤1+y^2+(2*c+1)*(t-s); linarith) he.le
      have pn := (mul_nonneg he.le (sq_nonneg y)).trans pen
      change u (t,y,q)+(-1)*(K+A*decay s k d (t,y,q)+ε*puncture (t,y,q)+ε*penalty s c (t,y,q))≤0
      have gr := growth t ts y h.2.1 q h.2.2
      have rad := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos apos h.2.2.1 hd'.le) hC
      rcases face with h₁|h₁|h₁|h₁|h₁
      · change t=s at h₁
        subst t
        have init := initial y h.2.1 q h.2.2
        simp [decay] at decay_nn ⊢
        linarith
      · change y= -Z at h₁
        subst y
        rw [neg_sq] at pen
        linarith
      · change y=Z at h₁
        subst y
        linarith
      · change mass q=a at h₁
        have id : puncture (t,y,q)=a^(-1:ℝ) := by simp only [puncture,h₁]
        rw [id]; linarith
      · change mass q=B at h₁
        linarith [lateral t ts y h.2.1 q h₁]
    · intro t htime y hy q hr
      have mq := apos.trans hr.1
      have qne : q≠0 := by intro e; subst q; simpa [mass] using! mq
      obtain ⟨ru,ineq⟩ := pde t htime y hy q hr
      have rv := outerBarrier_regular s B d A K ε c t y qne
      have rf : RegularAt f t y q := ru.add (rv.scale (-1))
      refine ⟨rf.time,rf.axial.continuousAt,rf.normal,?_⟩
      change operator c (u+(fun p => (-1:ℝ)*v p)) t y q<0
      rw [operator_add c ru (rv.scale (-1)),operator_scale c (-1) rv]
      linarith [outerBarrier_gain s d K c t y hB ha he hd hd' qne hr.2.le]
  have mem : (T,z,x)∈box s T Z a B := ⟨⟨ht,le_rfl⟩,abs_le.mp zZ,⟨ax,hb⟩⟩
  have hh := atBox _ mem
  change u (T,z,x)+(-1)*v (T,z,x)≤0 at hh
  linarith

theorem weighted_past_bound {u : Field} {c s T B d A C K : ℝ}
    (hc : 0≤c) (ht : s≤T) (hd : -1<d) (hd' : d<0)
    (ha : 0≤A) (hC : 0≤C) (hK : 0≤K) (sol : Subsolution u c s T B)
    (growth : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → u (t,z,x)≤C*mass x^d)
    (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → u (s,z,x)≤A*mass x^d)
    (lateral : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, mass x=B → u (t,z,x)≤K)
    (z : ℝ) {x : Source} (hx : 0<mass x) (hb : mass x≤B) :
    u (T,z,x)≤K+A*decay s (-(4*d*(d+1))/B) d (T,z,x) := by
  have bound (ε : ℝ) (he : 0<ε) : u (T,z,x)≤outerBarrier s B d A K ε c (T,z,x) := by
    obtain ⟨a,apos,ax,ap⟩ := inner_radius (C:=C) hd he hx
    let Z := 1+|z|+C*a^d/ε
    have nn : 0≤C*a^d := mul_nonneg hC (Real.rpow_pos_of_pos apos _).le
    have pos : 1≤Z := by dsimp [Z]; linarith [abs_nonneg z,div_nonneg nn he.le]
    have zZ : |z|≤Z := by dsimp [Z]; linarith [div_nonneg nn he.le]
    have edge : C*a^d≤ε*Z^2 := by
      have a1 : C*a^d/ε≤Z := by dsimp [Z]; linarith [abs_nonneg z]
      have a2 := (div_le_iff₀ he).mp a1
      have a3 : Z≤Z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr pos) (show 0≤Z by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left a3 he.le]
    refine box_upper_bound hc ht hd hd' ha hC hK apos he ap edge (sol.continuous Z a apos) ?_
      (fun t hs y _ q hq => growth t hs y q (apos.trans_le hq.1) hq.2)
      (fun y _ q hq => initial y q (apos.trans_le hq.1) hq.2)
      (fun t hs y _ q hq => lateral t hs y q hq) z zZ ax hb
    intro t htime y _ q hr
    obtain ⟨reg,ineq⟩ := sol.equation t htime y q (apos.trans hr.1) hr.2
    exact ⟨reg,ineq.trans_lt he⟩
  have cont : Continuous (fun ε : ℝ => outerBarrier s B d A K ε c (T,z,x)) := by
    dsimp [outerBarrier]
    fun_prop
  have lim := (cont.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi (0:ℝ))
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), u (T,z,x)≤outerBarrier s B d A K ε c (T,z,x) := by
    filter_upwards [self_mem_nhdsWithin] with ε he using bound ε he
  have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=u (T,z,x))) lim ev
  simpa [outerBarrier] using! hh

end Ricci5.Kummer.FlatHeat
