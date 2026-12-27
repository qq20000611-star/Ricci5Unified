import Ricci5.FlatHeatComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite-past uniqueness and ancient Liouville theorems for both flat
limits of the moving Kummer tube. The estimate permits the same puncture
singularity as the geometric argument, uniformly along the axial line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatHeat
open Hopf FlatCone

structure Solution (u : Field) (c s T B : ℝ) : Prop where
  continuous : ∀ Z a : ℝ, 0<a → ContinuousOn u (box s T Z a B)
  equation : ∀ t∈Ioc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x<B →
    RegularAt u t z x ∧ operator c u t z x=0

theorem Solution.positiveSide {u : Field} {c s T B : ℝ} (h : Solution u c s T B) :
    Subsolution u c s T B := by
  refine ⟨h.continuous,?_⟩
  intro t ht z x hx hb
  obtain ⟨reg,eqn⟩ := h.equation t ht z x hx hb
  exact ⟨reg,eqn.le⟩

theorem Solution.negativeSide {u : Field} {c s T B : ℝ} (h : Solution u c s T B) :
    Subsolution (fun p => (-1:ℝ)*u p) c s T B := by
  refine ⟨fun Z a ha => continuousOn_const.mul (h.continuous Z a ha),?_⟩
  intro t ht z x hx hb
  obtain ⟨reg,eqn⟩ := h.equation t ht z x hx hb
  exact ⟨reg.scale (-1),by rw [operator_scale c (-1) reg,eqn]; norm_num⟩

theorem abs_past_bound {u : Field} {c s T B d A C K : ℝ}
    (hc : 0≤c) (ht : s≤T) (hd : -1<d) (hd' : d<0)
    (ha : 0≤A) (hC : 0≤C) (hK : 0≤K) (sol : Solution u c s T B)
    (growth : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
    (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (s,z,x)|≤A*mass x^d)
    (lateral : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, mass x=B → |u (t,z,x)|≤K)
    (z : ℝ) {x : Source} (hx : 0<mass x) (hb : mass x≤B) :
    |u (T,z,x)|≤K+A*decay s (-(4*d*(d+1))/B) d (T,z,x) := by
  apply abs_le.mpr
  constructor
  · have hh := weighted_past_bound hc ht hd hd' ha hC hK sol.negativeSide
      (fun t ht z x hx hb => by simpa using! (neg_le_abs _).trans (growth t ht z x hx hb))
      (fun z x hx hb => by simpa using! (neg_le_abs _).trans (initial z x hx hb))
      (fun t ht z x hb => by simpa using! (neg_le_abs _).trans (lateral t ht z x hb)) z hx hb
    change (-1)*u (T,z,x)≤_ at hh
    linarith
  · exact weighted_past_bound hc ht hd hd' ha hC hK sol.positiveSide
      (fun t ht z x hx hb => (le_abs_self _).trans (growth t ht z x hx hb))
      (fun z x hx hb => (le_abs_self _).trans (initial z x hx hb))
      (fun t ht z x hb => (le_abs_self _).trans (lateral t ht z x hb)) z hx hb

theorem ancient_boundary_bound {u : Field} {c T B d C K : ℝ}
    (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C) (hK : 0≤K)
    (sol : ∀ s≤T, Solution u c s T B)
    (growth : ∀ t≤T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
    (lateral : ∀ t≤T, ∀ z : ℝ, ∀ x : Source, mass x=B → |u (t,z,x)|≤K)
    (z : ℝ) {x : Source} (hx : 0<mass x) (hb : mass x≤B) : |u (T,z,x)|≤K := by
  let k := -(4*d*(d+1))/B
  have hk : 0<k := div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) (by linarith))) (hx.trans_le hb)
  have tend : Tendsto (fun h : ℝ => Real.exp (-k*h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have lim : Tendsto (fun h : ℝ => K+C*(Real.exp (-k*h)*mass x^d)) atTop (𝓝 K) := by
    simpa using! (tendsto_const_nhds (x:=K)).add
      ((tendsto_const_nhds (x:=C)).mul (tend.mul (tendsto_const_nhds (x:=mass x^d))))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
  have hs : T-h≤T := by linarith
  have bound := abs_past_bound hc hs hd hd' hC hC hK (sol _ hs)
    (fun t ht => growth t ht.2) (growth _ hs) (fun t ht => lateral t ht.2) z hx hb
  simpa only [decay,sub_sub_cancel,k] using! bound

theorem ancient_ball_zero {u : Field} {c T B d C : ℝ}
    (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (sol : ∀ s≤T, Solution u c s T B)
    (growth : ∀ t≤T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
    (lateral : ∀ t≤T, ∀ z : ℝ, ∀ x : Source, mass x=B → u (t,z,x)=0)
    (z : ℝ) {x : Source} (hx : 0<mass x) (hb : mass x≤B) : u (T,z,x)=0 := by
  exact abs_nonpos_iff.mp (ancient_boundary_bound hc hd hd' hC le_rfl sol growth
    (fun t ht z x hb => by rw [lateral t ht z x hb,abs_zero]) z hx hb)

theorem finite_ball_zero {u : Field} {c s T B d C : ℝ}
    (hc : 0≤c) (ht : s≤T) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (sol : Solution u c s T B)
    (growth : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → |u (t,z,x)|≤C*mass x^d)
    (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → mass x≤B → u (s,z,x)=0)
    (lateral : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, mass x=B → u (t,z,x)=0)
    (z : ℝ) {x : Source} (hx : 0<mass x) (hb : mass x≤B) : u (T,z,x)=0 := by
  have b := abs_past_bound hc ht hd hd' (A:=0) le_rfl hC (K:=0) le_rfl sol growth
    (fun z x h hb => by simp [initial z x h hb]) (fun t ht z x hb => by simp [lateral t ht z x hb]) z hx hb
  simpa using! b

private theorem vanish_at_infty {C d v m : ℝ} (hd : d<0)
    (h : ∀ B : ℝ, m≤B → |v|≤C*B^d) : v=0 := by
  have tend : Tendsto (fun B : ℝ => B^d) atTop (𝓝 0) := by
    simpa using! tendsto_rpow_neg_atTop (neg_pos.mpr hd)
  have lim : Tendsto (fun B : ℝ => C*B^d) atTop (𝓝 0) := by simpa using! (tendsto_const_nhds (x:=C)).mul tend
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds lim
    ((eventually_ge_atTop m).mono h))

theorem ancient_cone_zero {u : Field} {c T d C : ℝ}
    (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (sol : ∀ s≤T, ∀ B : ℝ, 0<B → Solution u c s T B)
    (growth : ∀ t≤T, ∀ z : ℝ, ∀ x : Source, 0<mass x → |u (t,z,x)|≤C*mass x^d)
    (z : ℝ) {x : Source} (hx : 0<mass x) : u (T,z,x)=0 := by
  apply vanish_at_infty (m:=mass x) hd'
  intro B hb
  have pos := hx.trans_le hb
  exact ancient_boundary_bound hc hd hd' hC (mul_nonneg hC (Real.rpow_pos_of_pos pos _).le)
    (fun s hs => sol s hs B pos) (fun t ht z x hx _ => growth t ht z x hx)
    (fun t ht z y hy => by simpa [hy] using! growth t ht z y (hy ▸ pos)) z hx hb

theorem finite_cone_zero {u : Field} {c s T d C : ℝ}
    (hc : 0≤c) (ht : s≤T) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (sol : ∀ B : ℝ, 0<B → Solution u c s T B)
    (growth : ∀ t∈Icc s T, ∀ z : ℝ, ∀ x : Source, 0<mass x → |u (t,z,x)|≤C*mass x^d)
    (initial : ∀ z : ℝ, ∀ x : Source, 0<mass x → u (s,z,x)=0)
    (z : ℝ) {x : Source} (hx : 0<mass x) : u (T,z,x)=0 := by
  apply vanish_at_infty (m:=mass x) hd'
  intro B hb
  have pos := hx.trans_le hb
  have b := abs_past_bound hc ht hd hd' (A:=0) le_rfl hC (mul_nonneg hC (Real.rpow_pos_of_pos pos _).le)
    (sol B pos) (fun t ht z x hx _ => growth t ht z x hx)
    (fun z x hx _ => by simp [initial z x hx])
    (fun t ht z y hy => by simpa [hy] using! growth t ht z y (hy ▸ pos)) z hx hb
  simpa using! b

end Ricci5.Kummer.FlatHeat
