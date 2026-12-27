import Ricci5.FlatHeatComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A direct argument for the normalized prelimit sections in both flat
regions of A3. Only estimates on each fixed annular cylinder are used.
The past depth may vary with the sequence and need not converge. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatHeat
open Hopf FlatCone

/-- The component is oriented at the marked point. Its small residual
is only needed away from the axis, and the side error may tend to zero.
If the window meets the initial time, the initial trace is nonpositive. -/
def AnnularWindows (u : ℕ → Field) (c d C B K : ℝ) : Prop :=
  ∀ h : ℝ, 0<h → ∀ ε : ℝ, 0<ε → ∀ a : ℝ, 0<a → a≤B → ∀ Z : ℝ, 0<Z →
    ∀ᶠ n in atTop, ∃ s∈Icc (-h) 0,
      ContinuousOn (u n) (box s 0 Z a B) ∧
      (∀ t∈Ioc s 0, ∀ y∈Ioo (-Z) Z, ∀ q : Source, mass q∈Ioo a B →
        RegularAt (u n) t y q ∧ operator c (u n) t y q<ε) ∧
      (∀ t∈Icc s 0, ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q∈Icc a B →
        u n (t,y,q)≤C*mass q^d) ∧
      (s= -h ∨ ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q∈Icc a B → u n (s,y,q)≤0) ∧
      (∀ t∈Icc s 0, ∀ y∈Icc (-Z) Z, ∀ q : Source, mass q=B → u n (t,y,q)≤K+ε)

variable {u : ℕ → Field} {c d C B K m : ℝ} {x : ℕ → Source}

theorem window_bound (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (hK : 0≤K) (hm : 0<m) (hB : m≤B)
    (mark : ∀ᶠ n in atTop, mass (x n)∈Icc m B) (win : AnnularWindows u c d C B K)
    {h ε : ℝ} (hh : 0<h) (he : 0<ε) :
    ∀ᶠ n in atTop, u n (0,0,x n)≤K+ε+C*(Real.exp (-(-(4*d*(d+1))/B)*h)*m^d)+
      ε*m^(-1:ℝ)+ε*(1+(2*c+1)*h) := by
  classical
  obtain ⟨a,apos,am,inner⟩ := inner_radius (C:=C) hd he hm
  let Z := 1+C*a^d/ε
  have nn : 0≤C*a^d := mul_nonneg hC (Real.rpow_pos_of_pos apos _).le
  have one : 1≤Z := by dsimp [Z]; linarith [div_nonneg nn he.le]
  have edge : C*a^d≤ε*Z^2 := by
    have a1 : C*a^d/ε≤Z := by unfold Z; linarith
    have a2 := (div_le_iff₀ he).mp a1
    have a3 : Z≤Z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤Z by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left a3 he.le]
  have zp : 0<Z := by linarith
  filter_upwards [mark,win h hh ε he a apos (am.trans hB) Z zp] with n hx data
  obtain ⟨s,hs,con,pde,growth,start,lateral⟩ := data
  let A := if s= -h then C else 0
  let k := -(4*d*(d+1))/B
  have ha : 0≤A := by unfold A; split <;> simp [hC]
  have init (y : ℝ) (hy : y∈Icc (-Z) Z) (q : Source) (hq : mass q∈Icc a B) :
      u n (s,y,q)≤A*mass q^d := by
    unfold A
    split
    · exact growth _ ⟨le_rfl,hs.2⟩ y hy q hq
    · next neq => simpa using! start.resolve_left neq y hy q hq
  have est := box_upper_bound hc hs.2 hd hd' ha hC (add_nonneg hK he.le) apos he inner edge
    con pde growth init lateral 0 (by simpa using! zp.le) (am.trans hx.1) hx.2
  have past : A*decay s k d (0,0,x n)≤C*(Real.exp (-k*h)*m^d) := by
    unfold A
    split
    · next eq =>
      subst s
      simp only [decay,zero_sub,neg_neg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hx.1 hd'.le) (Real.exp_pos _).le) hC
    · rw [zero_mul]
      positivity
  apply est.trans
  change K+ε+A*decay s k d (0,0,x n)+ε*mass (x n)^(-1:ℝ)+
    ε*(1+(0:ℝ)^2+(2*c+1)*(0-s))≤_
  have trunc := mul_le_mul_of_nonneg_left (show 0-s≤h by linarith [hs.1])
    (show 0≤2*c+1 by linarith)
  have hole := Real.rpow_le_rpow_of_nonpos hm hx.1 (by norm_num : (-1:ℝ)≤0)
  dsimp only [k] at past ⊢
  linarith [mul_le_mul_of_nonneg_left hole he.le,mul_le_mul_of_nonneg_left trunc he.le]

theorem eventual_below (hc : 0≤c) (hd : -1<d) (hd' : d<0) (hC : 0≤C)
    (hK : 0≤K) (hm : 0<m) (hB : m≤B)
    (mark : ∀ᶠ n in atTop, mass (x n)∈Icc m B) (win : AnnularWindows u c d C B K)
    {b : ℝ} (hb : K<b) : ∀ᶠ n in atTop, u n (0,0,x n)<b := by
  let k := -(4*d*(d+1))/B
  have hk : 0<k := div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) (by linarith))) (hm.trans_le hB)
  have tend : Tendsto (fun h : ℝ => Real.exp (-k*h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have lim : Tendsto (fun h : ℝ => K+C*(Real.exp (-k*h)*m^d)) atTop (𝓝 K) := by
    simpa using! (tendsto_const_nhds (x:=K)).add
      ((tendsto_const_nhds (x:=C)).mul (tend.mul (tendsto_const_nhds (x:=m^d))))
  obtain ⟨h,hh,small⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim.eventually (gt_mem_nhds hb))).exists
  let f := fun ε : ℝ => K+ε+C*(Real.exp (-k*h)*m^d)+ε*m^(-1:ℝ)+ε*(1+(2*c+1)*h)
  have cont : Continuous f := by unfold f; fun_prop
  have lt : f 0<b := by simpa [f] using! small
  have close : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε<b :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds lt)
  have side : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,he,ok⟩ := (side.and close).exists
  filter_upwards [window_bound hc hd hd' hC hK hm hB mark win hh (show 0<ε from he)] with n hn
  exact hn.trans_lt ok


/-- The outer face can be a fixed Dirichlet boundary or an artificial
sphere tending to infinity. The marked projection is allowed to vary. -/
structure FlatWitness (v : ℕ → ℝ) where
  field : ℕ → Field
  points : ℕ → Source
  c : ℝ
  d : ℝ
  C : ℝ
  m : ℝ
  D : ℝ
  diffusion : 0≤c
  weight : -1<d
  decay : d<0
  bound : 0≤C
  away : 0<m
  scale : 0<D
  project : ∀ᶠ n in atTop, v n≤D*field n (0,0,points n)
  boxes : ∀ b : ℝ, 0<b → ∃ B K, m≤B ∧ 0≤K ∧ K<b ∧
    (∀ᶠ n in atTop, mass (points n)∈Icc m B) ∧ AnnularWindows field c d C B K

theorem FlatWitness.vanish {v : ℕ → ℝ} (w : FlatWitness v) (hv : ∀ n, 0≤v n) :
    Tendsto v atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro b hb
  obtain ⟨B,K,hB,hK,small,mark,win⟩ := w.boxes _ (div_pos hb w.scale)
  have bound := eventual_below w.diffusion w.weight w.decay w.bound hK w.away hB mark win small
  filter_upwards [w.project,bound] with n hn h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hv n)]
  exact hn.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ w.scale).mp h)

theorem cone_faces {R : ℝ} (hm : 0<m) (hmR : m≤R) (hd : d<0) (hc : 0≤C)
    (mark : ∀ᶠ n in atTop, mass (x n)∈Icc m R)
    (win : ∀ B≥R, AnnularWindows u c d C B (C*B^d)) :
    ∀ b : ℝ, 0<b → ∃ B K, m≤B ∧ 0≤K ∧ K<b ∧
      (∀ᶠ n in atTop, mass (x n)∈Icc m B) ∧ AnnularWindows u c d C B K := by
  intro b hb
  have power : Tendsto (fun r : ℝ => r^d) atTop (𝓝 0) := by
    simpa using! tendsto_rpow_neg_atTop (neg_pos.mpr hd)
  have lim : Tendsto (fun r : ℝ => C*r^d) atTop (𝓝 0) := by simpa using! power.const_mul C
  obtain ⟨B,hB,small⟩ := ((eventually_ge_atTop R).and (lim.eventually (gt_mem_nhds hb))).exists
  have bp := hm.trans_le (hmR.trans hB)
  exact ⟨B,C*B^d,hmR.trans hB,by positivity,small,
    mark.mono (fun _ h => ⟨h.1,h.2.trans hB⟩),win _ hB⟩

end Ricci5.Kummer.FlatHeat
