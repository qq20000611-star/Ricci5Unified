import Ricci5.KummerPhysicalTransition

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Finite-distance comparison of two actual Kummer patches. The broad
patch may be evaluated on its boundary. A marked chart at the first
endpoint contains the second endpoint whenever the connecting segment
is short in the radius-dependent transition bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration FibreWeight

theorem atCoordinate_unique {P : BackgroundScale} {x : E} {v w : Resolved} {c : LocalPatch}
    (hv : AtCoordinate P v x c) (hw : AtCoordinate P w x c) : v=w := by
  cases c <;> obtain ⟨p,rfl,hp⟩ := hv <;> obtain ⟨q,rfl,hq⟩ := hw
  all_goals
    have e : p=q := Subtype.ext (hp.symm.trans hq)
    rw [e]

theorem realized_continuousAt {P : BackgroundScale} {c : LocalPatch} {h : ℝ}
    (ok : Admissible P h c) [Nonempty (patchIndex c).domain] {x : E} (hx : x∈closedBall (0:E) h) :
    ContinuousAt (realizedChart ok) x := by
  obtain ⟨p,val,_,_⟩ := physicalParameter ok hx
  have ht : physicalLocalChart ok x∈(patchIndex c).chart.target := by
    change physicalMap P c x∈(patchIndex c).chart.target
    rw [(patchIndex c).chart_target,←val]; exact p.property
  exact ((patchIndex c).chart.symm.continuousAt ht).comp (physicalDerivative_correct ok hx).continuousAt

private theorem nested_quarters {z : E} {r : ℝ} (hz : z∈closedBall (0:E) (r/4)) :
    closedBall z (r/4) ⊆ closedBall (0:E) (r/2) := by
  intro w hw
  have d := dist_triangle w z (0:E)
  change dist w 0≤r/2
  change dist w z≤r/4 at hw
  change dist z 0≤r/4 at hz
  linarith

theorem physical_chart_transport :
    ∃ K : ℝ, 1≤K ∧ ∀ {P : BackgroundScale}, P.a≤1 → P.a^2≤P.S → seedError P≤1/2 →
      ∀ {c d : LocalPatch} {h r : ℝ}, h≤1 → 0<r → r≤1 → Admissible P h c → Admissible P r d →
      ∀ x∈closedBall (0:E) h, ∀ y∈closedBall (0:E) h, ∀ z∈closedBall (0:E) (r/4),
      ∀ p q : Resolved, AtCoordinate P p x c → AtCoordinate P q y c → AtCoordinate P p z d →
      K/P.a^46*‖y-x‖<r/4 →
        ∃ z'∈closedBall (0:E) (r/2), AtCoordinate P q z' d ∧ ‖z'-z‖≤K/P.a^46*‖y-x‖ := by
  obtain ⟨K,one,der⟩ := transition_derivative_bound
  refine ⟨K,one,?_⟩
  intro P ha hs small c d h r h1 hr r1 oc od x hx y hy z hz p q px qy pz nearby
  have rz : r/4≤r := by linarith
  obtain ⟨m,_,_,_⟩ := physicalParameter oc hx
  obtain ⟨n,_,_,_⟩ := physicalParameter od (closedBall_subset_closedBall rz hz)
  letI : Nonempty (patchIndex c).domain := ⟨m⟩
  letI : Nonempty (patchIndex d).domain := ⟨n⟩
  let ec := realizedChart oc
  let ed := realizedChart od
  let u := fun t : ℝ => x+t • (y-x)
  let γ := fun t : ℝ => ec (u t)
  let v := fun t : ℝ => fderiv ℝ (ed.symm ∘ ec) (u t) (y-x)
  let B := K/P.a^46*‖y-x‖
  have ap : 0<P.a^46 := pow_pos P.ha _
  have nonneg : 0≤B := mul_nonneg (div_nonneg (zero_le_one.trans one) ap.le) (norm_nonneg _)
  have inner := nested_quarters hz
  have domain : closedBall z (r/4) ⊆ ed.source := by
    rw [show ed.source=ball (0:E) r from realized_source od]
    exact inner.trans (closedBall_subset_ball (by linarith))
  have path {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : u t∈closedBall (0:E) h :=
    (convex_closedBall (0:E) h).add_smul_sub_mem hx hy ht
  have line (t : ℝ) : HasDerivAt u (y-x) t := by
    have h := ((hasDerivAt_id t).smul_const (y-x)).const_add x
    change HasDerivAt u ((1:ℝ) • (y-x)) t at h
    simpa only [one_smul] using h
  have cont : ContinuousOn γ (Icc 0 1) := fun t ht =>
    ((realized_continuousAt oc (path ht)).comp (line t).continuousAt).continuousWithinAt
  have start : γ 0=ed z := by
    simp only [γ,u,zero_smul,add_zero]
    exact (atCoordinate_unique (realized_point oc hx) px).trans
      (atCoordinate_unique pz (realized_point od (closedBall_subset_closedBall rz hz)))
  have finish : γ 1=ec y := by simp [γ,u,add_comm x]
  have speed (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (inside : γ t∈ed '' closedBall z (r/4)) :
      HasDerivWithinAt (fun t => ed.symm (γ t)) (v t) (Icc 0 1) t ∧ ‖v t‖≤B := by
    obtain ⟨w,hw,same⟩ := inside
    have wr : w∈ball (0:E) r := closedBall_subset_ball (by linarith : r/2<r) (inner hw)
    obtain ⟨D,dD,bd⟩ := der ha hs small h1 r1 oc od (u t) (path ht) w wr same.symm
    have eqv : v t=D (y-x) := by
      change fderiv ℝ (ed.symm ∘ ec) (u t) (y-x)=_
      rw [dD.fderiv]
    rw [eqv]
    refine ⟨(dD.comp_hasDerivAt t (line t)).hasDerivWithinAt,?_⟩
    change ‖D (y-x)‖≤K/P.a^46*‖y-x‖
    rw [div_mul_eq_mul_div,le_div_iff₀ ap,mul_comm _ (P.a^46)]
    exact bd _
  obtain ⟨target,dist⟩ := short_path_in_chart ed.symm nonneg nearby domain cont start speed 1 (right_mem_Icc.mpr zero_le_one)
  rw [finish] at target dist
  simp only [mul_one] at dist
  let z' := ed.symm (ec y)
  have hit : z'∈closedBall z (r/4) := mem_closedBall_iff_norm.mpr (dist.trans nearby.le)
  have source : z'∈closedBall (0:E) (r/2) := inner hit
  have val : ed z'=q := (ed.right_inv target).trans (atCoordinate_unique (realized_point oc hy) qy)
  exact ⟨z',source,val ▸ realized_point od (closedBall_subset_closedBall (by linarith : r/2≤r) source),dist⟩

end Ricci5.Kummer.Variational
