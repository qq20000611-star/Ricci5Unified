import Ricci5.KummerFrozenL2

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Algebraic estimates on all jets near a fixed elliptic symbol. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

theorem realEnergy_nonneg {ι : Type} [Fintype ι] (v : ι → ℝ) : 0 ≤ realEnergy v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem realEnergy_pos {ι : Type} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < realEnergy v := by
  apply lt_of_le_of_ne (realEnergy_nonneg v)
  intro e
  apply hv
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (v j))).mp e.symm i (Finset.mem_univ _))

theorem realEnergy_scale {ι : Type} [Fintype ι] (t : ℝ) (v : ι → ℝ) :
    realEnergy (t • v) = t^2 * realEnergy v := by
  simp only [realEnergy,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem jetAction_scale (A : SystemMatrix) (t : ℝ) (J : FirstJet) :
    jetAction A (t • J) = t • jetAction A J := by
  funext k
  simp only [jetAction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pureJet_scale (r t : ℝ) (x y : GaugeVector) :
    pureJet (r • x) (t • y) = (r*t) • pureJet x y := by
  funext i
  simp only [pureJet,Pi.smul_apply,smul_eq_mul]
  ring

theorem rankOne_of_nonzero (A : SystemMatrix)
    (ell : ∀ x y : GaugeVector, x ≠ 0 → y ≠ 0 → jetAction A (pureJet x y) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ RankOneBound A c := by
  let S := Metric.sphere (0:GaugeVector) 1
  let W (p : GaugeVector × GaugeVector) := realEnergy (pureJet p.1 p.2)
  let D (p : GaugeVector × GaugeVector) := realEnergy (jetAction A (pureJet p.1 p.2))
  have cp : IsCompact S := isCompact_sphere _ _
  have ne (x : GaugeVector) (hx : x ∈ S) : x ≠ 0 := by rintro rfl; simp [S] at hx
  have pos (p) (hp : p ∈ S ×ˢ S) : 0 < D p :=
    realEnergy_pos (ell _ _ (ne _ hp.1) (ne _ hp.2))
  have cw : Continuous W := by unfold W realEnergy pureJet; fun_prop
  have cd : Continuous D := by unfold D realEnergy jetAction pureJet; fun_prop
  obtain ⟨b,hb⟩ := (cp.prod cp).exists_bound_of_continuousOn
    (cw.continuousOn.div cd.continuousOn fun p hp => (pos p hp).ne')
  let c := |b|+1
  have pc : 0 < c := by unfold c; positivity
  refine ⟨c,pc,?_⟩
  intro x y
  by_cases hx : x = 0
  · simp [hx,realEnergy,pureJet,jetAction]
  by_cases hy : y = 0
  · simp [hy,realEnergy,pureJet,jetAction]
  let r := ‖x‖⁻¹
  let t := ‖y‖⁻¹
  let p := (r • x,t • y)
  have hp : p ∈ S ×ˢ S := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm hx
    · rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm hy
  have le : W p / D p ≤ c := by
    have k : ‖W p / D p‖ ≤ b := hb p hp
    rw [Real.norm_eq_abs] at k
    exact (le_abs_self _).trans (k.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have e := (div_le_iff₀ (pos p hp)).mp le
  simp only [W,D,p,pureJet_scale,jetAction_scale,realEnergy_scale] at e
  rw [mul_left_comm c] at e
  have pr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have pt : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hy)
  exact le_of_mul_le_mul_left e (by positivity : 0 < (r*t)^2)

theorem jet_freeze_near (A : C2 → SystemMatrix) (p : C2) (ha : ContinuousAt A p)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x in 𝓝 p, ∀ J : FirstJet, c * realEnergy (jetAction (A p) J) ≤
      (1/2) * realEnergy J + 2*c*realEnergy (jetAction (A x) J) := by
  let S := Metric.sphere (0:FirstJet) 1
  let U (w : C2 × FirstJet) := c * realEnergy (jetAction (A p) w.2)
  let V (w : C2 × FirstJet) := (1/2) * realEnergy w.2 + 2*c*realEnergy (jetAction (A w.1) w.2)
  let B := {w | U w < V w}
  have cp : IsCompact S := isCompact_sphere _ _
  have sub : ({p} : Set C2) ×ˢ S ⊆ interior B := by
    rintro ⟨x,J⟩ ⟨hx,hJ⟩
    have e : x = p := hx
    subst x
    have nj : J ≠ 0 := by rintro rfl; simp [S] at hJ
    have u : Continuous U := by unfold U realEnergy jetAction; fun_prop
    have h : ContinuousAt (fun w : C2 × FirstJet => A w.1) (p,J) := ha.comp (f:=Prod.fst) continuousAt_fst
    have v : ContinuousAt V (p,J) := by
      have con : Continuous (fun t : SystemMatrix × FirstJet =>
          (1/2)*realEnergy t.2 + 2*c*realEnergy (jetAction t.1 t.2)) := by
        unfold realEnergy jetAction
        fun_prop
      exact con.continuousAt.comp (f:=fun w : C2 × FirstJet => (A w.1,w.2))
        (x:=(p,J)) (h.prodMk continuousAt_snd)
    apply mem_interior_iff_mem_nhds.mpr
    apply u.continuousAt.eventually_lt v
    change c * realEnergy (jetAction (A p) J) <
      (1/2)*realEnergy J + 2*c*realEnergy (jetAction (A p) J)
    linarith only [realEnergy_pos nj,mul_nonneg hc.le (realEnergy_nonneg (jetAction (A p) J))]
  obtain ⟨u,v,hu,_,pu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior sub
  filter_upwards [hu.mem_nhds (pu (mem_singleton p))] with x hx
  intro J
  by_cases hz : J = 0
  · simp [hz,realEnergy,jetAction]
  let t := ‖J‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hJ : t • J ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm hz
  have e : U (x,t • J) < V (x,t • J) :=
    show (x,t • J) ∈ B from interior_subset (uv (show (x,t • J) ∈ u ×ˢ v from ⟨hx,sv hJ⟩))
  simp only [U,V,jetAction_scale,realEnergy_scale] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
  linarith only [e]

end Ricci5.Kummer.Forms.IndependentMarking
