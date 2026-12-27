import Ricci5.KummerCapacityVolume
import Ricci5.KummerPunctureCutoff

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An L² one-form solving the flat Hodge equations off finitely many points
solves them on the whole covering torus. In particular the odd kernel on the
punctured Kummer torus vanishes. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace Ricci5.Kummer.FlatHodge

def testEntries (φ : Test) (u : OneForm) (i j : Fin 4) : ℂ :=
  ∫ x, φ.grad i x*(u j) x ∂flatVolume

/-- Weak test functions vanish on a neighbourhood of each omitted point. -/
def WeakOff (s : Set Torus) (u : OneForm) : Prop :=
  ∀ φ : Test, (∀ p∈s, (φ.val : Torus → ℂ) =ᶠ[𝓝 p] 0) → equations (testEntries φ u)=0

theorem weakOff_empty {u : OneForm} : WeakOff ∅ u ↔ WeakKernel u := by
  constructor
  · intro h φ dφ hs hd
    exact h ⟨φ,dφ,hs,hd⟩ (by simp)
  · intro h φ _
    exact h φ.val φ.grad φ.smooth φ.axis

private theorem equations_continuous : Continuous equations := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [equations] <;> fun_prop

private theorem entry_error {p : Torus} {r K : ℝ} (hr : 0<r) (hs : 2*r<1/4) (hK : 0≤K)
    (φ ψ : Test) (hψ : ∀ x, ‖ψ.val x‖≤1) (hd : ∀ i x, ‖ψ.grad i x‖≤K/r)
    (ho : ∀ x, 2*r<‖x-p‖ → ψ.val x=0 ∧ ∀ i, ψ.grad i x=0)
    (u : OneForm) (i j : Fin 4) :
    ‖testEntries (φ.cutAway ψ) u i j-testEntries φ u i j‖ ≤
      (16*r^2*‖φ.grad i‖+16*r*K*‖φ.val‖)*‖u j‖ := by
  let F := φ.grad i-(φ.cutAway ψ).grad i
  have hF (x : Torus) : F x=ψ.val x*φ.grad i x+ψ.grad i x*φ.val x := by
    change φ.grad i x-((1-ψ.val x)*φ.grad i x-ψ.grad i x*φ.val x)=_
    ring
  have hA : 0≤‖φ.grad i‖+K/r*‖φ.val‖ := by positivity
  have hbound (x : Torus) : ‖F x‖≤‖φ.grad i‖+K/r*‖φ.val‖ := by
    rw [hF]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have h₁ := mul_le_mul (hψ x) ((φ.grad i).norm_coe_le_norm x) (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul (hd i x) (φ.val.norm_coe_le_norm x) (norm_nonneg _) (div_nonneg hK hr.le)
    simpa using add_le_add h₁ h₂
  have hoff (x : Torus) (hx : x∉closedBall p (2*r)) : F x=0 := by
    have h := ho x (by simpa [mem_closedBall,dist_eq_norm] using hx)
    rw [hF,h.1,h.2 i,zero_mul,zero_mul,zero_add]
  rw [norm_sub_rev,testEntries,testEntries,←pairing_sub]
  have h := localized_pairing_bound p (r:=2*r) (by positivity) (by linarith) hA F hbound hoff (u j)
  calc
    _ ≤ _ := h
    _ = _ := by field_simp; ring

theorem remove_one {s : Set Torus} {p : Torus} {u : OneForm} (h : WeakOff (insert p s) u) :
    WeakOff s u := by
  classical
  intro φ hφ
  obtain ⟨K,hK,H⟩ := shrinking_cutoffs
  let ψ (r : ℝ) := if h : 0<r ∧ 2*r<1/4 then (H p h.1 h.2).choose else φ
  have spec {r : ℝ} (hr : 0<r ∧ 2*r<1/4) :
      (∀ x, ‖x-p‖<r → (ψ r).val x=1) ∧ (∀ x, ‖(ψ r).val x‖≤1) ∧
      (∀ i x, ‖(ψ r).grad i x‖≤K/r) ∧
      (∀ x, 2*r<‖x-p‖ → (ψ r).val x=0 ∧ ∀ i, (ψ r).grad i x=0) := by
    simpa only [ψ,dif_pos hr] using (H p hr.1 hr.2).choose_spec
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ 2*r<1/4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/8))] with r hr hs
    exact ⟨hr,by change r<1/8 at hs; linarith⟩
  have vanish : ∀ᶠ r : ℝ in 𝓝[>] 0, equations (testEntries (φ.cutAway (ψ r)) u)=0 := by
    filter_upwards [small] with r hr
    apply h
    intro x hx
    rcases hx with he|hx
    · subst x
      filter_upwards [ball_mem_nhds p hr.1] with y hy
      have he := (spec hr).1 y (by simpa [mem_ball,dist_eq_norm] using hy)
      change (1-(ψ r).val y)*φ.val y=0
      rw [he,sub_self,zero_mul]
    · filter_upwards [hφ x hx] with y hy
      change (1-(ψ r).val y)*φ.val y=0
      rw [show φ.val y=0 from hy,mul_zero]
  have hlim : Tendsto (fun r => testEntries (φ.cutAway (ψ r)) u) (𝓝[>] 0) (𝓝 (testEntries φ u)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g:=fun r : ℝ => (16*r^2*‖φ.grad i‖+16*r*K*‖φ.val‖)*‖u j‖)
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [small] with r hr
      exact entry_error hr.1 hr.2 hK φ (ψ r) (spec hr).2.1 (spec hr).2.2.1 (spec hr).2.2.2 u i j
    · have hc : Continuous (fun r : ℝ => (16*r^2*‖φ.grad i‖+16*r*K*‖φ.val‖)*‖u j‖) := by fun_prop
      simpa using (hc.continuousAt (x:=0)).continuousWithinAt.tendsto
  have he : (fun r => equations (testEntries (φ.cutAway (ψ r)) u)) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := vanish
  exact tendsto_nhds_unique (equations_continuous.continuousAt.tendsto.comp hlim)
    (tendsto_const_nhds.congr' he.symm)

theorem finite_removable (s : Finset Torus) {u : OneForm} : WeakOff (s:Set Torus) u → WeakKernel u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weakOff_empty (u:=u)).mp
  | insert p s _ ih =>
    rw [Finset.coe_insert]
    exact fun h => ih (remove_one h)

theorem tips_removable {u : OneForm} (h : WeakOff (range halfPeriod) u) : WeakKernel u := by
  classical
  apply finite_removable (Finset.univ.image (halfPeriod : Tip → Torus))
  simpa using h

theorem odd_punctured_kernel_zero {u : OneForm} (h : WeakOff (range halfPeriod) u)
    (hodd : ∀ j, (fun x : Torus => (u j) (-x)) =ᵐ[flatVolume] (fun x => -(u j) x)) : u=0 :=
  odd_kernel_zero (tips_removable h) hodd

end Ricci5.Kummer.FlatHodge
