import Ricci5.KummerRoughRegular
import Ricci5.KummerRoughPuncture

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An extremum off the exceptional set for a scalar on the four-torus.
Only the growth of the scalar itself is used near the sixteen tips. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone

def translated (f : Torus → ℝ) (x : Torus) (v : Source) := f (x+wrap v)

structure HarmonicOff (f : Torus → ℝ) : Prop where
  smooth : ∀ x v, x+wrap v ∈ regularPart → ContDiffAt ℝ 2 (translated f x) v
  harmonic : ∀ x v, x+wrap v ∈ regularPart → lap (translated f x) v=0

def TipBound (f : Torus → ℝ) (δ : ℝ) : Prop :=
  ∀ i : Tip, ∃ C : ℝ, ∀ᶠ v in 𝓝 (0:Source), v≠0 →
    translated f (halfPeriod i) v ≤ C*mass v^(δ/2)

variable {f : Torus → ℝ} {δ : ℝ}

theorem centered_origin : centered 0=0 := centered_origin_eq

theorem transfer_near {x : Torus} {P : Torus → Prop}
    (h : ∀ᶠ v in 𝓝 (0:Source), P (x+wrap v)) : ∀ᶠ y in 𝓝 x, P y := by
  have c : Continuous (fun y => centered (y-x)) :=
    continuous_centered.comp (continuous_id.sub continuous_const)
  have t : Tendsto (fun y => centered (y-x)) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,centered_origin] using! c.continuousAt (x:=x) |>.tendsto
  filter_upwards [t.eventually h,closedBall_mem_nhds x (show (0:ℝ)<1/4 by norm_num)] with y a b
  rw [mem_closedBall,dist_eq_norm] at b
  rwa [wrap_centered_quarter b,add_comm,sub_add_cancel] at a

theorem HarmonicOff.cont (h : HarmonicOff f) {x : Torus} (hx : x∈regularPart) :
    ContinuousAt f x := by
  have c := (h.smooth x 0 (by simpa using! hx)).continuousAt
  apply tendsto_def.mpr
  intro s hs
  apply transfer_near (P:=fun y => f y∈s)
  exact c.preimage_mem_nhds (by simpa [translated] using! hs)

def UpperCover (f : Torus → ℝ) (U : Set Torus) : Prop :=
  ∃ z ∈ regularPart, ∀ y∈U, y∈regularPart → f y≤f z

theorem HarmonicOff.near_tip (h : HarmonicOff f) (hg : TipBound f δ)
    (lo : -2<δ) (hi : δ<0) (i : Tip) :
    ∃ U∈𝓝 (halfPeriod i), UpperCover f U := by
  obtain ⟨C,w⟩ := hg i
  obtain ⟨b,hb,B⟩ := small_mass ((off_at_tip i).and w)
  let F := translated f (halfPeriod i)
  have e : ∀ y, y≠0 → mass y≤b → ContDiffAt ℝ 2 F y :=
    fun y hy k => h.smooth _ _ ((B _ k).1 hy)
  have nz {y} (hy : mass y∈Icc b b) : y≠0 :=
    fun eqn => (hb.trans_le hy.1).ne' ((mass_eq_zero_iff y).mpr eqn)
  have ne : (mass ⁻¹' Icc b b).Nonempty := by
    let v : Source := fun _ => Real.sqrt b/2
    have m : mass v=b := by unfold mass v; nlinarith [Real.sq_sqrt hb.le]
    exact ⟨v,m.ge,m.le⟩
  obtain ⟨z,hz,mx⟩ := (shell_compact b b).exists_isMaxOn (f:=F) ne
    (fun v hv => (e v (nz hv) hv.2).continuousAt.continuousWithinAt)
  let P := fun y => y∈regularPart → f y≤F z
  refine ⟨{y | P y},transfer_near (P:=P) ?_,halfPeriod i + wrap z,(B z hz.2).1 (nz hz),
    fun _ a => a⟩
  filter_upwards [(isOpen_lt mass_smooth.continuous continuous_const).mem_nhds
    (show mass (0:Source)<b by simpa [mass] using! hb)] with v hv
  intro hv'
  have vn : v≠0 := by
    intro eqn
    rw [eqn,wrap_zero,add_zero] at hv'
    exact hv' ⟨i,rfl⟩
  exact puncture_bound (d:=δ/2) (C:=C) (b:=b) (by linarith) (by linarith) e
    (fun y hy k => h.harmonic _ _ ((B y k).1 hy))
    (fun y hy k => (B y k).2 hy) (fun y hy => mx ⟨hy.ge,hy.le⟩) vn (le_of_lt hv)

end Ricci5.Kummer.FlatHodge
