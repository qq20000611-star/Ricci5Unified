import Ricci5.KummerAveragingVolume

/-! # Support of the test integrand in fixed radial units -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

structure Frame (p : Ultrafilter ℕ) (T : ℝ) (A : ℕ → ℝ) (f₀ : ℕ → Field) (z : Y) : Prop where
  escapes : Escapes p
  pos : ∀ i, 0 < A i
  small : Tendsto A p (𝓝 0)
  live : ∀ᶠ v in joint p T z, 0 < f₀ v.1 v.2
  limit : Tendsto (fun v : ℕ × Y => f₀ v.1 v.2 / A v.1^2) (joint p T z) (𝓝 1)

def NearBand (A : ℕ → ℝ) (o : ℕ → EulerShell) (i : ℕ) :=
  coords (o i) ∈ ALE.box ∧ radius (A i) (o i) ≤ 5*Real.sqrt (A i)

theorem narrow (h : 0 < a) (t : a ≤ 1) (l : 0 < b) (u : b/a^2 ≤ 2)
    (m : rad b q.1 ≤ 4*VolumeRead.opening b) :
    radius a q ≤ 5*Real.sqrt a := by
  have x := pow_le_pow_left₀ (ALE.rad_pos l _).le m 4
  rw [ALE.rad_four,mul_pow,VolumeRead.opening_pow l] at x
  have e := (div_le_iff₀ (sq_pos_of_pos h)).mp u
  have d : a^2 ≤ 1 := pow_le_one₀ h.le t
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [radius,ALE.rad_four,mul_pow,show Real.sqrt a ^ 4 = (a^2) by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt h.le]]
  nlinarith [sq_nonneg b,sq_nonneg a]

theorem Frame.off (h : Frame p T A f₀ z)
    (u : ∀ᶠ i in p, ¬radius (A i) (o i) ≤ 5*Real.sqrt (A i))
    (K : Transverse.Kernel) (Q : ℕ → Y → Space4 → Mat4) :
    ∀ᶠ v in joint p T z, K.test (f₀ v.1 v.2) (Q v.1 v.2) (o v.1) = 0 := by
  filter_upwards [joint_fst.eventually u,joint_fst.eventually
    (h.small.eventually (ge_mem_nhds zero_lt_one)),h.live,
    h.limit.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with y l t v b
  have j : 4*VolumeRead.opening (f₀ y.1 y.2) < rad (f₀ y.1 y.2) (o y.1).1 :=
    lt_of_not_ge fun m => l (narrow (h.pos _) t v b m)
  simp only [Transverse.Kernel.test,K.off _ _ (_,_) v j,zero_mul,Finset.sum_const_zero]

end Ricci5.Averaging
