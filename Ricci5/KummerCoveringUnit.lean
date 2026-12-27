import Ricci5.KummerCoveringRest
import Ricci5.KummerCoveringShell
import Ricci5.KummerShelterValid

/-! # Passing the stationary inequality through the double cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}
open Still (stop)
open Shelter (base modelAt)
variable [FlatShape] {d : Bool} {b η : ℝ}

def CoreSign : Prop := ∀ {v : Spin}, Mark.Band v → magnitude v = (1:ℝ)^2 →
  ∀ (d : Bool) (x : C2), price (Meridian.patch d) radial (stop v) x 0 ≤ -(3 / radial (v,x))

theorem cap_radius_pos (h : Mark.Band v) (x : C2) : 0 < radial (v,x) := by
  rw [radial_eq]
  exact Barrier.radius_pos h.scale_pos _

theorem cap_radius_smooth (h : Mark.Band v) (x : C2) : ContDiffAt ℝ ∞ radial (v,x) := by
  apply radial_smooth
  rw [magnitudeSq_eq]
  exact Barrier.arg_pos h.scale_pos _

theorem cap_drop (sig : CoreSign) (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (d : Bool) (x : C2) :
    radial (v,x) * price (Meridian.patch d) radial (stop v) x 0 ≤ -3 := by
  have p := cap_radius_pos h x
  refine (mul_le_mul_of_nonneg_left (sig h l d x) p.le).trans_eq ?_
  field_simp

theorem unit_drop (sig : CoreSign) (h : Mark.Band v) (l : magnitude v = (1:ℝ)^2)
    (k : 0 < flatNorm x) :
    shellRadius 1 (v,x) * price (base 1) (shellRadius 1) (stop v) x 0 ≤ -3 := by
  obtain ⟨d,m⟩ : ∃ d, lead d x ≠ 0 := by
    by_cases r : x.1 = 0
    · refine ⟨true,?_⟩
      change x.2 ≠ 0
      intro j
      simp [flatNorm,r,j] at k
    exact ⟨false,r⟩
  have j : Continuous (lead d) := by cases d; exact continuous_fst; exact continuous_snd
  have e : ∀ᶠ z : Spin × C2 in 𝓝 (v,x), lead d z.2 ≠ 0 :=
    (j.continuousAt.comp continuousAt_snd).eventually_ne m
  have n := cover_price (Shelter.covers h m) (Shelter.sound h k 1)
    (Meridian.patch_sound h _ _) (shell_regular (b:=1) k v) (cap_radius_smooth h _)
    (e.mono fun z a => (encode_radius a z.1).symm)
  rw [n,←encode_radius m]
  exact cap_drop sig h l d _

theorem model_drop (h : Mark.Band v) (k : 0 < flatNorm x)
    (l : ∀ y : C2, 0 < flatNorm y →
      shellRadius b (v,y) * price (base b) (shellRadius b) (stop v) y 0 ≤ -3) (η : ℝ) :
    shellRadius b (v,x) * price (modelAt η b) (shellRadius b) (stop v) x 0 ≤ -3 := by
  have i := Shelter.mass h k η
  have e : ∀ᶠ z in 𝓝 (v,x), shellRadius b z = shellRadius b (z.1,Shelter.inverse η z) := by
    filter_upwards [continuousAt_fst.tendsto.eventually h.nearby] with z g
    simp only [shellRadius,Shelter.inverse,(Twisted.stable (p:=(z.1,η)) g _).1]
  have n := cover_price (Shelter.covered h η b x) (Shelter.valid h k η b)
    (Shelter.sound h i b) (shell_regular (b:=b) k v) (shell_regular (b:=b) i v) e
  rw [n,e.self_of_nhds]
  exact l _ i

end Ricci5.Covering
