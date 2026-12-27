import Ricci5.KummerMainInputPhase
import Ricci5.KummerMainSplit
import Ricci5.KummerALEProject

/-! # Classical curves for the complete three-component period ball -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Drift
variable {E : Triple}

theorem field_regular (b : E ∈ s.ball l) (i : Fin 3) :
    Terminal.Classical s.slab (s.field l E i) ∧
    ∀ j, ContinuousOn (s.field l E i j) s.slab.strip := by
  unfold field
  rw [Pi.add_apply,initial_form]
  have k := (models s.slab s.hz i).regular.smul (l^2)
  have d := k.forward.deriv.add (b i).deriv
  obtain ⟨_,n,g⟩ := k.global
  exact ⟨d, GlobalU.cont (g.add (b i).global) (add_nonneg n (s.budget_nn _)) d⟩

def around (s : Setup) (l : ℝ) (E : Triple) (u : Point) (z : ℝ) := s.period l E (u.1,z)
def sample (s : Setup) (l : ℝ) (E : Triple) (u : Point) (j : Slot) : Period :=
  fun i => s.field l E i j u

theorem around_d (h : u ∈ s.domain) (b : E ∈ s.ball l) (z : ℝ) :
    HasDerivAt (s.around l E u) (s.sample l E (u.1,z) .z) z :=
  hasDerivAt_pi.mpr fun i => (field_regular b i).1.space _ (mem h) _

theorem around_dd (h : u ∈ s.domain) (b : E ∈ s.ball l) (z : ℝ) :
    HasDerivAt (deriv (s.around l E u)) (s.sample l E (u.1,z) .zz) z := by
  rw [show deriv (s.around l E u) = fun y => s.sample l E (u.1,y) .z from
    funext fun y => (around_d h b y).deriv]
  exact hasDerivAt_pi.mpr fun i => (field_regular b i).1.second _ (mem h) _

theorem around_C2 (h : u ∈ s.domain) (b : E ∈ s.ball l) :
    ContDiff ℝ 2 (s.around l E u) := by
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun z => (around_d h b z).differentiableAt,by simp,
    contDiff_one_iff_deriv.mpr ⟨fun z => (around_dd h b z).differentiableAt,?_⟩⟩
  rw [show deriv (deriv (s.around l E u)) = fun y => s.sample l E (u.1,y) .zz from
    funext fun y => (around_dd h b y).deriv]
  apply continuous_pi
  exact fun i => ((field_regular b i).2 .zz).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => mem h

theorem around_regular (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) (z : ℝ) :
    ALE.regular (s.around l E u z) := by
  have i : (u.1,z) ∈ s.domain := h
  have := ref_pos i a
  exact (by positivity : 0 < s.ref l (u.1,z) ^ 2 / 4).trans_le (horizontal_lower i a b)

/-- The affine left extension supplies the one-sided initial derivative. -/
def across (s : Setup) (l : ℝ) (E : Triple) (u : Point) (t : ℝ) :=
  if t < s.b then s.period l E (s.b,u.2) + (t-s.b) • s.sample l E (s.b,u.2) .t
  else s.period l E (t,u.2)

theorem across_eq (h : u ∈ s.domain) (l : ℝ) (E : Triple) :
    s.across l E u u.1 = s.period l E u := ite_eq_right (not_lt.mpr h.1)

theorem across_d (h : u ∈ s.domain) (b : E ∈ s.ball l) :
    HasDerivAt (s.across l E u) (s.sample l E u .t) u.1 := by
  have k : HasDerivWithinAt (fun y => s.period l E (y,u.2)) (s.sample l E u .t)
      (Icc s.b s.p.T) u.1 :=
    hasDerivWithinAt_pi.mpr fun i => (field_regular b i).1.time _ _ (mem h)
  have r := k.congr (f₁:=s.across l E u)
    (fun _ i => ite_eq_right (not_lt.mpr i.1)) (across_eq h _ _)
  rcases h.1.eq_or_lt with e|p
  · have g : HasDerivAt (fun y => s.period l E (s.b,u.2) + (y-s.b) • s.sample l E u .t)
        (s.sample l E u .t) u.1 := by
      simpa using (((hasDerivAt_id' u.1).sub_const s.b).smul_const
        (s.sample l E u .t)).const_add (s.period l E (s.b,u.2))
    have y : (s.b,u.2) = u := Prod.ext e rfl
    have q : HasDerivWithinAt (s.across l E u) (s.sample l E u .t) (Iio s.b) u.1 := by
      refine g.hasDerivWithinAt.congr (fun t i => ?_) ?_
      · rw [across,ite_eq_left (show t<s.b from i),y]
      · rw [across_eq h,y,←e,sub_self,zero_smul,add_zero]
    exact (q.union r).hasDerivAt (by rw [Iio_union_Icc_eq_Iic s.time.le]; exact Iic_mem_nhds h.2)
  exact r.hasDerivAt (Icc_mem_nhds p h.2)

def baseline (s : Setup) (l : ℝ) (E : Triple) (B : Fn) (u : Point) :=
  ALE.coreForce (s.around l E u) (s.across l E u) u.2 u.1 (B u)

theorem cap_projection (h : u ∈ s.domain) (a : 0 < l)
    (b : E ∈ s.ball l) (B : Fn) :
    ALE.project (s.period l E u) (s.baseline l E B u) =
      Assembly.diffusion s.slab B u (s.field l E) := by
  refine (ALE.thermal (z:=u.2) (around_regular h a b) (around_C2 h b)
    (across_d h b).differentiableAt (across_eq h _ _) (B u)).trans ?_
  rw [(across_d h b).deriv,(around_dd h b _).deriv,(around_d h b _).deriv]
  funext i
  simp [Assembly.diffusion,heat,show s.slab.a = 1 from s.pars.speed,sample]

end Setup

end Ricci5.Kummer.Main
