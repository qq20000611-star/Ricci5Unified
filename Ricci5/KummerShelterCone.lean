import Ricci5.KummerGainFree
import Ricci5.KummerTwistedCone
import Ricci5.KummerMarkRegular

/-! # A smooth cone family with independent signed area and phase variables -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

def lift (b : ℝ) (v : Spin) (q : C2) : Spin →L[ℝ] C2 :=
  bundle (fun w => -ALE.coverShift (b*magnitude v) (spin v w) q)
    (by intro w z; rw [spin_add, cover_add]; abel)
    (by intro a w; rw [spin_smul,cover_smul,smul_neg])

variable [FlatShape]

def base (b : ℝ) : Sheet C2 :=
  ⟨fun z => cone (b*magnitude z.1) z.2, fun z => lift b z.1 z.2⟩

theorem cover_smooth (k : 0 < flatNorm (A p)) (l : ContDiffAt ℝ ∞ c p)
    (m : ContDiffAt ℝ ∞ A p) (h : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun y => ALE.coverShift (c y) (g y) (A y)) p := by
  have u : ContDiffAt ℝ ∞ (fun y => flatNorm (A y)) p := by unfold flatNorm; fun_prop
  have e : ∀ t v y, ALE.coverShift t v y = ALE.orbit v y - ALE.tiltError t v y := by
    intro t v y
    rw [←ALE.shift_error,sub_sub_cancel]
  have z := add_pos_of_pos_of_nonneg (sq_pos_of_pos k) (sq_nonneg (c p))
  simp_rw [e,ALE.tiltError,ALE.loss,ALE.turn,ALE.rad_sq]
  exact (orbit_smooth h m).sub ((contDiffAt_const.sub (u.div
    (((u.pow 2).add (l.pow 2)).sqrt z.ne') (Real.sqrt_pos.mpr z).ne')).smul
      (orbit_smooth (ALE.planar_smooth.contDiffAt.comp _ h) m))

theorem lift_smooth (h : Band (f p)) (k : 0 < flatNorm (A p))
    (j : ContDiffAt ℝ ∞ c p) (l : ContDiffAt ℝ ∞ f p) (m : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (fun y => lift (c y) (f y) (A y)) p := by
  apply linear_smooth
  intro w
  exact (cover_smooth k (j.mul ((ALE.regular.area h.1).comp _ l)) m
    (spin_smooth h l (contDiffAt_const (c:=w)))).neg

theorem moving (h : Band v) (k : 0 < flatNorm q) (b : ℝ) :
    Sheet.Moving base b v q := by
  have l : ContDiffAt ℝ ∞ (fun p : ℝ × Spin × C2 => p.1*magnitude p.2.1) (b,v,q) :=
    contDiffAt_fst.mul ((ALE.regular.area h.1).comp (f:=fun p : ℝ × Spin × C2 => p.2.1)
      (b,v,q) contDiffAt_snd.fst)
  constructor
  · simp only [base]
    apply form_smooth (fun _ => Twisted.cone_symm _ _)
    intro j
    simp only [cone_diag]
    exact Twisted.uncut_regular k l contDiffAt_snd.snd contDiffAt_const
  exact lift_smooth (p:=(b,v,q)) (c:=Prod.fst) (A:=fun y => y.2.2) (f:=fun y => y.2.1)
    h k contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

end Ricci5.Shelter
