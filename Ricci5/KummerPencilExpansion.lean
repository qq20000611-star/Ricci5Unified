import Ricci5.KummerPencilInput
import Ricci5.KummerB4Degrees
import Ricci5.KummerB4Frozen

/-! # Exact split into a reference force, a change of linear operator, and a quadratic error -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}
variable {G : Input X}

namespace Input

variable (G : Input X)
def moving : Base X := (G.shift,G.base,G.ref,1,G.twist,G.motion,G.slope,0,0)
def rest : Base X := (0,G.fixed,G.ref,1,0)

variable (a : Frame (Space X) ι) (h : Jet (Space X)) (y z : Space X)
def free := G.moving.baseline a y z G.dt
def linear := G.moving.action a y z (h,0) - G.rest.action a y z (h,0)
def high (g : Jet (Space X)) := Base.quadTerm a y z (G.moving.parameters g (G.inv g)) h

theorem stationary : G.rest.action a y z (h,0) = -lich a G.fixed G.ref h y z := by
  simp only [Base.action,rest,Base.metric,Base.sharp,Base.speed,Base.shift,Base.drift,
    Base.material_zero,Shift.zero_split,zero_apply,one_mul,zero_sub]

theorem insert (m : G.Valid h) :
    G.flow a h y z = G.free a y z + G.moving.action a y z (h,0) + G.high a h y z h := by
  have e : G.moving.Valid := ⟨m.shear,m.metric⟩
  have i := G.moving.insertion a y z e G.dt (h,0) m.sym m.total
  rw [Base.value,add_zero] at i
  rw [flow_eq]
  exact i

theorem split (m : G.Valid h) :
    G.source a h y z = -(G.free a y z + G.linear a h y z + G.high a h y z h) := by
  rw [source_eq,insert G a h y z m,linear,stationary]
  ring

theorem linear_scale (r : ℝ) : G.linear a (r • h) y z = r * G.linear a h y z := by
  have e : (r • h,(0 : Form (Space X))) = r • (h,(0 : Form (Space X))) := by
    change (r • h, (0 : Form (Space X))) = (r • h, r • (0 : Form (Space X)))
    rw [smul_zero]
  rw [linear,e,linear,Base.action_smul,Base.action_smul,mul_sub]

theorem high_scale (r : ℝ) (g : Jet (Space X)) :
    G.high a (r • h) y z g = r^2 * G.high a h y z g :=
  (Base.quad_degree a y z).scale (G.moving.parameters g (G.inv g)) h r

theorem normalized (r : ℝ) (m : G.Valid (r • h)) :
    G.source a (r • h) y z =
      -(G.free a y z + r * G.linear a h y z + r^2 * G.high a h y z (r • h)) := by
  rw [split G a _ y z m,linear_scale,high_scale]

end Input

end Ricci5.Pencil
