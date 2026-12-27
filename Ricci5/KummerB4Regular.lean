import Ricci5.KummerB4Nonlinear

/-! # Regular flat-reference source and its explicit quadratic formula -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (a : Frame V ι) (f : Form V) (b : Sharp V) (h : Jet V)
def flatLap (x y : V) := ∑ i, h.dd (a.e i) (b (a.l i)) x y

theorem const_conn : christ b (Jet.const f).d = 0 := by
  ext x y
  have e : koszul (Jet.const f).d x y = 0 := by ext; simp [koszul_apply,Jet.const,Jet.d]
  rw [christ_apply,e,map_zero]; rfl

theorem const_dc : dc b (Jet.const f) = 0 := by
  ext t x y
  have e : koszulL ((Jet.const f).dd t) x y = 0 := by
    ext; simp [koszulL,koszul_apply,Jet.const,Jet.dd]
  simp [dc_apply,e,const_conn]

theorem const_ricci (x y : V) : ricci a (Jet.const f) b x y = 0 := by
  simp [ricci,Frame.tr,riem,curve_apply,const_conn,const_dc]

theorem flat_grad : grad (christ b (Jet.const f).d) h = h.d := by
  ext; simp [grad_apply,const_conn]

theorem flat_hess : hess (christ b (Jet.const f).d) (dc b (Jet.const f)) h = h.dd := by
  ext; simp [hess_apply,gradD_apply,const_conn,const_dc]

theorem flat_lichnerowicz (x y : V) :
    lich a (Jet.const f) b h x y = flatLap a b h x y := by
  simp [lich,rough,flatLap,rmAct,riem,curve_apply,const_conn,const_dc,const_ricci,
    hess_apply,gradD_apply]

def regularHeat (dt : Form V) (x y : V) := dt x y - flatLap a b h x y
def regularQ (k : ℝ) (r : Sharp V) (x y : V) :=
  -(k-1) * flatLap a b h x y + k * (principal a h.dd (-r.comp (h.val.comp b)) x y +
    quadratic a h.d (f+h.val) r x y)

variable {f b h} {r : Sharp V}
theorem regular_split (m : (Jet.const f).Metric b) (s : h.Sym)
    (u : (Jet.const f+h).Metric r) (dt : Form V) (k : ℝ) (x y : V) :
    dt x y + k * modified a (Jet.const f) b (Jet.const f+h) r x y =
    regularHeat a b h dt x y + regularQ a f b h k r x y := by
  rw [Expansion.comparison m s u,const_ricci,flat_lichnerowicz,flat_grad,flat_hess,
    regularHeat,regularQ,Jet.add_val,show (Jet.const f).val = f from rfl]
  ring

end Ricci5.Kummer.Residual
