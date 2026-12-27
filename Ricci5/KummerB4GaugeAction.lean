import Ricci5.KummerB4Models

/-! # Linearity of the fixed regular gauge in a split metric -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def gaugeLie (x y : Space X) (q : Shift X × Jet (Space X)) (u : Gauge X) :=
  lie q.2 u.1 (q.1.insert u.1 u.2) x y

variable (x y : Space X) (u v : Gauge X) (b : Shift X) (g : Jet (Space X))
theorem gauge_add :
    gaugeLie x y (b,g) (u+v) = gaugeLie x y (b,g) u + gaugeLie x y (b,g) v := by
  simp only [gaugeLie,lie,Shift.insert_apply,Prod.fst_add,Prod.snd_add,
    add_apply,map_add,smul_add]
  ring

theorem gauge_mul (s : ℝ) :
    gaugeLie x y (b,g) (s • u) = s * gaugeLie x y (b,g) u := by
  simp only [gaugeLie,lie,Shift.insert_apply,Prod.smul_fst,Prod.smul_snd,smul_apply,
    map_smul,map_add,add_apply,smul_eq_mul]
  ring

theorem gauge_degree : Homogeneous 1 (gaugeLie x y (X:=X)) where
  smooth := by unfold gaugeLie lie; fun_prop
  scale p h s := by simpa only [pow_one,smul_eq_mul] using gauge_mul x y h p.1 p.2 s

end Ricci5.Kummer.Residual
