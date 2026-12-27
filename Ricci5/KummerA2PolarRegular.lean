import Ricci5.KummerA2PolarBounds

/-! # Character of the first spatial derivatives and the C¹⁺α input -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F H : Field} {G : Ix → Field} {D D' : Set Y}
  {T α θ p M N s : ℝ} {c : Parity} {L : Cover}

theorem Spatial.polarize {i : Ix} {t : ℝ} (h : Spatial i F H t) (s : ℝ) :
    Spatial i (polar s F) (polar (s*reflectSign i) H) t := by
  intro x
  have lin (v : ℝ) : reflect (x+v • e i) = reflect x + (v*reflectSign i) • e i := by
    change reflection (x+v • e i) = _
    rw [map_add,map_smul,reflection_apply,reflection_apply,reflect_basis,smul_smul]
  have rule := (h (reflect x)).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).mul_const (reflectSign i)) (by simp)
  have full := ((h x).add (rule.const_mul s)).div_const 2
  simp only [Function.comp_def,smul_eq_mul,one_mul] at full
  simp only [polar,invert_apply,lin]
  convert full using 1
  ring

def polarGradient (s : ℝ) (G : Ix → Field) (i : Ix) := polar (s * reflectSign i) (G i)

theorem Regular.polarize (h : Regular T α M F G) (c : Parity) :
    Regular T α M (polar c.val F) (polarGradient c.val G) := by
  have j : MapsTo inversion.apply (slab T) (slab T) :=
    fun _ hx => (inversion.slab_eq T _).mpr hx
  exact ⟨h.frac,h.nn,fun i t ht => (h.spatial i t ht).polarize _,
    h.sup.polarize h.sup j c.abs,h.tick.polarize h.tick j c.abs,
    fun i => (h.gradient i).polarize (h.gradient i) j (by simp [abs_mul]),
    fun i => (h.derivative i).polarize (h.derivative i) j (by simp [abs_mul])⟩

end Ricci5.Kummer.AxisHeat
