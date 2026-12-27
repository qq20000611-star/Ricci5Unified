import Ricci5.KummerFluxSmooth

/-! # A scaled first variation of the spatial Ricci tensor -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

set_option synthInstance.maxSize 6000
open Kummer Kummer.CanonicalForm Kummer.Residual
open Kummer.AxisHeat (Ix)
open Canvas (Room frame)
open Pencil (Sheet Stroke Input Positive)
variable {G H : Input C2} {g h : Jet Room} {b : Sharp Room} {s r : ℝ}
    {u w : Stroke} {K : Sheet C2} {p : C2} {x y : Room}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {M : Reduction.Model D} {e : D} {c : D × ℝ}
    {I : Type} {f : Filter I} {P : I → D × ℝ} {V : I → Jet Room} {ε : I → ℝ}

structure Control (f : Filter I) (M : Reduction.Model D) (P : I → D × ℝ)
    (ε : I → ℝ) (V : I → Jet Room) (e : D) (h : Jet Room) : Prop where
  ready : Reduction.Ready M e
  location : Tendsto P f (𝓝 (e,0))
  jet : Tendsto V f (𝓝 h)
  scale : Tendsto ε f (𝓝 0)
  pos : ∀ᶠ i in f, 0 < ε i
  price : Tendsto (fun i => (ε i)⁻¹ * M.price (P i)) f (𝓝 0)
  dead : ∀ᶠ i in f, Dormant (M.input (P i))

namespace Control
variable (u₀ : Control f M P ε V e h)
include u₀

omit [FiniteDimensional ℝ D] in
theorem base_limit (x y : Room) :
    Tendsto (fun i => (ε i)⁻¹ * part (M.input (P i)) 0 x y) f (𝓝 0) := by
  obtain ⟨g,d,q⟩ := u₀.ready.gain x y
  have r := u₀.price.mul (d.continuousAt.tendsto.comp u₀.location)
  have w := r.div_const 2
  rw [zero_mul,zero_div] at w
  apply w.congr'
  filter_upwards [u₀.location.eventually q,u₀.dead] with i l j
  simp only [Function.comp_apply,mul_assoc,← l,j x y]
  ring

theorem grows (x y : Room) :
    ∃ v, Tendsto (fun i => (ε i)⁻¹ * part (M.input (P i)) (ε i • V i) x y) f (𝓝 v) := by
  let A (i : I) := ((P i,V i),ε i)
  have t : Tendsto A f (𝓝 (((e,0),h),0)) :=
    (u₀.location.prodMk_nhds u₀.jet).prodMk_nhds u₀.scale
  have d := value_smooth (h:=h) u₀.ready x y
  have r := (u₀.base_limit x y).add
    ((Division.smooth_split d).continuousAt.tendsto.comp t)
  refine ⟨_,r.congr' ?_⟩
  filter_upwards [u₀.pos,t.eventually (Division.factor (d.of_le (by simp)))] with i k j
  simp only [value_eq,point,inset,A,zero_smul,smul_eq_mul] at j
  simp only [Function.comp_apply,A]
  field_simp
  linarith

end Control

end Ricci5.Flux

