import Ricci5.KummerCliffFibre

/-! # Vanishing scale and amplitude at the event angle -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}

open Nonlinear (order)

def age (L : Kummer.Main.Setup) (t : ℝ) := L.b + (t+stop L)
def clock (L : Kummer.Main.Setup) (t : ℝ) := L.ρ (age L t,L.z)
def amplitude (s₀ : Solution L l) (t : ℝ) := clock L t ^ (order+1) / mass s₀ t

omit [FlatShape] in
theorem age_limit (L : Kummer.Main.Setup) : Tendsto (age L) (𝓝[<] stop L) (𝓝[<] L.p.T) := by
  have a : age L (stop L) = L.p.T := by unfold age stop Outside.duration; ring
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [← a]
    exact (show Continuous (age L) from by unfold age; fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [late L] with t k
  change age L t < _
  rw [← a]
  exact add_lt_add_right (add_lt_add_left k.2 _) _

theorem phase_period (s₀ : Solution L l) (t : ℝ) :
    phase s₀ t = L.period l s₀.X (age L t,L.z) := by rw [phase_eq]; rfl

theorem scale_limit (s₀ : Solution L l) : Tendsto (mass s₀) (𝓝[<] stop L) (𝓝 0) := by
  have e := (L.collapse s₀.small.pos s₀.mem (c:=L.z) (Or.inl rfl)).comp (age_limit L)
  exact e.congr' (Eventually.of_forall fun t => by
    rw [mass,phase_period]
    rfl)

omit [FlatShape] in
theorem clock_limit (L : Kummer.Main.Setup) : Tendsto (clock L) (𝓝[<] stop L) (𝓝 0) := by
  have u : Tendsto (fun t => L.ρ (t,L.z)) (𝓝[<] L.p.T) (𝓝 0) := by
    have k := ((continuous_const (y:=L.p.T)).sub continuous_id).sqrt.tendsto L.p.T
    simpa [Kummer.Main.Setup.ρ,Terminal.Mirror.σ,Terminal.Mirror.q] using
      k.mono_left (nhdsWithin_le_nhds (s:=Iio L.p.T))
  exact u.comp (age_limit L)

theorem admissible (d : t ∈ Ioo 0 (stop L)) : (age L t,L.z) ∈ L.domain :=
  Reading.clock (Epoch.active (near_central d)) _

theorem lower_bound (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) :
    Real.sqrt L.d.floor * l * clock L t ^ ((L.p.m:ℝ)+1/2) / 2 ≤ mass s₀ t := by
  have h := admissible d
  rw [mass,phase_period]
  exact le_trans (div_le_div_of_nonneg_right (Kummer.Main.Setup.reference_lower h s₀.small.pos.le)
    (by norm_num)) (Kummer.Main.Setup.comparable h s₀.small.pos s₀.mem).1

theorem amplitude_limit (s₀ : Solution L l) :
    Tendsto (amplitude s₀) (𝓝[<] stop L) (𝓝 0) := by
  let b := Real.sqrt L.d.floor * l
  have p : 0 < b := mul_pos (Real.sqrt_pos.mpr L.d.floor_pos) s₀.small.pos
  have c : Tendsto (fun t => 2/b * clock L t ^ (1744:ℕ)) (𝓝[<] stop L) (𝓝 0) := by
    simpa using ((clock_limit L).pow 1744).const_mul (2/b)
  have k (t : ℝ) (u : t ∈ Ioo 0 (stop L)) : 0 < clock L t :=
    Kummer.Main.Setup.pos (admissible u)
  apply squeeze_zero' _ _ c
  · exact (late L).mono fun t d => div_nonneg (Real.rpow_pos_of_pos (k t d) _).le
      (mass_pos s₀ d).le
  filter_upwards [late L] with t d
  have a : L.p.m = 1000 := by rw [s₀.parameters]; rfl
  have e : order + 1 = (1744:ℕ) + ((L.p.m:ℝ)+1/2) := by rw [a]; norm_num [order]
  have y := k t d
  have u := Real.rpow_pos_of_pos y ((L.p.m:ℝ)+1/2)
  refine le_trans (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos y _).le
    (show 0 < b * clock L t ^ ((L.p.m:ℝ)+1/2) / 2 from half_pos (mul_pos p u)) (lower_bound s₀ d))
    (le_of_eq ?_)
  rw [e,Real.rpow_add y,Real.rpow_natCast]
  field_simp

end Ricci5.Cliff
