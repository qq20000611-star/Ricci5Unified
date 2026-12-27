import Ricci5.KummerRoughFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A local criterion for C² compactness on a varying metric. Only
the limit of the metric at the centre is used in choosing a frame.
No quantitative bound on a derivative of the solution is an input. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix ChartCompactness

variable {Ω : Set E} {p : E} {α : ℝ} {g : ℕ → MetricField} {v : ℕ → E → E}
  {A : Square} {G : MetricField}

def frame (h : A.PosDef) : Square := (exists_frame h).choose

theorem frame_unit (h : A.PosDef) : IsUnit (frame h).det := (exists_frame h).choose_spec.1

theorem frame_eq (h : A.PosDef) : A = (frame h)ᵀ * frame h := (exists_frame h).choose_spec.2

def Tests (p : E) (α : ℝ) (g : ℕ → MetricField) (v : ℕ → E → E) (B : Square) : Prop :=
  ∃ s U J L : ℝ, 0<s ∧ ∀ᶠ n in atTop, ∃ O : Set E,
    RoughChart (frameMetric B (g n)) (frameForm B (v n)) 1 O (act B p) s α U J L

theorem Tests.interior (ha : 0<α) (hb : α<1) (hA : A.PosDef)
    (lim : Tendsto (fun n => g n p) atTop (𝓝 A))
    (h : Tests p α g v (frame hA)) : InteriorAt p α v := by
  let B := frame hA
  have unit := frame_unit hA
  have converges := frame_limit unit (frame_eq hA) lim
  obtain ⟨s,U,J,L,hs,H⟩ := h
  have data : ChartData (act B p) α (fun n => frameMetric B (g n))
      (fun n => frameForm B (v n)) :=
    ⟨s,1,U,J,L,hs,one_pos,H,center_converges converges⟩
  have bound := InteriorAt.change_frame (o:=p) (act Bᵀ) (act B) (data.interior ha hb) ha.le
  have back : (fun n x => act Bᵀ (frameForm B (v n) (act B x))) = v := by
    funext n x
    exact frame_recover unit (v n) x
  rw [back] at bound
  exact bound

def LocalTests (Ω : Set E) (α : ℝ) (g : ℕ → MetricField) (G : MetricField)
    (v : ℕ → E → E) : Prop :=
  ∀ p∈Ω, ∀ h : (G p).PosDef, Tests p α g v (frame h)

theorem LocalTests.open_bound (h : LocalTests Ω α g G v) (ha : 0<α) (hb : α<1)
    (pos : ∀ p ∈ Ω, (G p).PosDef)
    (jets : ∀ p ∈ Ω, MetricTwoJetLimit atTop (fun _ : ℕ => p) p g G) :
    OpenC2Bounds Ω v := by
  apply open_of_local ha
  intro p hp
  have lim : Tendsto (fun n => g n p) atTop (𝓝 (G p)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ((jets p hp).entries i k).value
  exact Tests.interior ha hb (pos p hp) lim (h p hp (pos p hp))

end SecondOrder
end Ricci5.Kummer.Schauder
