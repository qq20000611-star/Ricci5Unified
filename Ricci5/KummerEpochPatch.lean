import Ricci5.KummerEpochSecond
import Ricci5.KummerMatchFlowHeat
import Ricci5.KummerRenderSolved

/-! # Localizing the solution to the final half of the existence interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

def stop (L : Setup) := duration L / 2
def region (L : Setup) (A : Site) := Ioo (0:ℝ) (stop L) ×ˢ BaseMetric.domain patch A
def line (s₀ : Solution L l) (z : Y) :=
  Rhythm.line L l s₀.X (z.1+stop L) (height z.2)
def perturb (s₀ : Solution L l) (A : Site) (j : J) :=
  read (stop L) (A.take s₀.U j)

omit [FlatShape] in
theorem positive (L : Setup) : 0 < stop L := half_pos (duration_pos L)

theorem interior (L : Setup) (A : Site) :
    Bootstrap.Interior (stop L) L.p.α (region L A) :=
  ⟨isOpen_Ioo.prod (BaseMetric.domain_open _ _),fun _ m => ⟨m.1.1.le,m.1.2.le⟩,
    positive L,fun _ m => m.1.1,L.p.holder⟩

theorem late (m : z ∈ region L A) : z.1 + stop L ∈ Ioo (duration L/2) (duration L) := by
  have d := m.1
  unfold stop at *
  constructor <;> linarith [d.1,d.2]

theorem time (m : z ∈ region L A) : Interior (stop L) (duration L) (stop L) z :=
  ⟨m.1,(positive L).trans (late m).1,(late m).2⟩

theorem active (m : z ∈ region L A) : z.1+stop L ∈ Ico 0 (duration L) :=
  ⟨(time m).old.1.le,(time m).old.2⟩

variable (s₀ : Solution L l)

theorem band (m : z ∈ region L A) : Mark.Band (line s₀ z).value := by
  have b := s₀.valid.band _ (active m) (Circle.exp (height z.2))
  rw [Rhythm.read s₀.mem (active m)] at b
  exact b

theorem select (m : z ∈ region L A) :
    ∃ a : Stage L, a.l = l ∧ a.H = s₀.X ∧ Interior (stop L) a.T (stop L) z := by
  obtain ⟨a,d,e,k⟩ := MomentFlow.selected s₀.prepared s₀.mem (active m).2
  exact ⟨a,d,e,m.1,(time m).old.1,k⟩

end Ricci5.Epoch
