import Ricci5.KummerChannelLow
import Ricci5.KummerIntrinsicBounds
import Ricci5.KummerIntrinsicLocation

/-! # Transporting weighted cap estimates through a varying comparison chart -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

open LocalCoords
variable {m n : Ix → Ix → Field}

open Motion LocalMetric
variable {p : Motion.Z}

variable {X : Type*} [TopologicalSpace X] {U₀ : Set ℝ} {w : ℝ × X}

variable {A B : Patch X} {l : A.Chart T α} {d : B.Chart T α}

open Intrinsic
variable {r : RawAtlas X T α (Ioo 0 T)} {L : Motion.Family} {u : ℝ → Space5} {δ₀ : ℝ → ℝ}

def Meets (r : RawAtlas X T α (Ioo 0 T)) (L : Motion.Family) (u : ℝ → Space5) (t : ℝ) :=
  ∃ A ∈ r.atlas.tiles, ∃ F : Space5 → Space5, (t,F (u t)) ∈ A.target ∧
    Low (L t) (A.metric t) F (u t)

theorem from_bounds (e : Bounds T L u δ₀)
    (d : ∀ᶠ t in 𝓝[<] T, Meets r L u t)
    (h : ∀ᶠ t in 𝓝[<] T, Tangential (L t) (u t 0) (tailCov (u t))) :
    World.Escape r.atlas T := by
  let V (t : ℝ) (W : MetricField × (Space5 → Space5)) := Low (L t) W.1 W.2 (u t)
  let K (t : ℝ) := Classical.epsilon (V t)
  have l : ∀ᶠ t in 𝓝[<] T, V t (K t) := by
    filter_upwards [d] with t f
    obtain ⟨A,_,F,_,m⟩ := f
    exact Classical.epsilon_spec (p:=V t) ⟨(A.metric t,F),m⟩
  have g := e.probe (H:=fun t => (K t).1) (F:=fun t => (K t).2) l
  let P (t : ℝ) (G : MetricField) := Matches (L t) G (u t) ∧
    ∃ A ∈ r.atlas.tiles, ∃ y : Space5, (t,y) ∈ A.target ∧
      riemannNorm G (u t) = riemannNorm (A.metric t) y
  let Q t := Classical.epsilon (P t)
  have p : ∀ᶠ t in 𝓝[<] T, P t (Q t) := by
    filter_upwards [d,h] with t f j
    obtain ⟨A,m,F,k,b⟩ := f
    obtain ⟨G,O,i,c,n⟩ := b.located j
    exact Classical.epsilon_spec (p:=P t) ⟨G,i,A,m,_,k,by rw [c.riemannNorm,n]⟩
  intro C
  filter_upwards [p,(g.escape (G:=Q) (p.mono fun _ q => q.1)).eventually (eventually_ge_atTop C)]
    with t i k
  obtain ⟨A,m,y,d,v⟩ := i.2
  exact ⟨A,m,y,d,k.trans_eq v⟩

end Ricci5.Channel
