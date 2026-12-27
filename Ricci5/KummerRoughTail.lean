import Ricci5.KummerLinearInterior
import Ricci5.KummerRoughShrink

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single bound valid for all sufficiently late members of a
sequence. The data at the centre need only converge there. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
variable {m : MetricField} {v : E → E} {S : Set E} {α t L M r : ℝ}
open ChartCompactness
variable {O : Set E} {o : E} {R U J s : ℝ}

theorem RoughChart.restrict (h : RoughChart m v r O o s α U J L)
    (hR : 0<R) (sub : R≤s) (ha : 0≤α) : RoughChart m v r O o R α U J L := by
  have inc : closedBall o R ⊆ closedBall o s := closedBall_subset_closedBall sub
  exact ⟨⟨hR,h.field.nonneg,h.field.domain,inc.trans h.field.inside,h.field.smooth,
    fun j x hx => h.field.bound j x (inc hx)⟩,fun x hx => h.regular x (inc hx),
    h.connection.restrict inc hR.le sub ha,fun j => (h.forcing j).restrict inc hR.le sub ha⟩

def ChartData (p : E) (α : ℝ) (m : ℕ → MetricField) (v : ℕ → E → E) : Prop :=
  ∃ s r U J L : ℝ, 0<s ∧ 0<r ∧
    (∀ᶠ n in atTop, ∃ O : Set E, RoughChart (m n) (v n) r O p s α U J L) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, AtCenter (m n) r p ε

def InteriorAt (p : E) (α : ℝ) (v : ℕ → E → E) : Prop :=
  ∃ R C : ℝ, 0<R ∧ ∀ᶠ n in atTop, OnBall (v n) p R α C

variable {g : ℕ → MetricField} {w : ℕ → E → E}

theorem ChartData.interior (h : ChartData o α g w) (ha : 0<α) (hb : α<1) :
    InteriorAt o α w := by
  obtain ⟨s,r,U,J,L,hs,_,data,lim⟩ := h
  obtain ⟨ε,K,δ,η,he,e⟩ := parameters ha hb
  obtain ⟨R,hR,sub,one,small,osc⟩ := radius_choice ha hs he e.eta L
  obtain ⟨n,O,h⟩ := data.exists
  obtain ⟨C,H⟩ := e.uniform hR one h.field.nonneg (h.forcing 0).nonneg small o
  refine ⟨R/6,C,by positivity,?_⟩
  filter_upwards [data,lim (ε/2) (half_pos he)] with n hn close
  obtain ⟨O,b⟩ := hn
  exact H _ _ r O (b.restrict hR sub ha.le)
    (b.connection.coeff hs hR sub ha he osc close)

theorem InteriorAt.change_frame (B T : E →L[ℝ] E) (h : InteriorAt (T o) α w) (ha : 0≤α) :
    InteriorAt o α (fun n x => B (w n (T x))) := by
  obtain ⟨R,C,hR,b⟩ := h
  obtain ⟨s,hs,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (T.continuous.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (T o) hR))
  refine ⟨s,_,hs,b.mono fun n hn => hn.transport B T ha
    (fun x hx => inc hx)⟩

theorem open_of_local {Ω : Set E} (ha : 0<α) (h : ∀ p∈Ω, InteriorAt p α w) :
    OpenC2Bounds Ω w := by
  intro p hp
  obtain ⟨R,C,hR,b⟩ := h p hp
  refine ⟨R,C,α,hR,ha,?_⟩
  filter_upwards [b] with n hn
  have p0 : p ∈ closedBall p R := mem_closedBall_self hR.le
  exact ⟨hn.value _ p0,fun y hy => ⟨hn.reg _ (ball_subset_closedBall hy),
    hn.grad _ (ball_subset_closedBall hy),hn.second _ (ball_subset_closedBall hy),
    hn.osc _ (ball_subset_closedBall hy) _ p0⟩⟩

end SecondOrder
end Ricci5.Kummer.Schauder
