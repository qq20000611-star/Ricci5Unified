import Ricci5.KummerB2Models

/-! # Weighted peak exclusion with a separate extraction on each neck -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical ChartCompactness
open FlatHodge hiding OneForm
open FlatCone.Blowup MetricBounds
variable [shape : FlatShape] {A : Atlas Ω ι V}

namespace PhysicalAtlas
variable {H : PhysicalAtlas A} {τ : ℕ → Ω} {v : ℕ → V} {y : ℕ → Resolved} {e : ℕ → ℝ}

abbrev Normal (H : PhysicalAtlas A) (τ : ℕ → Ω) (ν : ℝ) (v : ℕ → V) (e : ℕ → ℝ) :=
  Normalized (fun n => (H.geom (τ n)).scale) ν (fun n => (H.geom (τ n)).energy)
    (fun n => H.form (τ n) (v n)) (fun n => H.form (τ n) (A.op (τ n) (v n))) 1 e

omit shape in
theorem restrict_charts (k : Degree (A.R/2) 2 (A.fields ν τ v)) (φ : ℕ → ℕ) :
    Degree (A.R/2) 2 (fun t : ℕ × ι => base A ν (τ ∘ φ) t.1 t.2 ((v ∘ φ) t.1)) :=
  k.comp (fun t : ℕ × ι => (φ t.1,t.2))

theorem Models.no_neck (h : H.Models) (u : H.Normal τ ν v e)
    (bnd : Degree (A.R/2) 2 (A.fields ν τ v))
    (peak : ∀ n, 1/2 ≤ H.weight (τ n) ν (v n) (y n))
    (marks : ConeMarks (fun n => (H.geom (τ n)).scale) y) : False := by
  obtain ⟨b,i,r,z,p,hr,ha,hz,unit,_,site⟩ := marks
  have rp : ∀ n, 0 < r n := fun n => (site n).1
  obtain ⟨φ,m,d,L⟩ := h.neck ν ⟨u.lo,u.hi⟩ τ ⟨u.collapse,u.cutoff,u.sep⟩ b r hr rp ha
  have hp : coord p ≠ 0 := by
    intro h₀
    rw [← mass_coord,h₀] at unit
    norm_num [Hopf.mass] at unit
  have W := u.subseq m
  have bd : ∀ᶠ n in atTop, FlatCone.Blowup.Bounds (coreRadius^2) (H.a (τ (φ n))) ν 1 (e (φ n))
      ((H.geom (τ (φ n))).cone b) (lifted (H.form (τ (φ n)) (v (φ n))) b) := by
    filter_upwards [W.bound,W.force] with n hn kn
    exact (H.realizes _ _).cone.bounds hn kn b
  have reg := L.chart.bounds (v:=v ∘ φ) (restrict_charts bnd φ)
  have zero := FlatCone.Blowup.no_peak (by core_bound) L.pos u.lo u.hi
    (hr.comp m.tendsto_atTop) (fun n => rp (φ n)) (ha.comp m.tendsto_atTop)
    W.small bd (compact_flat L.cone) reg hp ((coord.continuous.tendsto p).comp
      (hz.comp m.tendsto_atTop)) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨n,hn⟩ := zero.exists
  exact ((peak (φ n)).trans_eq ((H.realizes _ _).cone.at_site
    (P := (H.geom (τ (φ n))).scale) (ν := ν) (site (φ n)))).not_gt hn

theorem Models.no_peak (h : H.Models) (u : H.Normal τ ν v e)
    (bnd : Degree (A.R/2) 2 (A.fields ν τ v))
    (peak : ∀ n, 1/2 ≤ H.weight (τ n) ν (v n) (y n)) : False := by
  obtain ⟨φ,m,c,C,L⟩ := h.ends ν ⟨u.lo,u.hi⟩ τ ⟨u.collapse,u.cutoff,u.sep⟩
  have k := restrict_charts bnd φ
  have U := u.subseq m
  have a : CapControl (fun n => (H.geom (τ (φ n))).scale) ν
      (fun n => (H.geom (τ (φ n))).energy) (fun n => H.form (τ (φ n)) (v (φ n)))
      (fun n => H.form (τ (φ n)) (A.op (τ (φ n)) (v (φ n))))
      (fun n => (H.geom (τ (φ n))).cap) c :=
    ⟨L.cap_pos,fun n => (H.realizes _ _).cap,
      fun b => compact_cap (m:=fun n => (H.geom (τ (φ n))).cap b) U.sep (L.cap b),
      fun b i => (L.cap_map b i).bounds (v := v ∘ φ) k⟩
  obtain ⟨ψ,m',flat|neck⟩ := a.away (y:=y ∘ φ) U (by norm_num : (0:ℝ)<1/2)
    (Eventually.of_forall fun n => peak (φ n))
  · have ext : ExteriorControl (fun n => (H.geom (τ (φ n))).scale)
        (fun n => (H.geom (τ (φ n))).energy) (fun n => H.form (τ (φ n)) (v (φ n)))
        (fun n => H.form (τ (φ n)) (A.op (τ (φ n)) (v (φ n))))
        (fun n => (H.geom (τ (φ n))).flat) C :=
      ⟨L.flat_pos,fun n => (H.realizes _ _).exterior,compact_flat L.flat,
        L.flat_map.bounds (v:=v ∘ φ) k⟩
    exact (ext.subseq m').exclude (U.subseq m') (by norm_num : (0:ℝ)<1/2)
      (Eventually.of_forall fun n => peak (φ (ψ n))) flat
  exact h.no_neck (τ:=τ ∘ φ ∘ ψ) (v:=v ∘ φ ∘ ψ) (y:=y ∘ φ ∘ ψ)
    (U.subseq m') (restrict_charts bnd (φ ∘ ψ)) (fun n => peak (φ (ψ n))) neck

end PhysicalAtlas
end Ricci5.Kummer.AxialGauge
