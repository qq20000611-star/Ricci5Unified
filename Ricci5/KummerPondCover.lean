import Ricci5.KummerPondChart

/-! # Every physical point is observed at the center of an enlarged cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

open CapRead (realPoint site)
open CapScale (dilate)
variable {q : C2} {b : Tip} {d : Bool}

theorem place (a : Stage L) (m : t ∈ Icc 0 a.T) (P : FiveManifold) :
    (∃ q : Probe a, q.t = t ∧ project q.x = P) ∨
      ∃ q : Core a, q.t = t ∧ realPoint q.b q.d (dilate q.mass q.p) q.u = P := by
  let r := Mark.scale (a.path t P.2)
  let u := (P.2 : ℂ).arg
  have y : Circle.exp u = P.2 := Circle.exp_arg _
  have g : 0 < r := (a.valid.ready.band _ _).scale_pos
  suffices h : (∃ q : Probe a, q.t = t ∧ project q.x = P) ∨
      ∃ b d p, ‖p‖ ≤ 4 ∧ P = realPoint b d (dilate r p) u by
    rcases h with l|⟨b,d,p,k,v⟩
    · exact .inl l
    let q : Core a := ⟨t,u,b,d,p,m,abs_le.mp (Complex.abs_arg_le_pi _),k⟩
    have s : q.mass = r := by change Mark.scale (a.path t (Circle.exp u)) = r; rw [y]
    exact .inr ⟨q,rfl,by rw [s]; exact v.symm⟩
  by_cases h : blowdown P.1 ∈ Kummer.regular
  swap
  · exact .inr (exceptional h g y)
  obtain ⟨x,l,v⟩ := Outside.project_onto _ h
  by_cases s : r ≤ ρ x
  · exact .inl ⟨⟨t,x,l,m,by rw [v]; exact s⟩,rfl,v⟩
  obtain ⟨b,q,d,k⟩ := Outside.closest l
  have e : flatNorm q ≤ 4*r^2 := by
    have p := Real.sq_sqrt (show 0 ≤ flatNorm q from
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    nlinarith [Real.sqrt_nonneg (flatNorm q)]
  have w : 256*r < AxialFamily.patch := a.aperture _ _
  have t' := CapLens.tiny w.le
  unfold AxialFamily.patch at w
  obtain ⟨i,j⟩ := d.stem l (by nlinarith : flatNorm q < coreRadius^2)
  obtain ⟨a',p,z,f⟩ := presentation j.inside g
    (((encode_pullbacks i j.lead_ne).1).trans_le e) b i u
  refine .inr ⟨b,a',p,z,?_⟩
  rw [←f,←v,j.present]
  exact Prod.ext rfl ((congrArg Prod.snd v).trans y.symm)

end Ricci5.Pond
