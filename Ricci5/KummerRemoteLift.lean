import Ricci5.KummerRemotePath
import Ricci5.KummerSchauderCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Descend local constancy at the chosen flat centers to the full
remote lift. A choice of another center may change the sign and add a
period, but the vanishing test is independent of these choices. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open FlatHodge hiding OneForm
open Ricci5.LocalMetric.ShiftedSlice

private theorem remote_regular {x : R} (hx : Remote x) : wrap x ∈ regularPart := by
  rintro ⟨b,hb⟩
  have low := (hx b).1
  rw [radius_mk,hb,dist_self] at low
  norm_num [gateRadius] at low

private theorem cover_odd (u : OneForm) {x : R} (hx : wrap x ∈ regularPart) :
    onCover u (-x) = -onCover u x := by
  rw [onCover,wrap_neg,onTorus_odd _ _ hx]
  rfl

private theorem transfer_period (u : OneForm) {a x : R} (e : wrap a = wrap x)
    (h : ∀ᶠ z in 𝓝 a, onCover u z = onCover u a) :
    ∀ᶠ z in 𝓝 x, onCover u z = onCover u x := by
  have shift : Tendsto (fun z => a + (z - x)) (𝓝 x) (𝓝 a) := by
    simpa using! (continuous_const.add (continuous_id.sub continuous_const) :
      Continuous (fun z : R => a + (z - x))).tendsto x
  filter_upwards [shift.eventually h] with z hz
  simpa only [onCover,wrap_add,wrap_sub,e,add_sub_cancel] using! hz

private theorem transfer_orbit (u : OneForm) {a x : R} (hx : Remote x)
    (q : quotientPoint (wrap a) = quotientPoint (wrap x))
    (h : ∀ᶠ z in 𝓝 a, onCover u z = onCover u a) :
    ∀ᶠ z in 𝓝 x, onCover u z = onCover u x := by
  rcases (Quotient.exact q : signSetoid.r (wrap a) (wrap x)) with e | e
  · exact transfer_period u e h
  · have eq := transfer_period u (e.trans (wrap_neg x).symm) h
    filter_upwards [(continuous_neg.tendsto x).eventually eq,
      Exterior.domain_open.mem_nhds (show x ∈ Exterior.domain from remote_regular hx)] with z hz hr
    change onCover u (-z) = onCover u (-x) at hz
    rwa [cover_odd u (x:=z) hr,cover_odd u (remote_regular hx),neg_inj] at hz

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {δ : ℝ}

private theorem flat_center {x : R} (hx : Remote x)
    (valid : ∀ y, (patch y).valid P y δ) :
    ∃ (y : Resolved) (a : R), patch y = .flat a ∧
      quotientPoint (wrap a) = quotientPoint (wrap x) := by
  have reg := regular_of_not_half (remote_regular hx)
  let y := windowParam (wrap x) (Physical.center (wrap x) reg)
  have eq : blowdown y = quotientPoint (wrap x) := center_eq _ _
  have off (b : Tip) (i : Bool) (p : affineDomain) (e : chartParam b i p = y) : False := by
    have near := (param_mem b i p).1
    rw [e,eq] at near
    exact near.not_ge (hx b).1
  have site := (valid y).1
  cases label : patch y with
  | cap b i z =>
    rw [label] at site
    obtain ⟨p,hp,_⟩ := site
    exact (off b i p hp).elim
  | cone b i r z =>
    rw [label] at site
    obtain ⟨p,hp,_⟩ := site.1.2.2.2
    exact (off b i p hp).elim
  | flat a =>
    rw [label] at site
    exact ⟨y,a,label,site.1.trans eq⟩

theorem remote_cover_zero (u : OneForm) (valid : ∀ y, (patch y).valid P y δ)
    (loc : ∀ (y : Resolved) (x : R), patch y = .flat x →
      ∀ᶠ z in 𝓝 x, onCover u z = onCover u x) : ∃ x, Remote x ∧ onCover u x = 0 := by
  apply remote_zero (onCover u) (fun _ hx => cover_odd u (remote_regular hx))
  intro x hx
  obtain ⟨y,a,ha,q⟩ := flat_center hx valid
  exact transfer_orbit u hx q (loc y a ha)

theorem remote_length_zero (u : OneForm) (valid : ∀ y, (patch y).valid P y δ)
    (loc : ∀ (y : Resolved) (x : R), patch y = .flat x →
      ∀ᶠ z in 𝓝 x, onCover u z = onCover u x) : ∃ y, Physical.length P.energy u y = 0 := by
  obtain ⟨x,hx,h⟩ := remote_cover_zero u valid loc
  have reg := regular_of_not_half (remote_regular hx)
  let q := Physical.center (wrap x) reg
  have outer : windowParam (wrap x) q ∈ exterior P.S := by
    intro b hb
    have near := hb.1
    rw [show blowdown (windowParam (wrap x) q) = quotientPoint (wrap x) from center_eq _ _] at near
    exact (half_lt_self (by norm_num [gateRadius] : 0 < gateRadius)).not_ge
      ((hx b).1.trans near)
  refine ⟨_,(outer_represents P _ _ outer).length_eq (window_surj _ _) (window_eval u _ reg)
    |>.trans ?_⟩
  change Dilation.dualLength 1 (onCover u x) = 0
  simp [h,Dilation.dualLength]

end Ricci5.Kummer.RealGeometry
