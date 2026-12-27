import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. For normalized solutions on the cut metric, retain the original
Hölder exponent in the local interior estimate in every blow-up regime. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder

namespace CutMetric

/-- The solution and the forcing have simultaneous unit bounds. -/
def Normalized (P : BackgroundScale) (ν α : ℝ) (u f : OneForm) : Prop :=
  Problem (geometry P) ν α u f 1 ∧ atWeight (geometry P) ν u 1

variable {P : ℕ → BackgroundScale} {u f : ℕ → OneForm} {ν α : ℝ}

private theorem normalized_inputs (ha : 0<α) (hb : α<1) (lo : 0<ν)
    (shr : Shrinking (geometry ∘ P)) (prob : ∀ n, Normalized (P n) ν α (u n) (f n)) :
    Inputs (geometry ∘ P) ν α u (fun _ => 1) (fun _ => 1) 1 := by
  have L := three_limits P shr
  have eq : ∀ n, Equations ((geometry ∘ P) n) (u n) (f n) := fun n => (prob n).1.equation
  have M := (L.third.hessians hb.le).metrics ha.le hb.le shr (L.models shr) eq
  have S := M.data (u:=u) (f:=f) ha.le lo shr (L.models shr)
    (fun n => (prob n).1) (fun n => (prob n).2)
  exact S.inputs ha shr eq _ _ _

private theorem fixed_exponent {Ω : Set E} {g : ℕ → MetricField} {G : MetricField}
    {v : ℕ → E → E} {p : E}
    (ha : 0<α) (hb : α<1) (h : LocalTests Ω α g G v)
    (hp : p∈Ω) (pos : (G p).PosDef)
    (jets : MetricTwoJetLimit atTop (fun _ : ℕ => p) p g G) :
    InteriorAt p α v := by
  have lim : Tendsto (fun n => g n p) atTop (𝓝 (G p)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => (jets.entries i k).value
  exact Tests.interior ha hb pos lim (h p hp pos)

theorem cap_interior (ha : 0<α) (hb : α<1) (lo : 0<ν)
    (shr : Shrinking (geometry ∘ P)) (prob : ∀ n, Normalized (P n) ν α (u n) (f n)) :
    ∀ b i p, InteriorAt p α (fun n => realCap (P n) (-ν) (u n) b i) := by
  intro b i p
  have L := (three_limits P shr).models shr
  exact fixed_exponent ha hb ((normalized_inputs ha hb lo shr prob).cap b i)
    (mem_univ p) (scaledCap_pos (L.cap_pos b) p)
    ((L.cap b).metric shr.ratio i _ p tendsto_const_nhds)

theorem flat_interior (ha : 0<α) (hb : α<1) (lo : 0<ν)
    (shr : Shrinking (geometry ∘ P)) (prob : ∀ n, Normalized (P n) ν α (u n) (f n)) :
    ∀ p∈Exterior.domain, InteriorAt p α (fun n => onCover (u n)) := by
  intro p hp
  have L := (three_limits P shr).models shr
  exact fixed_exponent ha hb (normalized_inputs ha hb lo shr prob).flat hp
    (FlatCone.flat_pos L.flat_pos p) (L.flat.jets Exterior.domain_open hp tendsto_const_nhds)

theorem cone_interior (ha : 0<α) (hb : α<1) (lo : 0<ν)
    (shr : Shrinking (geometry ∘ P)) (prob : ∀ n, Normalized (P n) ν α (u n) (f n)) :
    ∀ b (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0<r n) →
      Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) →
      ∀ p∈punctured, InteriorAt p α (pull r ν (fun n => lifted (u n) b)) := by
  intro b r hr rp ht p hp
  have L := (three_limits P shr).models shr
  have flat := L.cone b id strictMono_id r hr rp ht
  exact fixed_exponent ha hb
    ((normalized_inputs ha hb lo shr prob).cone b id strictMono_id r hr rp ht) hp
    (FlatCone.flat_pos (L.cone_pos b) p) (flat.jets punctured_open hp tendsto_const_nhds)

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
