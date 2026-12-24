module

public import XXZ.Jacobi
public import XXZ.Activity

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L p q a b i : ℕ} {J Δ r s : ℝ} {h f g : ℕ → ℝ}

def moment (p q : ℕ) (c : ℝ) (f g : ℕ → ℝ) :=
  innerSum p q (fun i => posWeight c i * f i) g

def mix (u v r s : ℝ) := u + v * ((r+s)/2)

theorem moment_shift (ho : innerSum p q f g = 0) (c d : ℝ) :
    moment p q c f g = moment p q d f g := by
  calc
    _ = moment p q d f g + (c-d)*innerSum p q f g := by
      simp only [moment,innerSum,Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold posWeight; ring
    _ = _ := by rw [ho,mul_zero,add_zero]

def hit (J Δ : ℝ) (h f : ℕ → ℝ) (u v c : ℝ) (i : ℕ) :=
  u * (posWeight c i*f i) + v/2*(posWeight c i * hop J Δ h f i +
    hop J Δ h (fun j => posWeight c j*f j) i)

theorem panel_hit (J Δ : ℝ) (h : ℕ → ℝ) (u v c : ℝ)
    (ha : a < p) (hb : q < b) (hi : i ∈ Ico p q) (hl : q < L) (hf : OnStrip p q f) :
    (packet L p q (collar p q) f)ᵀ *
      (liouv (panel L J Δ h u v c a b) (pulse L i) * vac L (collar p q)) =
      hit J Δ h f u v c i • vac L (collar p q) := by
  rw [panel_pulse J Δ h u v c ha hb hi hl]
  simp only [mul_add,mul_smul_comm,pair_atom strip_in hl.le hf]
  unfold hit hop
  module

theorem hit_sum (u v c : ℝ) (hp : 0 < p) (hq : p < q)
    (hf : Wave J Δ h p q r f) (hg : Wave J Δ h p q s g) :
    innerSum p q g (hit J Δ h f u v c) = mix u v r s * moment p q c f g := by
  let z := fun i => posWeight c i * f i
  have hz : OnStrip p q z := fun i hi => by simp [z,hf.zero i hi]
  have hs : innerSum p q g (hop J Δ h z) = s * moment p q c f g := by
    rw [hop_symmetric hp hq hg.zero hz,moment,innerSum,innerSum,Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [hg.eqn i hi]; unfold z; ring
  calc
    _ = (u + v/2*r)*moment p q c f g + v/2*innerSum p q g (hop J Δ h z) := by
          simp only [moment,innerSum,Finset.mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun i hi => by rw [hit,hf.eqn i hi]; unfold z; ring
    _ = _ := by rw [hs,mix]; ring

/-- Polarization of the full spin and bond densities between two
one-spin waves. Contributions from the exterior are exactly zero. -/
theorem packet_panel (u v c : ℝ) (ha : a < p) (hb : q < b) (hq : p < q) (hl : q < L)
    (hf : Wave J Δ h p q r f) (hg : Wave J Δ h p q s g) (hne : r ≠ s) :
    (packet L p q (collar p q) f)ᵀ * panel L J Δ h u v c a b *
      packet L p q (collar p q) g =
      (mix u v r s * moment p q c f g) • vac L (collar p q) := by
  have hp : 0 < p := by omega
  rw [packet_test hl.le hf.zero (Wave.orthogonal hp hq hf hg hne) strip_in
    (panel_preserves _ _ _ _ _ _ _ _ hl),← hit_sum _ _ _ hp hq hf hg,innerSum,Finset.sum_smul,
    convolve,liouv_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [liouv_smul,smul_mul_assoc,mul_smul_comm,panel_hit J Δ h u v c ha hb hi hl hf.zero,smul_smul]

theorem wave_hit (hp : 0 < p) (hq : p < q) (hl : q < L)
    (hf : Wave J Δ h p q r f) :
    liouv (H L J Δ h) (convolve L p q f) * vac L (collar p q) =
      r • packet L p q (collar p q) f +
      (J/2) • (f p • atom L (collar p q) (p-1) + f (q-1) • atom L (collar p q) q) := by
  rw [convolve,liouv_sum,Finset.sum_mul]
  calc
    _ = ∑ i ∈ Ico p q, f i • ((h i - Δ) • atom L (collar p q) i +
        (J/2) • (atom L (collar p q) (i-1) + atom L (collar p q) (i+1))) := by
      exact sum_congr rfl fun i hi => by rw [liouv_smul,smul_mul_assoc,H_pulse J Δ h hp hi hl]
    _ = _ := by
      rw [hop_sum _ hp hq hf.zero,atom_sum,Finset.smul_sum]
      congr 1
      exact sum_congr rfl fun i hi => by rw [hf.eqn i hi,smul_smul]

end Band

end XXZ
