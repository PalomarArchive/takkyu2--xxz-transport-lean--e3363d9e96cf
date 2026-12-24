module

public import XXZ.Packet

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {p q : ℕ} {f g h : ℕ → ℝ} {J Δ r s : ℝ}

def hop (J Δ : ℝ) (h f : ℕ → ℝ) (i : ℕ) :=
  (h i - Δ) * f i + J/2 * (f (i-1) + f (i+1))

structure Wave (J Δ : ℝ) (h : ℕ → ℝ) (p q : ℕ) (r : ℝ) (f : ℕ → ℝ) : Prop where
  zero : OnStrip p q f
  eqn : ∀ i ∈ Ico p q, hop J Δ h f i = r * f i

section
variable {G : Type} [AddCommGroup G] [Module ℝ G] (A : ℕ → G)

theorem shift_pair (hp : 0 < p) (hq : p < q) (hf : OnStrip p q f) :
    (∑ i ∈ Ico p q, f i • (A (i-1) + A (i+1))) =
      (∑ i ∈ Ico p q, (f (i-1)+f (i+1)) • A i) +
        (f p • A (p-1) + f (q-1) • A q) := by
  have he : ∀ F : ℕ → G, (∑ i ∈ Ico (p+1) q, F i) =
      ∑ i ∈ Ico p (q-1), F (i+1) := by
    intro F
    have e := sum_Ico_add F p (q-1) 1
    rw [show q - 1 + 1 = q by omega] at e
    simpa only [Nat.add_comm 1] using e.symm
  have ht : ∀ F : ℕ → G, (∑ i ∈ Ico p q, F i) =
      (∑ i ∈ Ico p (q-1), F i) + F (q-1) := by
    intro F
    simpa only [show q-1+1 = q by omega] using
      sum_Ico_succ_top (show p ≤ q-1 by omega) F
  simp only [smul_add,add_smul,sum_add_distrib]
  rw [sum_eq_sum_Ico_succ_bot hq (fun i => f i • A (i-1)),he,
    ht (fun i => f i • A (i+1)),sum_eq_sum_Ico_succ_bot hq (fun i => f (i-1) • A i),
    he (fun i => f (i-1) • A i),ht (fun i => f (i+1) • A i)]
  simp only [Nat.add_sub_cancel,show q-1+1=q by omega,
    hf (p-1) (by simp; omega),hf q (by simp),zero_smul]
  abel

theorem hop_sum (hp : 0 < p) (hq : p < q) (hf : OnStrip p q f) (J Δ : ℝ) (h : ℕ → ℝ) :
    (∑ i ∈ Ico p q, f i • ((h i - Δ) • A i + (J/2) • (A (i-1) + A (i+1)))) =
      (∑ i ∈ Ico p q, hop J Δ h f i • A i) +
        (J/2) • (f p • A (p-1) + f (q-1) • A q) := by
  calc
    _ = (∑ i ∈ Ico p q, ((h i - Δ)*f i) • A i) +
        (J/2) • (∑ i ∈ Ico p q, f i • (A (i-1)+A (i+1))) := by
          rw [Finset.smul_sum,← sum_add_distrib]
          exact sum_congr rfl fun i _ => by module
    _ = _ := by
      rw [shift_pair A hp hq hf,smul_add,← add_assoc,Finset.smul_sum,← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by unfold hop; module

end

theorem hop_symmetric (hp : 0 < p) (hq : p < q) (hf : OnStrip p q f)
    (hg : OnStrip p q g) (J Δ : ℝ) (h : ℕ → ℝ) :
    innerSum p q f (hop J Δ h g) = innerSum p q (hop J Δ h f) g := by
  simpa only [innerSum,hop,smul_eq_mul,hg (p-1) (by simp; omega),hg q (by simp),
    mul_zero,add_zero] using hop_sum g hp hq hf J Δ h

theorem Wave.orthogonal (hp : 0 < p) (hq : p < q)
    (hf : Wave J Δ h p q r f) (hg : Wave J Δ h p q s g) (hrs : r ≠ s) :
    innerSum p q f g = 0 := by
  have he : s * innerSum p q f g = r * innerSum p q f g := by
    calc
      _ = innerSum p q f (hop J Δ h g) := by
            rw [innerSum,innerSum,Finset.mul_sum]
            exact sum_congr rfl fun i hi => by rw [hg.eqn i hi]; ring
      _ = _ := (hop_symmetric hp hq hf.zero hg.zero J Δ h).trans (by
            rw [innerSum,innerSum,Finset.mul_sum]
            exact sum_congr rfl fun i hi => by rw [hf.eqn i hi]; ring)
  exact (mul_eq_zero.mp (show (r-s)*innerSum p q f g = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hrs)

end Band

end XXZ
