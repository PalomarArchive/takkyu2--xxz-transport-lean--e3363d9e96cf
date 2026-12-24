module

public import XXZ.Dipole

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L p q a b k : ℕ} {J Δ ε r : ℝ} {h f : ℕ → ℝ} {P : Op L}

def moat (p q : ℕ) := Set.Ico (p-2) (q+2)

theorem collar_in : collar p q ⊆ moat p q :=
  Set.Ico_subset_Ico (by omega) (by omega)

theorem boundary (J Δ : ℝ) (hk : 0 < k) (hl : k < L)
    (ha : p-2 ≤ k-1) (hb : k < q+2)
    (he : ‖vac L (moat p q)*P - P‖ ≤ 2*ε) :
    ‖liouv (link L J Δ k) (vac L (collar p q)) * P‖ ≤ 4*coupling J Δ*ε := by
  let V := vac L (collar p q)
  let B := vac L (moat p q)
  let A := link L J Δ k
  have hb' : A*B = (Δ/4) • B := link_vac _ _ hk hl ha hb
  have hv : V*B = B := vac_mul collar_in
  have hz : liouv A V * B = 0 := by
    rw [liouv,sub_mul,mul_assoc,mul_assoc,hv,hb',mul_smul_comm,hv,sub_self]
  have ht := (norm_mul_le (liouv A V) (P-B*P)).trans (mul_le_mul
    (norm_comm (norm_link J Δ L k) vac_norm)
    ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) (by have := coupling_nonneg J Δ; positivity))
  rw [mul_sub,← mul_assoc,hz,zero_mul,sub_zero] at ht
  exact ht.trans_eq (by ring)

theorem collar_cost (J Δ : ℝ) (h : ℕ → ℝ) (hp : 2 ≤ p) (hq : p < q) (hl : q+2 ≤ L)
    (he : ‖vac L (moat p q)*P - P‖ ≤ 2*ε) :
    ‖liouv (H L J Δ h) (vac L (collar p q)) * P‖ ≤ 8*coupling J Δ*ε := by
  have ha : p-1 < q+1 := by omega
  have hb : q+1 ≤ L := by omega
  have hv := vac_plate J Δ h ha hb
  have hz : liouv (segH L J Δ h (p-1) (q+1)) (vac L (collar p q)) = 0 :=
    sub_eq_zero.mpr hv.steady.eq
  unfold collar at hz ⊢
  rw [outer_split J Δ h ha hb,add_liouv,outer_disjoint J Δ h hb hv.loc,add_zero,
    add_liouv,hz,zero_add,add_liouv,add_mul]
  exact (sum_le_pair (boundary (k := p-1) J Δ (by omega) (by omega) (by omega) (by omega) he)
    (boundary (k := q+1) J Δ (by omega) (by omega) (by omega) (by omega) he)).trans_eq (by ring)

def create (p q : ℕ) (f : ℕ → ℝ) (P : Op L) := packet L p q (collar p q) f * P

theorem convolve_norm (L : ℕ) (hn : ∑ i ∈ Ico p q, |f i| ≤ 1) :
    ‖convolve L p q f‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) hn)
  intro i _
  rw [norm_smul,pulse_norm,mul_one,Real.norm_eq_abs]

theorem hit_cost (hp : 0 < p) (hq : p < q) (hl : q < L)
    (hf : Wave J Δ h p q r f) (h₁ : |f p| ≤ ε) (h₂ : |f (q-1)| ≤ ε) :
    ‖liouv (H L J Δ h) (convolve L p q f) * vac L (collar p q) -
      r • packet L p q (collar p q) f‖ ≤ 2*coupling J Δ*ε := by
  rw [wave_hit hp hq hl hf,add_sub_cancel_left]
  have hj : |J/2| ≤ coupling J Δ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),coupling]
    exact le_add_of_nonneg_right (by positivity)
  exact (smul_le hj (sum_le_pair (smul_le h₁ (atom_norm _ _ _))
    (smul_le h₂ (atom_norm _ _ _)))).trans_eq (by ring)

theorem prod_rule (X Y Z : Op L) : liouv X (Y*Z) = liouv X Y * Z + Y * liouv X Z := by
  simp only [liouv,mul_sub,sub_mul,mul_assoc]
  abel

theorem create_cost (hp : 2 ≤ p) (hq : p < q) (hl : q+2 ≤ L)
    (hx : Prepared J Δ h a b (p-2) (q+2) ε P)
    (hf : Wave J Δ h p q r f) (hn : ∑ i ∈ Ico p q, |f i| ≤ 1)
    (h₁ : |f p| ≤ ε) (h₂ : |f (q-1)| ≤ ε) :
    ‖defect (H L J Δ h) r (create p q f P)‖ ≤ 28*coupling J Δ*ε := by
  let C := convolve L p q f
  let V := vac L (collar p q)
  let A := H L J Δ h
  have eq : defect A r (create p q f P) =
      (liouv A C * V - r • (C*V)) * P + C * (liouv A V * P) + (C*V)*liouv A P := by
    change liouv A (C*V*P) - r • (C*V*P) = _
    rw [prod_rule,prod_rule,add_mul,sub_mul,smul_mul_assoc,mul_assoc C (liouv A V)]
    abel
  rw [eq]
  exact (sum_le_pair (sum_le_pair
    (trim_right (hit_cost (by omega) hq (by omega : q < L) hf h₁ h₂) hx.small)
    (trim_left (collar_cost J Δ h hp hq hl hx.near) (convolve_norm L hn)))
    (trim_left hx.steady (one_prod (convolve_norm L hn) vac_norm))).trans_eq (by ring)

end Band

end XXZ
