module

public import XXZ.Chance
public import XXZ.Tuned

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {p q i n a m : ℕ} {J Δ W e ε : ℝ} {h f g : ℕ → ℝ}

def gauge (J : ℝ) : ℝ := if J ≤ 0 then 1 else -1

theorem gauge_abs (J : ℝ) : |gauge J| = 1 := by unfold gauge; split <;> norm_num

theorem gauge_sq (J : ℝ) : gauge J ^ 2 = 1 := by rw [← sq_abs,gauge_abs,one_pow]

theorem gauge_hop (J : ℝ) : J * gauge J = -|J| := by
  unfold gauge
  split
  · rename_i hh
    rw [abs_of_nonpos hh,mul_one,neg_neg]
  rename_i hh
  rw [abs_of_pos (not_le.mp hh),mul_neg_one]

theorem gauge_prev (J : ℝ) (hi : 0 < i) :
    gauge J^(i-1) = gauge J * gauge J^i := by
  rw [← pow_succ',show i+1=i-1+2 by omega,pow_add,gauge_sq,mul_one]

/-- Translates a one-spin-wave profile into a slot starting at `a`, applies the
exchange-sign gauge factor, and scales by `1 / 8` to normalize its `ℓ¹` norm. -/
def install (J : ℝ) (a : ℕ) (f : ℕ → ℝ) (i : ℕ) := gauge J^(i-a) * f (i-a) / 8

theorem install_at (J : ℝ) (a : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    install J a f (a+i) = gauge J^i * f i / 8 := by simp [install]

theorem install_abs (J : ℝ) (a : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    |install J a f (a+i)| = |f i|/8 := by
  rw [install_at,abs_div,abs_mul,abs_pow,gauge_abs,one_pow,one_mul,abs_of_pos
    (by norm_num : (0:ℝ)<8)]

theorem install_zero (J : ℝ) (a : ℕ) (hp : 0 < p) (hf : OnStrip p q f) :
    OnStrip (a+p) (a+q) (install J a f) := by
  intro k hk
  rw [mem_Ico] at hk
  rw [install,hf _ (by rw [mem_Ico]; omega),mul_zero,zero_div]

theorem install_sum (J : ℝ) (a : ℕ) (hf : ∑ i ∈ Ico p q, |f i| ≤ 8) :
    ∑ i ∈ Ico (a+p) (a+q), |install J a f i| ≤ 1 := by
  rw [Nat.add_comm a p,Nat.add_comm a q,← sum_Ico_add]
  simp only [install_abs,← Finset.sum_div]
  exact (div_le_one (by norm_num : (0:ℝ)<8)).mpr hf

theorem install_moment (J : ℝ) (a p q : ℕ) (f g : ℕ → ℝ) :
    moment (a+p) (a+q) a (install J a f) (install J a g) = moment p q 0 f g/64 := by
  unfold moment innerSum
  rw [Nat.add_comm a p,Nat.add_comm a q,← sum_Ico_add,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  have he : gauge J^i * gauge J^i = 1 := by rw [← sq,← pow_mul,Nat.mul_comm,pow_mul,gauge_sq,one_pow]
  simp only [install_at,posWeight,Nat.cast_add]
  linear_combination (- (i:ℝ)*f i*g i/64) * he

theorem install_hop (J Δ : ℝ) (hw : 0 < W) (hi : 0 < i) (a : ℕ) (h f : ℕ → ℝ) :
    hop J Δ h (install J a f) (a+i) =
      W*gauge J^i/8 * hop (-2*hopping J W) 0 (fun j => h (a+j)/W-Δ/W) f i := by
  rw [hop,show a+i-1=a+(i-1) by omega,show a+i+1=a+(i+1) by omega,
    install_at,install_at,install_at,gauge_prev J hi,pow_succ' (gauge J) i,hop,hopping]
  field_simp
  linear_combination (gauge J^i * (f (i-1)+f (i+1))) * gauge_hop J

theorem install_wave (J Δ : ℝ) (hw : 0 < W) (h : ℕ → ℝ) (a : ℕ) (hm : F.q ≤ m)
    (hf : ProfileWave F (hopping J W) (Δ/W) (fromWord (divided W (window m a h))) n e f) :
    Wave J Δ h (a+F.p) (a+F.q) (W*e) (install J a f) := by
  refine ⟨install_zero J a F.first hf.zero,?_⟩
  intro k hk
  rw [mem_Ico] at hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ k)
  have hi : i ∈ Ico F.p F.q := mem_Ico.mpr (by omega)
  have he := hf.eqn i hi
  simp only [hop,fromWord,dite_eq_left (show i < m by omega),divided,window] at he
  rw [install_hop J Δ hw (F.first.trans_le (mem_Ico.mp hi).1),hop,he,install_at]
  ring

theorem install_beam (J Δ : ℝ) (hw : 0 < W) (h : ℕ → ℝ) (a : ℕ) (hm : F.q ≤ m)
    (hf : ProfileWave F (hopping J W) (Δ/W) (fromWord (divided W (window m a h))) n e f)
    (hε : hopping J W ^ n ≤ ε) :
    Beam J Δ W h (a+F.p) (a+F.q) ε (W*e) (install J a f) := by
  have hpos := F.first.trans (F.left.trans (F.order.trans F.right))
  have ht : 0 ≤ hopping J W ^ n := by unfold hopping; positivity
  refine ⟨install_wave J Δ hw h a hm hf,?_,install_sum J a hf.small,?_,?_⟩
  · have h₁ : -1 ≤ e := by linarith only [hf.level.1]
    have h₂ : e ≤ 0 := by linarith only [hf.level.2]
    constructor
    · simpa using mul_le_mul_of_nonneg_left h₁ hw.le
    exact mul_nonpos_of_nonneg_of_nonpos hw.le h₂
  · rw [install_abs]
    linarith only [ht,hε,hf.left]
  rw [show a+F.q-1 = a+(F.q-1) by omega,install_abs]
  linarith only [ht,hε,hf.right]

end Band

end XXZ
