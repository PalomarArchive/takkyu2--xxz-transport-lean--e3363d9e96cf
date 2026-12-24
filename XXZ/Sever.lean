module

public import XXZ.Thermal

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- Half-Gibbs matrix on an interval with the single bond across cut `k` removed. -/
def sever (S : ℕ → ℕ → Op L) (k a b : ℕ) :=
  if a < k ∧ k < b then S a k * S k b else S a b

def InvertibleChain (S : ℕ → ℕ → Op L) :=
  ∀ a b, a < b → b ≤ L → ∃ X : Op L, Local (Set.Ico a b) X ∧ X * S a b = 1

variable {M : ℝ} {S : ℕ → ℕ → Op L} {a b k : ℕ}

theorem half_invertible (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) :
    InvertibleChain (halfGibbs L J Δ h β) := by
  intro a b ha _
  exact ⟨_, ((segH_local J Δ h ha).smul (β/2)).exponential, heat_inverse _ _⟩

theorem InvertibleChain.edge_local (hi : InvertibleChain S) (ha : a < k) (hb : k < b)
    (hl : b ≤ L) (hs : Local (Set.Ico a b) (S a b)) {A : Op L}
    (he : S a b = S a k * S k b * A) : Local (Set.Ico a b) A := by
  obtain ⟨P,hp,eP⟩ := hi a k ha (hb.le.trans hl)
  obtain ⟨Q,hq,eQ⟩ := hi k b hb hl
  have e : Q*(P*S a b) = A := by
    rw [he, ← mul_assoc P, ← mul_assoc P, eP, one_mul, ← mul_assoc, eQ, one_mul]
  rw [← e]
  exact (hq.mono (by intro i; simp [Set.mem_Ico]; omega)).mul
    ((hp.mono (by intro i; simp [Set.mem_Ico]; omega)).mul hs)

theorem Chain.severed (hs : Chain S M) (hi : InvertibleChain S) (k : ℕ) :
    Chain (sever S k) M := by
  refine ⟨hs.large,?_,?_,?_,?_⟩
  · intro a b ha hl
    unfold sever
    split
    next h =>
      exact ((hs.support _ _ h.1 (h.2.le.trans hl)).mono
        (by intro i; simp [Set.mem_Ico]; omega)).mul
        ((hs.support _ _ h.2 hl).mono (by intro i; simp [Set.mem_Ico]; omega))
    · exact hs.support _ _ ha hl
  · intro a b ha hl
    unfold sever
    split
    next h =>
      rw [transpose_mul, hs.symm _ _ h.1 (h.2.le.trans hl), hs.symm _ _ h.2 hl]
      exact ((hs.support _ _ h.2 hl).commute (hs.support _ _ h.1 (h.2.le.trans hl))
        (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)).eq
    · exact hs.symm _ _ ha hl
  · intro a b ha hl
    unfold sever
    split
    next h =>
      obtain ⟨P,_,he⟩ := hi a k h.1 (h.2.le.trans hl)
      intro e
      have h' := congrArg (P * ·) e
      rw [← mul_assoc,he,one_mul,mul_zero] at h'
      exact hs.ne _ _ h.2 hl h'
    · exact hs.ne _ _ ha hl
  · intro a j b ha hb hl n
    by_cases he : a < k ∧ k < b
    · rcases lt_trichotomy j k with hj|hj|hj
      · obtain ⟨A,V,hA,h₁,h₂,h₃,h₄⟩ := hs.edge a j k ha hj (he.2.le.trans hl) n
        have hloc := hi.edge_local ha hj (he.2.le.trans hl)
          (hs.support _ _ he.1 (he.2.le.trans hl)) hA
        have hc := hloc.commute (hs.support k b he.2 hl)
          (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)
        refine ⟨A,V,?_,h₁,h₂,h₃,h₄⟩
        rw [sever, ite_eq_left he, sever, ite_eq_right (by omega), sever,
          ite_eq_left ⟨hj,he.2⟩,hA, mul_assoc _ A, hc.eq, mul_assoc, mul_assoc, mul_assoc]
      · subst j
        have hM := hs.large
        have hst : Stable M (1 : Op L) :=
          ⟨by rw [norm_one]; exact hM, 1, one_mul _, by rw [norm_one]; exact hM⟩
        refine ⟨1,1,?_,hst,hst,local_one,?_⟩
        · simp [sever,he]
        · rw [sub_self,norm_zero]
          positivity
      · obtain ⟨A,V,hA,h₁,h₂,h₃,h₄⟩ := hs.edge k j b hj hb hl n
        refine ⟨A,V,?_,h₁,h₂,h₃,h₄⟩
        rw [sever,ite_eq_left he,sever,ite_eq_left ⟨he.1,hj⟩,sever,
          ite_eq_right (by omega),hA]
        simp only [mul_assoc]
    · have h₁ : ¬(a < k ∧ k < j) := by omega
      have h₂ : ¬(j < k ∧ k < b) := by omega
      simpa only [sever,ite_eq_right he,ite_eq_right h₁,ite_eq_right h₂] using
        hs.edge a j b ha hb hl n

theorem gram_pair {P Q : Op L} {s t : Set ℕ}
    (hp : Local s P) (hq : Local t Q) (hd : Disjoint s t) :
    gram (P*Q) = gram P * gram Q := by
  unfold gram
  rw [transpose_mul,mul_assoc, ← mul_assoc Q,
    ((hq.mul hq.transpose).commute hp.transpose hd.symm).eq,← mul_assoc]

theorem product_expected {P Q Y : Op L} {s t : Set ℕ}
    (hp : Local s P) (hq : Local t Q) (hy : Local s Y) (hd : Disjoint s t)
    (hn : P ≠ 0) (hn' : P*Q ≠ 0) : expected (P*Q) Y = expected P Y := by
  have hgp : Local s (gram P) := hp.mul hp.transpose
  have hgq : Local t (gram Q) := hq.mul hq.transpose
  have e := (hy.mul hgp).trace_mul hgq hd
  have e' := hgp.trace_mul hgq hd
  have hc : 0 < (Fintype.card (Config L):ℝ) := by positivity
  unfold expected
  rw [div_eq_div_iff (gram_trace_pos hn').ne' (gram_trace_pos hn).ne', gram_pair hp hq hd,
    ← mul_assoc]
  apply mul_left_cancel₀ hc.ne'
  rw [← mul_assoc,e,mul_left_comm _ (trace (Y*gram P)),e']
  ring

theorem Chain.left_expected {Y : Op L} (hs : Chain S M) (hi : InvertibleChain S)
    (ha : a < k) (hb : k < b) (hl : b ≤ L) (hy : Local (Set.Iio k) Y) :
    expected (sever S k a b) Y = expected (S a k) Y := by
  have hp := (hs.support a k ha (hb.le.trans hl)).mono Set.Ico_subset_Iio_self
  have hq := (hs.support k b hb hl).mono Set.Ico_subset_Ici_self
  have hn := (hs.severed hi k).ne a b (ha.trans hb) hl
  rw [sever, ite_eq_left ⟨ha,hb⟩] at hn ⊢
  exact product_expected hp hq hy (by apply Set.disjoint_left.mpr; simp)
    (hs.ne _ _ ha (hb.le.trans hl)) hn

theorem Chain.right_expected {Y : Op L} (hs : Chain S M) (hi : InvertibleChain S)
    (ha : a < k) (hb : k < b) (hl : b ≤ L) (hy : Local (Set.Ici k) Y) :
    expected (sever S k a b) Y = expected (S k b) Y := by
  have hp := (hs.support a k ha (hb.le.trans hl)).mono Set.Ico_subset_Iio_self
  have hq := (hs.support k b hb hl).mono Set.Ico_subset_Ici_self
  have hn := (hs.severed hi k).ne a b (ha.trans hb) hl
  have d : Disjoint (Set.Iio k) (Set.Ici k) := by apply Set.disjoint_left.mpr; simp
  rw [sever, ite_eq_left ⟨ha,hb⟩,(hp.commute hq d).eq] at hn ⊢
  exact product_expected hq hp hy d.symm (hs.ne _ _ hb hl) hn

end XXZ
