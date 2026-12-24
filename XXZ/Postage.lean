module

public import XXZ.Drawing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

/-- Cumulative weight surcharge over all stages strictly below `k`. -/
def past (k : ℕ) := ∑ i ∈ range k, tax i
def room (P T : ℝ) := P + T/14
def budgetCode (k : ℕ) (P T Y : ℝ) :=
  (16*P + (3/7)*T + (164/25)*Y)*log 2 +
    (61/25)*(2*P+Y) + (3/35)*T + past k * room P T
def chargeCode (q s u : ℝ) :=
  (7*q+3*s+6*u)*log 2 + (122/25)*q

theorem past_zero (k : ℕ) : 0 ≤ past k := sum_nonneg fun _ _ => (tax_pos _).le

theorem past_succ (k : ℕ) : past (k+1) = past k + tax k := sum_range_succ _ _

theorem past_mono : Monotone past :=
  monotone_nat_of_le_succ fun k => by rw [past_succ]; exact le_add_of_nonneg_right (tax_pos _).le

theorem budget_mono {k l : ℕ} {P T Y : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) (hkl : k ≤ l) :
    budgetCode k P T Y ≤ budgetCode l P T Y := by
  unfold budgetCode
  exact add_le_add_right (mul_le_mul_of_nonneg_right (past_mono hkl)
    (by unfold room; positivity)) _

theorem budget_add (k : ℕ) (P T Y P' T' Y' : ℝ) :
    budgetCode k (P+P') (T+T') (Y+Y') = budgetCode k P T Y + budgetCode k P' T' Y' := by
  unfold budgetCode room
  ring

theorem budget_final (k : ℕ) {P T Y : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (l : ℕ) (hl : 1 ≤ l) :
    budgetCode k P T Y - 3*((l:ℝ)-1)*log 2 ≤ recordCost P T Y l := by
  have he := mul_le_mul_of_nonneg_right (show past k ≤ 4/3 from tax_total _)
    (show 0 ≤ room P T by unfold room; positivity)
  have h₁ := mul_le_mul_of_nonneg_left (show log 2 ≤ 694/1000 by linarith [log_two_lt_d9])
    (show 0 ≤ 16*P+(3/7)*T+(164/25)*Y by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 2/3 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ 3*((l:ℝ)-1) by
      have : (1:ℝ) ≤ l := by exact_mod_cast hl
      linarith)
  unfold budgetCode recordCost
  unfold room at he ⊢
  linarith

namespace Drawing

variable {x : Tile} {cs : List Drawing} {tag : Option ℕ}

theorem leaf_price (x : Tile) :
    (leaf x).packet.price = (3*x.seg.width+3:ℝ)*log 2 := by
  simp only [leaf,Packet.price_mul,Packet.unary_price,Packet.spin_price,
    Nat.cast_sub x.seg.width_pos,Nat.cast_succ,Nat.cast_zero]
  ring

theorem leaf_budget (x : Tile) (k : ℕ) :
    (leaf x).packet.price + chargeCode 1 x.seg.width 0 ≤ budgetCode k x.seg.width 0 0 := by
  rw [leaf_price]
  have hw : (1:ℝ) ≤ x.seg.width := by exact_mod_cast x.seg.width_pos
  have hp := mul_nonneg (past_zero k) (Nat.cast_nonneg (α := ℝ) x.seg.width)
  have hlog := mul_nonneg (sub_nonneg.mpr hw) (log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold budgetCode room chargeCode
  linarith

theorem join_price (k : ℕ)
    (hs : SortedIn x.seg (roots cs)) (hn : roots cs ≠ []) :
    let q := (roots cs).length
    let h := #(gaps x.seg (roots cs))
    let d := excessWidth x.seg (roots cs)
    (join x cs tag hs hn).packet.price ≤ (bundle cs).price +
      (3*q + 1 + 3*h + 3*d:ℝ)*log 2 + (Packet.stageCode q tag).price +
      q*toll k + x.seg.width*tax k := by
  have hq : 0 < (roots cs).length := List.length_pos_iff.mpr hn
  have hp : 1 ≤ #(gaps x.seg (roots cs)) + excessWidth x.seg (roots cs) +
      (roots cs).length := by omega
  have he := offset_price k _ (Nat.zero_le _) _ hs.encode
  rw [Nat.sub_zero] at he
  simp only [join,Packet.price_mul,Packet.unary_price,Packet.spin_price,
    padBytes,Nat.cast_sub hp,Nat.cast_one,Nat.cast_add]
  linarith

end Drawing

def added : Option ℕ → ℝ
  | none => 0
  | some k => wave k

theorem added_nonneg (tag : Option ℕ) : 0 ≤ added tag := by
  cases tag with
  | none => exact le_rfl
  | some k => exact le_trans zero_le_one (wave_one k)

theorem tag_budget {q : ℕ} {tag : Option ℕ} (hq : 0 < q) (he : q = 1 → tag ≠ none) :
    (8-4*q:ℝ)*log 2 + (61/25)*(2-q:ℝ) + (Packet.stageCode q tag).price ≤
      (164/25*added tag)*log 2 + (61/25)*added tag := by
  have hlog : 0 ≤ log 2 := (log_pos (by norm_num : (1:ℝ) < 2)).le
  by_cases h : q = 1
  · subst q
    cases tag with
    | none => exact (he rfl rfl).elim
    | some k =>
      simp only [Packet.stageCode,ite_true,Option.elim_some,Packet.unary_price,added,Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right (unary_bits k) hlog,
        mul_le_mul_of_nonneg_right (wave_one k) hlog,wave_one k]
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  simp only [Packet.stageCode,h,ite_false,Packet.price_one]
  have := added_nonneg tag
  apply le_trans _ (by positivity : 0 ≤ (164/25*added tag)*log 2 + (61/25)*added tag)
  linarith [mul_le_mul_of_nonneg_right hq' hlog]

theorem tag_budget_last {q : ℕ} {tag : Option ℕ} (hq : 0 < q) :
    (8-4*q:ℝ)*log 2 + (61/25)*(2-q:ℝ) + (Packet.stageCode q tag).price ≤
      (164/25*added tag)*log 2 + (61/25)*added tag + chargeCode 1 0 0 := by
  by_cases he : q = 1 → tag ≠ none
  · apply (tag_budget hq he).trans
    have := (log_pos (by norm_num : (1:ℝ)<2)).le
    apply le_add_of_nonneg_right
    unfold chargeCode
    positivity
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  simp only [Packet.stageCode,ite_true,Option.elim_none,Packet.unary_price,added,Nat.cast_zero,
    Nat.cast_one,chargeCode]
  linarith [log_two_gt_d9]

/-- Amortization across one node. u records sites that a previous unary
contraction left out of the encoded child spans. -/
theorem node_budget {k q : ℕ} {tag : Option ℕ}
    {P T N Y u h d s l b b' r : ℝ}
    (hn : 0 ≤ N) (hw : q * wave k ≤ 3*N)
    (he : s+h=l+d) (hg : h ≤ u + N/14) (hl : l ≤ room P (T+N))
    (hc : b + chargeCode q s u ≤ budgetCode k P T Y)
    (hb : b' ≤ b + (3*q + 1 + 3*h + 3*d:ℝ)*log 2 + (Packet.stageCode q tag).price +
      q*toll k + l*tax k)
    (ha : (8-4*q:ℝ)*log 2 + (61/25)*(2-q:ℝ) + (Packet.stageCode q tag).price ≤
      (164/25*added tag)*log 2 + (61/25)*added tag + r) :
    b' + chargeCode 1 l 0 ≤ budgetCode (k+1) P (T+N) (Y+added tag) + r := by
  have hp := (log_pos (by norm_num : (1:ℝ) < 2)).le
  have h₁ := mul_le_mul_of_nonneg_left hl (tax_pos k).le
  have h₂ := mul_nonneg (past_zero k) hn
  have h₃ := mul_le_mul_of_nonneg_right hg hp
  have h₄ := congrArg (· * log 2) he
  unfold budgetCode chargeCode at hc ⊢
  rw [past_succ]
  unfold toll at hb
  unfold room at h₁ hc ⊢
  linarith only [hb,hc,ha,hw,h₁,h₂,h₃,h₄]

theorem skip_budget {k : ℕ} {P T Y N u g s b : ℝ}
    (hn : 0 ≤ N) (hg : g ≤ u + N/14) (hr : 0 ≤ room P (T+N))
    (hc : b + chargeCode 1 s u ≤ budgetCode k P T Y) :
    b + chargeCode 1 s g ≤ budgetCode (k+1) P (T+N) Y := by
  have hp := (log_pos (by norm_num : (1:ℝ) < 2)).le
  have h₁ := mul_nonneg (tax_pos k).le hr
  have h₂ := mul_nonneg (past_zero k) hn
  have h₃ := mul_le_mul_of_nonneg_right hg hp
  unfold budgetCode chargeCode at hc ⊢
  rw [past_succ]
  unfold room at h₁ hc ⊢
  linarith only [hc,hn,h₁,h₂,h₃]

theorem Drawing.join_budget {x : Tile} {cs : List Drawing} {tag : Option ℕ} {k : ℕ}
    {P T Y N u r : ℝ}
    (hs : SortedIn x.seg (roots cs)) (hne : roots cs ≠ [])
    (hn : 0 ≤ N) (hw : (roots cs).length * wave k ≤ 3*N)
    (hg : (#(gaps x.seg (roots cs)):ℝ) ≤ u + N/14) (hl : (x.seg.width:ℝ) ≤ room P (T+N))
    (hc : (bundle cs).price + chargeCode (roots cs).length (widthSum (roots cs)) u ≤
      budgetCode k P T Y)
    (ha : (8-4*(roots cs).length:ℝ)*log 2 + (61/25)*(2-(roots cs).length:ℝ) +
       (Packet.stageCode (roots cs).length tag).price ≤
       (164/25*added tag)*log 2 + (61/25)*added tag + r) :
    (join x cs tag hs hne).packet.price + chargeCode 1 x.seg.width 0 ≤
      budgetCode (k+1) P (T+N) (Y+added tag) + r := by
  apply node_budget hn hw _ hg hl hc (join_price k hs hne) ha
  exact_mod_cast (Nat.add_sub_of_le hs.1.covered).symm

end XXZ
