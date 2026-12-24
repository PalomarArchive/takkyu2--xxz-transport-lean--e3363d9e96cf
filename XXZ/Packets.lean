module

public import XXZ.Hazards

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

/-- Equal-length prefix subinterval `[idx / count, (idx + 1) / count)` of
`[0, 1)`; multiplication refines an interval by a successive child choice. -/
@[ext] structure Packet where
  count : ℕ
  idx : ℕ
  valid : idx < count

namespace Packet

instance : One Packet := ⟨⟨1,0,by omega⟩⟩

instance : Mul Packet := ⟨fun x y =>
  ⟨x.count*y.count,x.idx*y.count+y.idx,by
    calc
      _ < x.idx*y.count+y.count := Nat.add_lt_add_left y.valid _
      _ = (x.idx+1)*y.count := by rw [Nat.succ_mul]
      _ ≤ _ := Nat.mul_le_mul_right y.count x.valid⟩⟩

@[simp] theorem count_mul (x y : Packet) : (x*y).count = x.count * y.count := rfl
@[simp] theorem idx_mul (x y : Packet) : (x*y).idx = x.idx * y.count + y.idx := rfl
@[simp] theorem count_one : (1 : Packet).count = 1 := rfl
@[simp] theorem idx_one : (1 : Packet).idx = 0 := rfl

instance : Monoid Packet where
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring

theorem positive (x : Packet) : 0 < (x.count:ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_lt_of_lt x.valid)

def price (x : Packet) := log x.count
def part (x : Packet) : Set ℝ := Set.Ico ((x.idx:ℝ)/x.count) (((x.idx:ℝ)+1)/x.count)
def meets (x y : Packet) : Prop := ∃ t, t ∈ x.part ∧ t ∈ y.part

@[simp] theorem price_one : price 1 = 0 := by simp [price]

@[simp] theorem price_mul (x y : Packet) : price (x*y) = price x + price y := by
  rw [price,count_mul,Nat.cast_mul,log_mul x.positive.ne' y.positive.ne',price,price]

theorem part_iff {x : Packet} {t : ℝ} :
    t ∈ x.part ↔ (x.idx:ℝ) ≤ t*x.count ∧ t*x.count < (x.idx:ℝ)+1 := by
  rw [part,Set.mem_Ico,div_le_iff₀ x.positive,lt_div_iff₀ x.positive]

theorem part_unit (x : Packet) : x.part ⊆ Set.Ico (0:ℝ) 1 := by
  apply Set.Ico_subset_Ico (by positivity)
  rw [div_le_iff₀ x.positive,one_mul]
  exact_mod_cast x.valid

theorem part_volume (x : Packet) : volume.real x.part = exp (-x.price) := by
  rw [part,Real.volume_real_Ico,← sub_div,add_sub_cancel_left,price,exp_neg,
    exp_log x.positive,one_div,max_eq_left (by positivity)]

theorem peel {x y : Packet} {t : ℝ} :
    t ∈ (x*y).part ↔ t*x.count-x.idx ∈ y.part := by
  rw [part_iff,part_iff,idx_mul,count_mul]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem first (x y : Packet) : (x*y).part ⊆ x.part := by
  intro t ht
  have he := y.part_unit (peel.mp ht)
  rw [part_iff]
  constructor <;> linarith [he.1, he.2]

variable {x y u v : Packet}

theorem meets.firsts (h : meets (x*u) (y*v)) : meets x y := by
  obtain ⟨t,ht,hv⟩ := h
  exact ⟨t,first _ _ ht,first _ _ hv⟩

theorem meets.rest (h : meets (x*u) (y*v)) (he : x = y) : meets u v := by
  subst y
  obtain ⟨t,ht,hv⟩ := h
  exact ⟨_,peel.mp ht,peel.mp hv⟩

theorem meets.equal (h : meets x y) (he : x.count = y.count) : x = y := by
  obtain ⟨t,h₁,h₂⟩ := h
  rw [part_iff,he] at h₁
  rw [part_iff] at h₂
  have ha : (x.idx:ℝ) < (y.idx:ℝ)+1 := h₁.1.trans_lt h₂.2
  have hb : (y.idx:ℝ) < (x.idx:ℝ)+1 := h₂.1.trans_lt h₁.2
  have hc : x.idx < y.idx+1 := by exact_mod_cast ha
  have hd : y.idx < x.idx+1 := by exact_mod_cast hb
  exact Packet.ext he (by omega)

theorem meets.refl (x : Packet) : meets x x := by
  have h : (x.idx:ℝ)/x.count ∈ x.part :=
    ⟨le_rfl, (div_lt_div_iff_of_pos_right x.positive).mpr (by linarith)⟩
  exact ⟨_,h,h⟩

theorem meets.symm (h : meets x y) : meets y x := by
  obtain ⟨t,ht,hv⟩ := h
  exact ⟨_,hv,ht⟩

def digit (n i : ℕ) (h : i < n) : Packet := ⟨n,i,h⟩
def unary (n : ℕ) : Packet := ⟨2^(n+1),1,one_lt_pow₀ (by norm_num) (by omega)⟩

theorem unary_price (n : ℕ) : (unary n).price = (n+1:ℝ)*log 2 := by
  simp [price,unary,Real.log_pow]

theorem unary_le {n m : ℕ} (h : meets (unary n) (unary m)) : n ≤ m := by
  obtain ⟨t,ht,hv⟩ := h
  rw [part_iff] at ht hv
  have hp := (unary n).part_unit (part_iff.mpr ht)
  simp only [unary,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at ht hv
  by_contra hn
  have he : (2:ℝ)^(m+1)*2 ≤ 2^(n+1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [mul_le_mul_of_nonneg_left he hp.1,ht.2,hv.1]

theorem unary_read {n m : ℕ} (h : meets (unary n) (unary m)) : n = m :=
  Nat.le_antisymm (unary_le h) (unary_le h.symm)

def pick {α : Type} (s : Finset α) (x : α) (h : x ∈ s) :=
  digit #s (s.equivFin ⟨x,h⟩).val (s.equivFin ⟨x,h⟩).isLt

theorem pick_read {α : Type} {s t : Finset α} {a b : α} {ha : a ∈ s} {hb : b ∈ t}
    (h : meets (pick s a ha) (pick t b hb)) (he : s = t) : a = b := by
  subst t
  have hf : s.equivFin ⟨a,ha⟩ = s.equivFin ⟨b,hb⟩ := Fin.ext (congrArg idx (h.equal rfl))
  exact congrArg Subtype.val (s.equivFin.injective hf)

theorem kraft {α : Type} (f : α → Packet) (hf : ∀ i j, meets (f i) (f j) → i = j)
    (s : Finset α) : ∑ i ∈ s, exp (-(f i).price) ≤ 1 := by
  have hd : (s:Set α).PairwiseDisjoint (fun i => (f i).part) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun t ht hu => hij (hf i j ⟨t,ht,hu⟩)
  have hb : (⋃ i ∈ s, (f i).part) ⊆ Set.Ico (0:ℝ) 1 :=
    Set.iUnion₂_subset fun i _ => (f i).part_unit
  have he := measureReal_mono (μ := volume) hb (by rw [Real.volume_Ico]; finiteness)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico)
    (fun i _ => by unfold part; rw [Real.volume_Ico]; finiteness)] at he
  simpa only [part_volume,Real.volume_real_Ico,sub_zero,max_eq_left zero_le_one] using he

end Packet

end XXZ
