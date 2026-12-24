module

public import XXZ.BasisTerms

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real Atom
open scoped Matrix.Norms.L2Operator Classical

namespace Initial

variable {m i k : ℕ} {J Δ lam : ℝ} {u : Atom m}

def edge (k : ℕ) (hk : 0 < k) : Span := ⟨k-1,k,by omega⟩

theorem edge_width (hk : 0 < k) : (edge k hk).width = 1 := by
  simp only [Span.width,edge]
  omega

theorem edge_local (hk : 0 < k) (J Δ : ℝ) :
    Local (↑(edge k hk).points : Set ℕ) (link m J Δ k) :=
  link_local (edge k hk).left_mem (edge k hk).right_mem

def term (m : ℕ) (J Δ : ℝ) (k : ℕ) (x : Tile) : Atom m :=
  ⟨.bond x,fun _ => x.sample (link m J Δ k),coupling J Δ,coupling_nonneg _ _⟩

def layer (m : ℕ) (J Δ : ℝ) (k : ℕ) : List (Atom m) :=
  if hk : 0 < k then (units m (edge k hk)).toList.map (term m J Δ k) else []

def input (m : ℕ) (J Δ : ℝ) := (range m).toList.flatMap (layer m J Δ)

theorem layer_mem (hu : u ∈ layer m J Δ k) :
    ∃ hk : 0 < k, ∃ x ∈ units m (edge k hk), u = term m J Δ k x := by
  rw [layer] at hu
  split at hu
  · rename_i hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact ⟨hk,x,Finset.mem_toList.mp hx,rfl⟩
  cases hu

theorem input_mem (hu : u ∈ input m J Δ) :
    ∃ k < m, ∃ hk : 0 < k, ∃ x ∈ units m (edge k hk), u = term m J Δ k x := by
  obtain ⟨k,hk,hu⟩ := List.mem_flatMap.mp hu
  exact ⟨k,mem_range.mp (Finset.mem_toList.mp hk),layer_mem hu⟩

theorem valid (lam : ℝ) (hu : u ∈ input m J Δ) :
    u.Kept lam 0 ∧ u.rank = 0 ∧ ∀ O, u.Accurate lam O := by
  obtain ⟨k,hkm,hk,x,hx,rfl⟩ := input_mem hu
  obtain ⟨he,hn⟩ := mem_units.mp hx
  have hw : x.seg.width = 1 := he ▸ edge_width hk
  have hf : x.fits m := by rw [Tile.fits,he]; exact hkm
  exact ⟨⟨⟨hf,hn,Sized.const m _ (gain_pos _ _).le
    ((entry_le (link m J Δ k) (x.row m) (x.col m)).trans (norm_link _ _ _ _))⟩,
    le_rfl,Stamp.bond_sane hw⟩,rfl,fun O _ _ => Realized.bond _ hw⟩

theorem layer_value (J Δ : ℝ) (hkm : k < m) (a : Fields m) :
    value (layer m J Δ k) a = link m J Δ k := by
  rw [layer]
  split
  · rename_i hk
    rw [value,collect_map,collect_finite]
    exact units_sum (I := edge k hk) hkm (edge_local hk _ _) (link_mag J Δ k)
  rename_i hk
  rw [show k = 0 by omega,link_zero,value_nil]

theorem input_value (J Δ : ℝ) (a : Fields m) :
    value (input m J Δ) a = ∑ k ∈ range m, link m J Δ k := by
  rw [input,value_flat,collect_finite]
  exact sum_congr rfl fun _ hk => layer_value J Δ (mem_range.mp hk) _

def sitePrice (lam J Δ : ℝ) := exp (lam*60+5) * coupling J Δ

theorem price_nonneg (lam J Δ : ℝ) : 0 ≤ sitePrice lam J Δ :=
  mul_nonneg (exp_pos _).le (coupling_nonneg _ _)

theorem term_weight (lam : ℝ) (hu : u ∈ layer m J Δ k) :
    weigh lam (reserve 0) u = sitePrice lam J Δ := by
  obtain ⟨hk,x,hx,rfl⟩ := layer_mem hu
  have hw : x.seg.width = 1 := (mem_units.mp hx).1 ▸ edge_width hk
  simp only [weigh,term,Stamp.bond,hw,reserve,wave,pow_zero,div_one,
    Nat.cast_one,mul_one,sitePrice]

theorem layer_size (lam J Δ : ℝ) (m k i : ℕ) :
    collect (layer m J Δ k) (point lam (reserve 0) i) ≤
      if k ∈ Icc i (i+1) then 16*sitePrice lam J Δ else 0 := by
  split
  · have hl : (layer m J Δ k).length ≤ 16 := by
      rw [layer]
      split
      · rename_i hk
        rw [List.length_map,Finset.length_toList]
        have he := units_card m (edge k hk)
        rw [edge_width] at he
        exact he
      simp
    exact (collect_uniform (xs := layer m J Δ k) (f := point lam (reserve 0) i) (fun u hu =>
      (point_le u _ _ i).trans_eq (term_weight lam hu))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : ((layer m J Δ k).length:ℝ) ≤ 16) (price_nonneg lam J Δ))
  rename_i hn
  apply le_of_eq
  apply Eq.trans _ (collect_zero (layer m J Δ k))
  apply collect_congr
  intro u hu
  obtain ⟨hk,x,hx,rfl⟩ := layer_mem hu
  apply point_away
  change i ∉ x.seg.points
  rw [(mem_units.mp hx).1,Span.mem_points]
  simp only [edge]
  rw [mem_Icc] at hn
  omega

theorem price_total (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam)) :
    32 * sitePrice lam J Δ ≤ exp (-lam) := by
  have h : 32 ≤ exp 4 := by
    have hh := exp_integer (n := 4)
    norm_num at hh
    exact le_trans (by norm_num) hh
  apply (mul_le_mul h (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
    (price_nonneg lam J Δ) (exp_pos _).le).trans
  rw [← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem small (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam)) (m : ℕ) :
    Small lam (reserve 0) (exp (-lam)) (input m J Δ) := by
  intro i
  rw [input,collect_flat,collect_finite]
  apply (sum_le_sum (fun k _ => layer_size lam J Δ m k i)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hn : #((range m).filter fun k => k ∈ Icc i (i+1)) ≤ 2 := by
    refine (card_le_card (show (range m).filter (fun k => k ∈ Icc i (i+1)) ⊆
      Icc i (i+1) from fun _ h => (mem_filter.mp h).2)).trans ?_
    rw [Nat.card_Icc]
    omega
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn)
    (mul_nonneg (by norm_num) (price_nonneg lam J Δ))).trans ?_
  push_cast
  linarith only [price_total hl hc]

def diagIn (m : ℕ) (J Δ : ℝ) :=
  (input m J Δ).filter fun u => decide u.tile.diagonal
def offIn (m : ℕ) (J Δ : ℝ) :=
  (input m J Δ).filter fun u => decide (¬u.tile.diagonal)

theorem inside (hu : u ∈ diagIn m J Δ ++ offIn m J Δ) : u ∈ input m J Δ :=
  (List.mem_append.mp hu).elim (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)

theorem stock (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam)) (m : ℕ) :
    Stock lam 0 (diagIn m J Δ ++ offIn m J Δ) := by
  refine ⟨fun _ hu => (valid lam (inside hu)).1,fun i => ?_⟩
  rw [collect_append,diagIn,offIn,collect_partition (input m J Δ) (fun u => u.tile.diagonal)]
  exact small hl hc m i

def stage (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam)) : Stage m lam 0 where
  oracle := basicOracle hm
  ds := diagIn m J Δ
  vs := offIn m J Δ
  large := hl
  stock := stock hl hc m
  history := fun _ hu => (valid lam (inside hu)).2.2 _
  diag := fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  off := fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2
  current := fun _ hu => (valid lam (List.mem_filter.mp hu).1).2.1

theorem field_value (a : Fields m) (h : ℕ → ℝ) (ha : ∀ i : Fin m, a i = h i.val) :
    fieldOp a = ∑ i ∈ range m, h i • spin m i := by
  ext s t
  rw [fieldOp,Matrix.sum_apply,Matrix.diagonal_apply,← Fin.sum_univ_eq_sum_range]
  by_cases e : s = t
  · subst t
    simp only [ite_true,fieldEnergy,ha,Matrix.smul_apply,smul_eq_mul,spin,Matrix.diagonal_apply]
  simp [e,spin]

theorem matrix (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam))
    (a : Fields m) (h : ℕ → ℝ) (ha : ∀ i : Fin m, a i = h i.val) :
    (stage hm hl hc).matrix a = H m J Δ h := by
  change fieldOp a + value (diagIn m J Δ) a + value (offIn m J Δ) a = _
  have he : value (diagIn m J Δ) a + value (offIn m J Δ) a = value (input m J Δ) a :=
    collect_partition (input m J Δ) (fun u => u.tile.diagonal) (op a)
  rw [add_assoc,he,input_value,field_value a h ha,H,sum_add_distrib]

end Initial

end XXZ
