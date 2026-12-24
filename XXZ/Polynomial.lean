module

public import XXZ.Products

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical
open Atom

variable {m k : ℕ} {lam : ℝ}

/-- Homogeneous degree-`(n + 1)` commutator term containing `n` occurrences of
the stage generator `A`. -/
def commTerm (A V F : Op m) (n : ℕ) :=
  (n.factorial:ℝ)⁻¹ • commPower A n (V + (-(n+1:ℝ)⁻¹) • F)

namespace Atom

variable {O : Oracle m} {u : Atom m} {us : List (Atom m)}

theorem Kept.source (hu : u.Kept lam k) (hr : u.rank = k)
    (ha : u.Accurate lam O) (hl : 0 ≤ lam) : u.Source lam k O 1 1 := by
  have hs : 28*u.tile.seg.width+12*wave u.rank ≤ u.fund := hu.sane
  rw [hr] at hs
  refine ⟨hu.fits,hu.neutral,hu.size_at hl,?_,?_⟩
  · rw [Nat.cast_one]
    linarith [wave_one k]
  · intro a he
    exact ⟨_,Parents.start (ha a he) hr (.refl u.tile)
      (by linarith [wave_one k]),le_rfl⟩

theorem done_value (k t : ℕ) (c : ℝ) (us : List (Atom m)) (a : Fields m) :
    value (us.map fun u => (u.scaleBy c).done k t) a = c • value us a := by
  rw [← value_scaleBy,value,value,collect_map,collect_map]
  rfl

theorem Candidate.no_loss (hu : u.Candidate lam k O) (a : Fields m)
    (h : Realized (O.fired lam a) u.toStamp → u.toStamp.Sane) :
    (if u.toStamp.Sane then op a u else 0) = op a u := by
  split
  · rfl
  rename_i hn
  have he : u.coeff a = 0 := by
    by_contra he
    exact hn (h (hu.exactAt a he))
  rw [op,he,zero_smul]

def keep (us : List (Atom m)) := us.filter fun u => decide u.toStamp.Sane

theorem mem_keep : u ∈ keep us ↔ u ∈ us ∧ u.toStamp.Sane := by simp [keep]

end Atom

namespace Stage

variable (S : Stage m lam k)

def inner (n : ℕ) := S.vs ++ S.fast.map (scaleBy (-(n+1:ℝ)⁻¹))

def homogeneous (n : ℕ) :=
  (iterated S.generator n (S.inner n)).map fun v =>
    (v.scaleBy (n.factorial:ℝ)⁻¹).done k (n+1)

def proposals (N : ℕ) := S.slow ++ (List.range N).flatMap fun n => S.homogeneous (n+1)

def retained (N : ℕ) := keep (S.proposals N)

theorem inner_valid (n : ℕ) : ∀ v ∈ S.inner n, v.Source lam k S.updated 1 1 := by
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · exact (S.stock.right.valid _ hv).source (S.current _ hv)
      (S.past_history _ (List.mem_append_right _ hv)) S.positive
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact (S.fast_valid _ hw).scaleBy _

theorem homogeneous_valid {n : ℕ} (hn : 1 ≤ n) :
    ∀ u ∈ S.homogeneous n, u.Candidate lam k S.updated := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have h := (source_iterated S.generator_valid (S.inner_valid n) n _ hv).scaleBy (n.factorial:ℝ)⁻¹
  exact ⟨h.done S.positive,rfl,h.many (by omega) (by omega)⟩

theorem proposal_valid (N : ℕ) :
    ∀ u ∈ S.proposals N, u.Candidate lam k S.updated := by
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · exact S.slow_valid _ hu
  obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hu
  exact S.homogeneous_valid (Nat.succ_pos n) _ hn

theorem retained_valid (N : ℕ) :
    ∀ u ∈ S.retained N, u.Kept lam (k+1) ∧ u.rank = k+1 ∧ u.Accurate lam S.updated := by
  intro u hu
  obtain ⟨he,hs⟩ := mem_keep.mp hu
  have hv := S.proposal_valid N _ he
  exact ⟨⟨hv.good,hv.rank.le,hs⟩,hv.rank,hv.exactAt⟩

theorem homogeneous_value (a : Fields m) (n : ℕ) :
    value (S.homogeneous n) a = commTerm (S.skewOp a) (S.residual a) (S.fastOp a) n := by
  rw [homogeneous,done_value,iterated_value S.generator_valid (S.inner_valid n),inner,
    value_append,value_scaleBy]
  rfl

theorem proposals_succ (N : ℕ) :
    S.proposals (N+1) = S.proposals N ++ S.homogeneous (N+1) := by
  simp [proposals,List.range_succ]

theorem proposals_value (a : Fields m) (N : ℕ) :
    value (S.proposals N) a =
      S.slowOp a + ∑ n ∈ range N, commTerm (S.skewOp a) (S.residual a) (S.fastOp a) (n+1) := by
  induction N with
  | zero => simp [proposals,slowOp]
  | succ N ih =>
    rw [S.proposals_succ,value_append,ih,S.homogeneous_value,sum_range_succ,add_assoc]

/-- Only tests through the indicated stage have any effect on the
histories used at this point. -/
def Passes (O : Oracle m) (lam : ℝ) (r : ℕ) (a : Fields m) :=
  ∀ z : Stamp, z.rank ≤ r → z.tile.fits m → History (O.fired lam a) z → z.Sane

theorem passes_prior {a : Fields m} (h : Passes S.updated lam (k+1) a) :
    Passes S.oracle lam k a := by
  intro z hr hm hh
  exact h z (hr.trans (Nat.le_succ _)) hm (hh.transfer (fun u hu he => by
    rw [updated,Oracle.fired,S.stock.left.prior S.large _ (hu.trans_le hr)]
    exact he))

theorem retained_value {a : Fields m} (h : Passes S.updated lam (k+1) a) (N : ℕ) :
    value (S.retained N) a = value (S.proposals N) a := by
  rw [retained,keep,value,value,collect_filter]
  refine collect_congr fun u hu => ?_
  have hc := S.proposal_valid N u hu
  simp only [decide_eq_true_eq]
  exact hc.no_loss a (fun he => h _ hc.rank.le hc.good.fits he.1)

theorem proposal_sym {a : Fields m} (hv : (S.residual a)ᵀ = S.residual a) (N : ℕ) :
    (value (S.proposals N) a)ᵀ = value (S.proposals N) a := by
  have he (n : ℕ) : (commTerm (S.skewOp a) (S.residual a) (S.fastOp a) n)ᵀ =
      commTerm (S.skewOp a) (S.residual a) (S.fastOp a) n := by
    rw [commTerm,transpose_smul,commPower_sym (S.skew a) (by
      rw [transpose_add,hv,transpose_smul,S.fast_sym])]
  simp only [S.proposals_value,transpose_add,transpose_sum,S.slow_sym,he]

end Stage

end XXZ
