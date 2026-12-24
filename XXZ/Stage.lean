module

public import XXZ.Reflection

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real
open scoped Classical

namespace Atom

variable {m k : ℕ} {lam : ℝ} {u : Atom m} {us vs : List (Atom m)}

def padList (k : ℕ) (u : Atom m) : List (Atom m) :=
  (u.tile.extensions (u.tile.seg.padded m (radius k))).toList.map u.seed

def expanded (k : ℕ) (us : List (Atom m)) := us.flatMap (padList k)

theorem padList_value (h : u.tile.fits m) (k : ℕ) (a : Fields m) :
    value (padList k u) a = op a u := by
  let I := u.tile.seg.padded m (radius k)
  rw [padList,value,collect_map,collect_finite]
  change ∑ y ∈ u.tile.extensions I, u.coeff a • y.mat m = _
  rw [← Finset.smul_sum,Tile.sum_extensions (u.tile.seg.padded_covers _ _) (Span.padded_fits h _)]
  rfl

theorem expanded_value (h : ∀ u ∈ us, u.tile.fits m) (k : ℕ) (a : Fields m) :
    value (expanded k us) a = value us a := by
  rw [expanded,value_flat]
  exact collect_congr (fun u hu => padList_value (h _ hu) _ _)

theorem expanded_member (h : u ∈ expanded k vs) :
    ∃ v ∈ vs, ∃ y, v.tile.Beneath y ∧ y.seg = v.tile.seg.padded m (radius k) ∧ u = v.seed y := by
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  obtain ⟨he,hc⟩ := Tile.ext_info (v.tile.seg.padded_covers m (radius k)) (Finset.mem_toList.mp hy)
  exact ⟨v,hv,y,hc,he,rfl⟩

theorem Stock.left (h : Stock lam k (us++vs)) : Stock lam k us := by
  refine ⟨fun u hu => h.valid _ (List.mem_append_left _ hu),fun i => ?_⟩
  have he := h.small i
  rw [collect_append] at he
  exact (le_add_of_nonneg_right (collect_nonneg fun _ _ => point_nonneg _ _ _ _)).trans he

theorem Stock.right (h : Stock lam k (us++vs)) : Stock lam k vs := by
  refine ⟨fun u hu => h.valid _ (List.mem_append_right _ hu),fun i => ?_⟩
  have he := h.small i
  rw [collect_append] at he
  exact (le_add_of_nonneg_left (collect_nonneg fun _ _ => point_nonneg _ _ _ _)).trans he

/-- Outputs of the current operation, before the deterministic pruning
test. No admissibility condition is imposed on their funds. -/
structure Candidate (lam : ℝ) (k : ℕ) (O : Oracle m) (u : Atom m) : Prop where
  good : Good lam u
  rank : u.rank = k+1
  exactAt : Accurate lam O u

theorem Candidate.rev {O : Oracle m} (h : Candidate lam k O u) :
    Candidate lam k O u.rev := ⟨h.good.rev,h.rank,h.exactAt.rev⟩

theorem Candidate.scaleBy {O : Oracle m} (h : Candidate lam k O u) (c : ℝ) :
    Candidate lam k O (u.scaleBy c) := ⟨h.good.scaleBy c,h.rank,h.exactAt.scaleBy c⟩

end Atom

open Atom

/-- Uniform data at the start of a frequency stage. The identities only
need a field value after all tests have been installed. -/
structure Stage (m : ℕ) (lam : ℝ) (k : ℕ) where
  oracle : Oracle m
  ds : List (Atom m)
  vs : List (Atom m)
  large : 64 ≤ lam
  stock : Stock lam k (ds++vs)
  history : ∀ u ∈ ds++vs, u.Accurate lam oracle
  diag : ∀ u ∈ ds, u.tile.diagonal
  off : ∀ u ∈ vs, ¬ u.tile.diagonal
  current : ∀ u ∈ vs, u.rank = k

namespace Stage

variable {m k : ℕ} {lam : ℝ} (S : Stage m lam k)

def updated := S.stock.left.install S.large S.oracle

def candidates := expanded k S.vs
def slow := reflect 1 (S.candidates.map fun u => (u.dark lam k S.ds).done k 1)
def fast := reflect 1 (S.candidates.map (bright lam k S.ds))
def generator := reflect (-1) (S.candidates.flatMap (extractor lam k S.ds))

include S in
theorem positive : 0 ≤ lam := by linarith [S.large]

theorem past_history (u : Atom m) (hu : u ∈ S.ds++S.vs) : u.Accurate lam S.updated :=
  (S.history _ hu).later (S.stock.valid _ hu).rank S.stock.left S.large

theorem source (u : Atom m) (hu : u ∈ S.candidates) : u.Source lam k S.updated 1 1 := by
  obtain ⟨v,hv,y,hc,he,rfl⟩ := expanded_member hu
  exact (S.stock.right.valid _ hv).seed (S.current _ hv)
    (S.past_history _ (List.mem_append_right _ hv)) S.positive hc he

theorem slow_valid : ∀ u ∈ S.slow, u.Candidate lam k S.updated := by
  refine reflect_rec (P := Candidate lam k S.updated) ?_ (fun _ h => h.rev) (fun c _ h => h.scaleBy c)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have hg := ((S.source u hu).dark S.stock.left S.large).done S.positive
  refine ⟨hg,rfl,?_⟩
  obtain ⟨v,hv,y,hc,he,rfl⟩ := expanded_member hu
  exact dark_accurate S.stock.left S.large (S.stock.right.valid _ hv) (S.current _ hv)
    (S.off _ hv) (S.history _ (List.mem_append_right _ hv)) hc he

theorem fast_valid : ∀ u ∈ S.fast, u.Source lam k S.updated 1 1 := by
  apply source_reflect
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact (S.source _ hu).bright S.stock.left S.large

theorem generator_valid : ∀ u ∈ S.generator, u.Source lam k S.updated 1 3 := by
  apply source_reflect
  intro v hv
  obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
  exact ((S.source _ hu).bright S.stock.left S.large).inverse S.stock.left S.large
    (fun z hz => S.past_history _ (List.mem_append_left _ hz)) S.diag v hv

def diagonalOp (a : Fields m) := diagonalPart S.ds a
def residual (a : Fields m) := value S.vs a
def slowOp (a : Fields m) := value S.slow a
def fastOp (a : Fields m) := value S.fast a
def skewOp (a : Fields m) := value S.generator a
def matrix (a : Fields m) := S.diagonalOp a + S.residual a

theorem diagonal_eq (a : Fields m) :
    S.diagonalOp a = Matrix.diagonal (energy S.ds a) := diag_eq S.diag a

theorem diagonal_sym (a : Fields m) : (S.diagonalOp a)ᵀ = S.diagonalOp a := by
  rw [S.diagonal_eq,diagonal_transpose]

theorem slow_sym (a : Fields m) : (S.slowOp a)ᵀ = S.slowOp a := by
  rw [slowOp,slow,value_reflect,project_sym]

theorem fast_sym (a : Fields m) : (S.fastOp a)ᵀ = S.fastOp a := by
  rw [fastOp,fast,value_reflect,project_sym]

theorem skew (a : Fields m) : (S.skewOp a)ᵀ = -S.skewOp a := by
  rw [skewOp,generator,value_reflect,project_skew]

theorem split_raw (a : Fields m) (us : List (Atom m)) :
    value (us.map fun u => (u.dark lam k S.ds).done k 1) a +
      value (us.map (bright lam k S.ds)) a = value us a := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,value_cons,value_cons,add_add_add_comm,ih,value_cons]
    congr 1
    change ((u.coeff a * remain _ _):ℝ) • u.tile.mat m +
      (u.coeff a * switch _ _) • u.tile.mat m = u.coeff a • u.tile.mat m
    rw [← add_smul,← mul_add,remain,sub_add_cancel,mul_one]

theorem split (a : Fields m) (hv : (S.residual a)ᵀ = S.residual a) :
    S.slowOp a + S.fastOp a = S.residual a := by
  rw [slowOp,slow,fastOp,fast,value_reflect,value_reflect,← project_add,S.split_raw,
      candidates,expanded_value (fun u hu => (S.stock.right.valid _ hu).fits)]
  exact project_fix hv

theorem cancel_raw (a : Fields m) (us : List (Atom m)) (hs : ∀ u ∈ us, u ∈ S.candidates) :
    liouv (value (us.flatMap (extractor lam k S.ds)) a) (S.diagonalOp a) =
      -value (us.map (bright lam k S.ds)) a := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have he := hs u List.mem_cons_self
    have hm := (S.source _ he).fits
    rw [List.flatMap_cons,value_append,List.map_cons,value_cons,add_liouv,
      ih (fun v hv => hs v (List.mem_cons_of_mem _ hv)),neg_add]
    obtain ⟨v,hv,y,hc,hp,rfl⟩ := expanded_member he
    rw [diagonalOp,S.stock.left.extractor_eq S.large S.diag hm hc hp]

/-- Full first-order cancellation of the fast part, including all
previously retained diagonal terms. -/
theorem cancel (a : Fields m) : liouv (S.skewOp a) (S.diagonalOp a) = -S.fastOp a := by
  rw [skewOp,generator,fastOp,fast,value_reflect,value_reflect]
  exact project_liouv (S.diagonal_sym a) (S.cancel_raw a _ (fun _ h => h))

theorem magnetic (a : Fields m) : Commute (S.skewOp a) (mag m) := by
  have hc (us : List (Atom m)) (h : ∀ u ∈ us, u.tile.Neutral m) : Commute (value us a) (mag m) := by
    induction us with
    | nil => rw [value_nil]; exact Commute.zero_left _
    | cons u us ih =>
      rw [value_cons]
      exact ((h _ List.mem_cons_self).smul_left _).add_left
        (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
  exact hc _ (fun _ hu => (S.generator_valid _ hu).neutral)

end Stage

end XXZ
