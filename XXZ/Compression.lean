module

public import XXZ.Allocation

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

variable {I : Span} {x : Tile} {xs ys : List Tile}

/-- On the sites surviving in precisely one compressed child, the two
spins can be read from that child. -/
def Heredity (x : Tile) (xs : List Tile) :=
  ∀ ys, List.Forall₂ Tile.Beneath ys xs → Inherited x ys

theorem InsideSpan.compact (hs : InsideSpan I xs) (he : List.Forall₂ Tile.Beneath ys xs) :
    InsideSpan I ys := by
  induction he with
  | nil => simp [InsideSpan]
  | @cons y x ys xs h _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (hs x (by simp)).trans h.1
    exact ih (fun u hu => hs _ (by simp [hu])) z hz

theorem timesOn_le (he : List.Forall₂ Tile.Beneath ys xs) (i : ℕ) :
    timesOn ys i ≤ timesOn xs i := by
  induction he with
  | nil => exact le_rfl
  | @cons y x ys xs h _ ih =>
    change usesBond y i + _ ≤ usesBond x i + _
    refine Nat.add_le_add ?_ ih
    by_cases hi : i ∈ y.seg.bonds
    · simp [usesBond,hi,h.1.bonds hi]
    simp [usesBond,hi]

theorem InsideSpan.compact_gaps (hs : InsideSpan I xs) (he : List.Forall₂ Tile.Beneath ys xs) :
    #(gaps I ys) + widthSum ys ≤ #(gaps I xs) + widthSum xs := by
  have hi (i : ℕ) : (if timesOn ys i = 0 then 1 else 0) + timesOn ys i ≤
      (if timesOn xs i = 0 then 1 else 0) + timesOn xs i := by
    have := timesOn_le he i
    split_ifs <;> omega
  have hb := sum_le_sum (s := I.bonds) fun i _ => hi i
  rwa [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,hs.bond_sum,
    (hs.compact he).bond_sum] at hb

theorem perm_gaps (I : Span) (hp : ys.Perm xs) : gaps I ys = gaps I xs := by
  have he (i) : timesOn ys i = timesOn xs i := (hp.map _).sum_eq
  simp only [gaps,he]

theorem InsideSpan.perm (hs : InsideSpan I xs) (hp : ys.Perm xs) : InsideSpan I ys :=
  fun z hz => hs z (hp.mem_iff.mp hz)

theorem Inherited.perm (hs : Inherited x xs) (hp : ys.Perm xs) : Inherited x ys := by
  intro i hi y hy
  have he : timesAt ys i = timesAt xs i := (hp.map _).sum_eq
  exact hs i (he ▸ hi) y (hp.mem_iff.mp hy)

theorem order_lefts {α : Type*} (f : α → Tile) (as : List α) :
    ∃ bs : List α, bs.Perm as ∧ (lefts (bs.map f)).Pairwise (· ≤ ·) := by
  let p (a b : α) := decide ((f a).seg.left ≤ (f b).seg.left)
  have ht : ∀ a b c, p a b = true → p b c = true → p a c = true :=
    fun a b c ha hb => decide_eq_true ((of_decide_eq_true ha).trans (of_decide_eq_true hb))
  have hu : ∀ a b, (p a b || p b a) = true := by
    intro a b
    simpa [p] using le_total (f a).seg.left (f b).seg.left
  refine ⟨_, List.mergeSort_perm as p,?_⟩
  unfold lefts
  rw [List.map_map]
  exact (List.pairwise_mergeSort ht hu as).map _ fun _ _ h => of_decide_eq_true h

theorem totalWeight_append (us vs : List Key) :
    totalWeight (us++vs) = totalWeight us + totalWeight vs := by
  simp only [totalWeight,List.map_append,List.sum_append]

theorem totalWeight_nonneg (us : List Key) : 0 ≤ totalWeight us := by
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
  exact zero_le_one.trans (wave_one _)

theorem chargeCode_add (q s u q' s' u' : ℝ) :
    chargeCode (q+q') (s+s') (u+u') = chargeCode q s u + chargeCode q' s' u' := by
  unfold chargeCode
  ring

theorem chargeCode_tail (s : ℝ) : chargeCode 1 s 0 = chargeCode 1 0 0 + 3*s*log 2 := by
  unfold chargeCode
  ring

namespace Drawing

variable {ds cs : List Drawing}

theorem bundle_price (cs : List Drawing) :
    (bundle cs).price = (cs.map fun d => d.packet.price).sum := by
  induction cs with
  | nil => exact Packet.price_one
  | cons d ds ih =>
    change (d.packet * bundle ds).price = d.packet.price + _
    rw [Packet.price_mul,ih]
    rfl

theorem bundle_perm (h : ds.Perm cs) : (bundle ds).price = (bundle cs).price := by
  rw [bundle_price,bundle_price]
  exact (h.map _).sum_eq

end Drawing

open Drawing

/-- Compressed drawings are used below a root. A full drawing retains
the root even if its unary mark is omitted. -/
def Compressed (x : Tile) (k : ℕ) (P T : ℝ) (us : List Key) :=
  ∃ d : Drawing, d.Valid ∧ d.root.Beneath x ∧ d.keys.Perm us ∧
    d.packet.price + chargeCode 1 d.root.seg.width ((x.seg.width:ℝ)-d.root.seg.width) ≤
      budgetCode k P T (totalWeight us)

def CompleteRecord (x : Tile) (k : ℕ) (P T : ℝ) (us : List Key) :=
  ∃ d : Drawing, d.Valid ∧ d.root = x ∧ d.keys.Perm us ∧
    d.packet.price + 3*x.seg.width*log 2 ≤ budgetCode k P T (totalWeight us)

def Reconcile (x : Tile) (k : ℕ) (P T : ℝ) (hs : List Hit) :=
  ∀ us : List Key, us.Sublist (hs.map Hit.key) →
    Compressed x k P T us ∧ CompleteRecord x k P T us

theorem Reconcile.leaf (x : Tile) (k : ℕ) : Reconcile x k x.seg.width 0 [] := by
  intro us hu
  obtain rfl := List.sublist_nil.mp hu
  have hb := Drawing.leaf_budget x k
  constructor
  · refine ⟨.leaf x,.leaf x,.refl x,.refl [],?_⟩
    change (Drawing.leaf x).packet.price + chargeCode 1 x.seg.width
      ((x.seg.width:ℝ)-x.seg.width) ≤ budgetCode k x.seg.width 0 0
    rwa [sub_self]
  · refine ⟨.leaf x,.leaf x,rfl,.refl [],?_⟩
    rw [chargeCode_tail] at hb
    have hp : 0 ≤ chargeCode 1 0 0 := by
      unfold chargeCode
      have := (log_pos (by norm_num : (1:ℝ)<2)).le
      positivity
    change (Drawing.leaf x).packet.price + 3*x.seg.width*log 2 ≤ budgetCode k x.seg.width 0 0
    linarith

/-- A forest carries its unused width as a charge for the next join. -/
def Forest (xs : List Tile) (k : ℕ) (P T : ℝ) (us : List Key) :=
  ∃ cs : List Drawing, (∀ d ∈ cs, d.Valid) ∧ List.Forall₂ Tile.Beneath (roots cs) xs ∧
    (contents cs).Perm us ∧
    (bundle cs).price + chargeCode (roots cs).length (widthSum (roots cs))
      ((widthSum xs:ℝ)-widthSum (roots cs)) ≤ budgetCode k P T (totalWeight us)

theorem Forest.nil (k : ℕ) : Forest [] k 0 0 [] := by
  refine ⟨[],by simp,.nil,.refl [],?_⟩
  simp [bundle,Packet.price_one,roots,widthSum,chargeCode,budgetCode,room,totalWeight]

theorem Forest.cons {r k : ℕ} {P T P' T' : ℝ} {us vs : List Key}
    (h : Compressed x r P T us) (hr : r ≤ k) (hp : 0 ≤ P) (ht : 0 ≤ T)
    (hs : Forest xs k P' T' vs) :
    Forest (x::xs) k (P+P') (T+T') (us++vs) := by
  obtain ⟨d,hd,he,hk,hb⟩ := h
  obtain ⟨cs,hc,hy,hv,ha⟩ := hs
  refine ⟨d::cs,?_,.cons he hy,hk.append hv,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hd
    exact hc z hz
  change (d.packet * bundle cs).price + chargeCode (d.root::roots cs).length
    (d.root.seg.width+widthSum (roots cs):ℕ)
    (((x.seg.width+widthSum xs:ℕ):ℝ)-(d.root.seg.width+widthSum (roots cs):ℕ)) ≤ _
  rw [Packet.price_mul,List.length_cons,Nat.cast_succ,Nat.cast_add,Nat.cast_add,
    totalWeight_append,budget_add]
  have h₁ := hb.trans (budget_mono hp ht hr)
  unfold chargeCode at ha h₁ ⊢
  linarith only [ha,h₁]

theorem Forest.skip {k : ℕ} {P T N : ℝ} {us : List Key} {y : Tile}
    (hs : Forest [y] k P T us) (hy : y.Beneath x)
    (hn : 0 ≤ N) (hr : 0 ≤ room P (T+N))
    (hg : (#(gaps x.seg [y]):ℝ) ≤ N/14) : Compressed x (k+1) P (T+N) us := by
  obtain ⟨cs,hc,he,hk,hb⟩ := hs
  have hl : cs.length = 1 := by simpa [roots] using he.length_eq
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp hl
  have hd : d.root.Beneath y := (List.forall₂_cons.mp he).1
  have hk' : d.keys.Perm us := by simpa [contents] using hk
  refine ⟨d,hc _ (by simp),hd.trans hy,hk',?_⟩
  have hs' : InsideSpan x.seg [y] := by simpa [InsideSpan] using hy.1
  have hw : (x.seg.width:ℝ) ≤ y.seg.width + (#(gaps x.seg [y]):ℝ) := by
    exact_mod_cast (show x.seg.width ≤ y.seg.width + #(gaps x.seg [y]) by
      simpa [widthSum] using hs'.covered)
  apply skip_budget (u := (y.seg.width:ℝ)-d.root.seg.width) hn (by linarith) hr
  simpa only [bundle,List.map_singleton,List.prod_singleton,roots,List.length_singleton,
    widthSum,List.sum_singleton,Nat.cast_one] using hb

theorem Forest.sort {k : ℕ} {P T N : ℝ} {us : List Key}
    (hs : Forest xs k P T us) (hi : InsideSpan x.seg xs) (he : Heredity x xs)
    (hg : (#(gaps x.seg xs):ℝ) ≤ N/14) :
    ∃ cs : List Drawing, (∀ d ∈ cs, d.Valid) ∧ SortedIn x.seg (roots cs) ∧
      Inherited x (roots cs) ∧ (roots cs).length = xs.length ∧ (contents cs).Perm us ∧
      ∃ u : ℝ, (#(gaps x.seg (roots cs)):ℝ) ≤ u + N/14 ∧
      (bundle cs).price + chargeCode (roots cs).length (widthSum (roots cs)) u ≤
        budgetCode k P T (totalWeight us) := by
  obtain ⟨cs,hc,hy,hk,hb⟩ := hs
  obtain ⟨ds,hp,ho⟩ := order_lefts Drawing.root cs
  have hr : (roots ds).Perm (roots cs) := hp.map _
  refine ⟨ds,fun d hd => hc d (hp.mem_iff.mp hd),⟨(hi.compact hy).perm hr,ho⟩,
    (he _ hy).perm hr,hr.length_eq.trans hy.length_eq,(hp.flatMap_right _).trans hk,
    (widthSum xs:ℝ)-widthSum (roots cs),?_,?_⟩
  · rw [perm_gaps _ hr]
    have ha : (#(gaps x.seg (roots cs)):ℝ) + widthSum (roots cs) ≤
        #(gaps x.seg xs) + (widthSum xs:ℝ) := by exact_mod_cast hi.compact_gaps hy
    linarith
  have hw : widthSum (roots ds) = widthSum (roots cs) := (hr.map _).sum_eq
  rwa [bundle_perm hp,hr.length_eq,hw]

theorem totalWeight_write (tag : Option ℕ) (x : Tile) :
    totalWeight (writeTag tag x) = added tag := by cases tag <;> simp [writeTag,totalWeight,added,keyWeight]

theorem Forest.attach {k : ℕ} {P T N : ℝ} {us : List Key} {tag : Option ℕ}
    (hs : Forest xs k P T us) (hi : InsideSpan x.seg xs) (he : Heredity x xs)
    (hq : 0 < xs.length) (hn : 0 ≤ N) (hw : xs.length * wave k ≤ 3*N)
    (hg : (#(gaps x.seg xs):ℝ) ≤ N/14) (hl : (x.seg.width:ℝ) ≤ room P (T+N))
    (ht : xs.length ≠ 1 → tag = none)
    (hy : ∀ y, xs = [y] → y.Beneath x) :
    Compressed x (k+1) P (T+N) (writeTag tag x ++ us) ∧
      CompleteRecord x (k+1) P (T+N) (writeTag tag x ++ us) := by
  obtain ⟨cs,hc,ho,hi',heq,hk,u,hg',hb⟩ := hs.sort hi he hg
  have hp : 0 < (roots cs).length := heq ▸ hq
  have hne := List.length_pos_iff.mp hp
  let d := join x cs tag ho hne
  have hd : d.Valid := .join x cs tag ho hne hi' (by rwa [heq]) hc
  have hk' : d.keys.Perm (writeTag tag x ++ us) := (List.Perm.refl _).append hk
  have hw' : (roots cs).length * wave k ≤ 3*N := by rwa [heq]
  have htw : totalWeight (writeTag tag x ++ us) = totalWeight us + added tag := by
    rw [totalWeight_append,totalWeight_write,add_comm]
  constructor
  · by_cases hu : (roots cs).length = 1 ∧ tag = none
    · obtain ⟨hl',rfl⟩ := hu
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (heq.symm.trans hl')
      exact hs.skip (hy y rfl) hn ((Nat.cast_nonneg _).trans hl) hg
    refine ⟨d,hd,.refl _,hk',?_⟩
    change d.packet.price + chargeCode 1 x.seg.width ((x.seg.width:ℝ)-x.seg.width) ≤ _
    rw [sub_self,htw]
    have ha := tag_budget (tag := tag) hp (fun hq ht => hu ⟨hq,ht⟩)
    simpa only [add_zero] using Drawing.join_budget (tag := tag) (r := 0) ho hne hn hw'
      hg' hl hb (by rwa [add_zero])
  · refine ⟨d,hd,rfl,hk',?_⟩
    rw [htw]
    have ha := Drawing.join_budget ho hne hn hw' hg' hl hb (tag_budget_last (tag := tag) hp)
    rw [chargeCode_tail] at ha
    unfold d
    linarith only [ha]

end XXZ
