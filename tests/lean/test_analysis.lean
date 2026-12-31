import test_reachability

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Analysis
open Chain SearchChain Propagation Translation Reachable alloc.vec

def justified (levels : Vec Usize) (seen : Vec Bool) (x : Usize) (l : I32) :=
  let y := variableOf l
  y = x ∨ levels.val[y.val]! = 0#usize ∨ seen.val[y.val]! = true

theorem redundant_loop (levels : Vec Usize) (seen : Vec Bool) (x : Usize)
    (r : Slice I32) (bounds : ∀ l ∈ r.val, (variableOf l).val < levels.val.length ∧
      (variableOf l).val < seen.val.length) :
    sat.Search.redundant_loop levels seen x r 0#usize ⦃ b =>
      b = true ↔ ∀ l ∈ r.val, justified levels seen x l ⦄ := by
  let P := justified levels seen x
  let inv := fun i : Usize => i.val ≤ r.val.length ∧ ∀ j < i.val, P r.val[j]!
  unfold sat.Search.redundant_loop
  apply loop.spec_decr_nat (fun i => r.val.length-i.val) inv
  · rintro i ⟨le,prior⟩
    simp only [sat.Search.redundant_loop.body,Vec.index_slice_index,lift,bind_ok]
    split
    next inside =>
      have valid : i.val < r.val.length := inside
      apply spec_bind (Slice.index_usize_spec r i valid)
      intro l read
      have eq : r.val[i.val]! = l := by rw [getElem!_pos r.val _ valid,read]
      have member : l ∈ r.val := read ▸ List.getElem_mem _
      obtain ⟨lev,mark⟩ := bounds l member
      simp only [unsigned_abs_correct,bind_ok]
      have advance : P l → (i + 1#usize) ⦃ j => inv j ∧ r.val.length-j.val < r.val.length-i.val ⦄ := by
        intro ok
        apply spec_mono (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro j hj
        have next : j.val = i.val+1 := by simpa using hj
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro k hk
        by_cases hit : k = i.val
        · rwa [hit,eq]
        · exact prior _ (by omega)
      split
      next ne =>
        apply spec_bind (Vec.index_usize_spec levels _ lev)
        intro d hd
        have rd : levels.val[(variableOf l).val]! = d := by rw [getElem!_pos levels.val _ lev,hd]
        split
        next high =>
          apply spec_bind (Vec.index_usize_spec seen _ mark)
          intro b hb
          have rb : seen.val[(variableOf l).val]! = b := by rw [getElem!_pos seen.val _ mark,hb]
          split
          next hit =>
            apply spec_bind (advance (Or.inr (Or.inr (rb.trans hit))))
            intro j h
            exact (spec_ok ..).mpr h
          next miss =>
            apply (spec_ok ..).mpr
            refine ⟨by intro h; contradiction,?_⟩
            intro all
            have impossible := all l member
            simp only [justified,rd,rb] at impossible
            exact False.elim (miss ((impossible.resolve_left (bne_iff_ne.mp ne)).resolve_left (bne_iff_ne.mp high)))
        next zero =>
          apply spec_bind (advance (Or.inr (Or.inl (rd.trans (by simpa only [bne_iff_ne,not_not] using zero)))))
          intro j h
          exact (spec_ok ..).mpr h
      next same =>
        apply spec_bind (advance (Or.inl (by simp only [bne_iff_ne,not_not] at same; exact same)))
        intro j h
        exact (spec_ok ..).mpr h
    next stop =>
      have endAt : i.val = r.val.length := by scalar_tac
      apply (spec_ok ..).mpr
      refine ⟨fun _ l hl => ?_,fun _ => rfl⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hl
      simpa only [getElem!_pos r.val j hj] using prior j (by omega)
  · simp [inv]

def rowAt (db : sat.Rows I32) (id : Usize) (ls : List I32) :=
  ∃ lo hi : Usize, db.offsets.val[id.val]? = some lo ∧
    db.offsets.val[id.val+1]? = some hi ∧ lo.val ≤ hi.val ∧
    hi.val ≤ db.data.val.length ∧ ls = db.data.val.slice lo.val hi.val

def reasonAt {A : Type} (s : sat.Search A) (x : Usize) (row : Option (List I32)) :=
  (s.cause.val[x.val]? = some none ∧ row = none) ∨
  ∃ id ls, s.cause.val[x.val]? = some (some id) ∧ row = some ls ∧ rowAt s.db id ls ∧
    ∀ l ∈ ls, (variableOf l).val < s.level.val.length ∧ (variableOf l).val < s.seen.val.length

theorem redundant_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (x : Usize) (row : Option (List I32)) (ready : reasonAt s x row) :
    sat.Search.redundant ops s x ⦃ b => b = true ↔
      ∃ ls, row = some ls ∧ ∀ l ∈ ls, justified s.level s.seen x l ⦄ := by
  simp only [sat.Search.redundant,Vec.index_slice_index]
  rcases ready with ⟨hit,rfl⟩ | ⟨id,ls,hit,rfl,⟨lo,hi,low,high,ordered,fits,rfl⟩,bounds⟩
  · obtain ⟨ok,read⟩ := List.getElem?_eq_some_iff.mp hit
    apply spec_bind (Vec.index_usize_spec s.cause x ok)
    intro source eq
    rw [eq,read]
    apply (spec_ok ..).mpr
    simp
  obtain ⟨ok,read⟩ := List.getElem?_eq_some_iff.mp hit
  apply spec_bind (Vec.index_usize_spec s.cause x ok)
  intro source eq
  rw [eq,read]
  obtain ⟨l,hl⟩ := List.getElem?_eq_some_iff.mp low
  obtain ⟨h,hh⟩ := List.getElem?_eq_some_iff.mp high
  simp only [sat.Rows.Insts.CoreOpsIndexIndexUsizeSlice.index,
    Vec.index_slice_index,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.db.offsets id l)
  intro a ha
  rw [hl] at ha
  subst a
  apply spec_bind (UScalar.add_spec (x := id) (y := 1#usize) (by scalar_tac))
  intro j hj
  have succ : j.val = id.val+1 := by simpa using hj
  apply spec_bind (Vec.index_usize_spec s.db.offsets j (by scalar_tac))
  intro b hb
  have val : b = hi := by rw [hb]; simpa only [succ] using hh
  clear hb
  subst b
  apply spec_bind (Vec.index_Range_spec s.db.data ⟨lo,hi⟩ ordered fits)
  intro r hr
  have slice : r.val = s.db.data.val.slice lo.val hi.val := hr.1
  rw [← slice] at bounds ⊢
  apply spec_mono (redundant_loop s.level s.seen x r bounds)
  intro result post
  constructor
  · intro yes
    exact ⟨r.val,rfl,post.mp yes⟩
  · rintro ⟨ls,eq,hls⟩
    cases eq
    exact post.mpr hls

abbrev Work := Vec Bool × Vec I32 × Usize × Usize × Usize

def scan {A : Type} (ops : sat.Activity A) (s : sat.Search A) (p : Work) :=
  sat.Search.analyze_loop1.body ops s.learned s.phases s.db s.binary s.watches
    s.values s.cause s.level s.order s.activity s.log s.consumed s.depth
    p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def compact (row : List I32) (k : Nat) (l : I32) (raise : Prop) [Decidable raise] :=
  let next := row.set k l
  if raise then next.swap 1 k else next

def Effect (d : Usize) (a : Vec I32) (b k : Usize) (l : I32) (drop : Bool)
    (result : Vec I32 × Usize × Usize) :=
  if drop then result = (a,b,k)
  else result.1.val = compact a.val k.val l (d > b) ∧
    result.2.1 = (if d > b then d else b) ∧ result.2.2.val = k.val + 1

theorem minimize_step {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (marks : Vec Bool) (row : Vec I32) (back kept i : Usize)
    (inside : i.val < row.val.length) (room : 1 ≤ kept.val ∧ kept.val ≤ i.val)
    (l : I32) (read : row.val[i.val]! = l)
    (markOK : (variableOf l).val < marks.val.length)
    (levelOK : (variableOf l).val < s.level.val.length)
    (reason : Option (List I32))
    (why : reasonAt {s with seen := marks.set (variableOf l) false} (variableOf l) reason) :
    scan ops s (marks,row,back,kept,i) ⦃ result =>
      let flags := marks.set (variableOf l) false
      ∃ (a : Vec I32) (b k j : Usize) (drop : Bool), result = cont (flags,a,b,k,j) ∧
        j.val = i.val+1 ∧
        (drop = true ↔ ∃ ls, reason = some ls ∧ ∀ q ∈ ls, justified s.level flags (variableOf l) q) ∧
        Effect s.level.val[(variableOf l).val]! row back kept l drop (a,b,k) ⦄ := by
  have hit : i < row.len := inside
  simp only [scan,sat.Search.analyze_loop1.body,ite_eq_left hit,Vec.index_slice_index,
    Vec.index_mut_slice_index,lift,bind_ok,Vec.deref_mut]
  apply spec_bind (Vec.index_usize_spec row i inside)
  intro v hv
  rw [getElem!_pos row.val _ inside] at read
  rw [hv,read]
  simp only [unsigned_abs_correct,bind_ok]
  let x := variableOf l
  apply spec_bind (Vec.index_mut_usize_spec marks x markOK)
  rintro ⟨_,put⟩ hp
  simp only [uncurry'_pair] at hp
  rw [hp.2]
  apply spec_bind (redundant_exact ops {s with seen := marks.set x false} x reason why)
  intro drop decision
  let d := s.level.val[x.val]!
  apply spec_bind (Pₘ := Effect d row back kept l drop)
  rotate_left
  · rintro ⟨a,b,k⟩ e
    apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    intro j next
    exact (spec_ok ..).mpr ⟨a,b,k,j,drop,rfl,by simpa using next,decision,e⟩
  cases drop
  · have dest : kept.val < row.val.length := by omega
    simp only [Bool.false_eq_true,ite_false]
    apply spec_bind (Vec.index_mut_usize_spec row kept dest)
    rintro ⟨_,write⟩ hw
    simp only [uncurry'_pair] at hw
    rw [hw.2]
    apply spec_bind (Vec.index_usize_spec s.level x levelOK)
    intro lev value
    have eq : d = lev := by unfold d; rw [getElem!_pos s.level.val _ levelOK,value]
    apply spec_bind (Pₘ := fun p =>
      p.1.val = compact row.val kept.val l (d > back) ∧ p.2 = if d > back then d else back)
    rotate_left
    · rintro ⟨a,b⟩ hb
      apply spec_bind (UScalar.add_spec (x := kept) (y := 1#usize) (by scalar_tac))
      intro k hk
      apply (spec_ok ..).mpr
      exact ⟨hb.1,hb.2,by simpa using hk⟩
    rw [← eq]
    split
    next high =>
      have len : (row.set kept l).slice.length = row.val.length := by
        change (row.set kept l).val.length = _
        rw [Vec.set_val_eq,List.length_set]
      apply spec_bind (swap_exact (row.set kept l).slice 1#usize kept
        (by rw [len]; scalar_tac) (by rw [len]; exact dest))
      intro swapped h
      apply (spec_ok ..).mpr
      have swap : swapped.val = (row.set kept l).val.swap 1 kept.val := h.1
      rw [Vec.set_val_eq] at swap
      exact ⟨by simp only [compact,ite_eq_left high]; exact swap,by simp⟩
    next low =>
      apply (spec_ok ..).mpr
      exact ⟨by simp only [compact,ite_eq_right low]; exact Vec.set_val_eq ..,by simp⟩
  · exact (spec_ok ..).mpr rfl

def cursor (p : Work) := p.2.2.2.2.val

-- No state equality to production is assumed. A transition reads a
-- reason, clears one mark, and does exactly one logical compaction step.
inductive Pass {A : Type} (s : sat.Search A) (start : Work) : Work → Prop where
  | beginPass : Pass s start start
  | step {m r b k i l why drop a d n} {j : Usize} (prior : Pass s start (m,r,b,k,i))
      (inside : i.val < r.val.length) (read : r.val[i.val]! = l)
      (next : j.val = i.val + 1)
      (source : reasonAt {s with seen := m.set (variableOf l) false} (variableOf l) why)
      (decision : drop = true ↔ ∃ ls, why = some ls ∧ ∀ q ∈ ls,
        justified s.level (m.set (variableOf l) false) (variableOf l) q)
      (effect : Effect s.level.val[(variableOf l).val]! r b k l drop (a,d,n)) :
      Pass s start (m.set (variableOf l) false,a,d,n,j)

theorem compact_mem (xs : List I32) (l : I32) (k : Nat) (old : l ∈ xs)
    (raise : Prop) [Decidable raise] : compact xs k l raise ⊆ xs := by
  have subset : ∀ ys : List I32, ∀ n, ys.set n l ⊆ l :: ys := by
    intro ys
    induction ys with
    | nil => intro n; simp
    | cons v rest ih =>
      intro n y h
      cases n with
      | zero => simp at h ⊢; tauto
      | succ n =>
        simp at h
        rcases h with rfl|m
        · simp
        · have := ih n m
          simp at this ⊢
          tauto
  intro y mem
  have h : y ∈ xs.set k l := by
    unfold compact at mem
    split at mem
    · exact (List.swap_perm ..).mem_iff.mp mem
    · exact mem
  rcases List.mem_cons.mp (subset xs k h) with rfl|ok
  · exact old
  · exact ok

def SoundRow {A : Type} (s : sat.Search A) (m : Vec Bool) (r : Vec I32) :=
  ∀ l ∈ r.val, (variableOf l).val < m.val.length ∧ (variableOf l).val < s.level.val.length ∧
    ∃ why, reasonAt {s with seen := m} (variableOf l) why

theorem minimize_loop {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (marks : Vec Bool) (row : Vec I32) (nonempty : 0 < row.val.length)
    (ready : SoundRow s marks row) :
    sat.Search.analyze_loop1 ops s.learned s.phases s.db s.binary s.watches s.values
        s.cause s.level s.order s.activity s.log s.consumed s.depth marks row
        0#usize 1#usize 1#usize ⦃ out =>
      ∃ endPos : Usize, endPos.val = row.val.length ∧
        1 ≤ out.2.2.2.val ∧ out.2.2.2.val ≤ endPos.val ∧
        Pass s (marks,row,0#usize,1#usize,1#usize)
          (out.1,out.2.1,out.2.2.1,out.2.2.2,endPos) ⦄ := by
  let start : Work := (marks,row,0#usize,1#usize,1#usize)
  let inv : Work → Prop := fun (m,r,b,k,i) =>
    Pass s start (m,r,b,k,i) ∧ 1 ≤ k.val ∧ k.val ≤ i.val ∧ i.val ≤ r.val.length ∧
    r.val.length = row.val.length ∧ r.val ⊆ row.val ∧ m.val.length = marks.val.length
  unfold sat.Search.analyze_loop1
  apply loop.spec_decr_nat (fun p => row.val.length - cursor p) inv
  · rintro ⟨m,r,b,k,i⟩ ⟨past,pos,le,off,len,sub,ms⟩
    by_cases inside : i.val < r.val.length
    · let l := r.val[i.val]!
      have old : l ∈ r.val := by unfold l; rw [getElem!_pos r.val _ inside]; exact List.getElem_mem _
      obtain ⟨bound,level,why,good⟩ := ready l (sub old)
      have reason : reasonAt {s with seen := m.set (variableOf l) false} (variableOf l) why := by
        simpa only [reasonAt,Vec.set_val_eq,List.length_set,ms] using good
      apply spec_mono (minimize_step ops s m r b k i inside ⟨pos,le⟩ l rfl (by omega) level why reason)
      intro result h
      obtain ⟨a,d,n,j,drop,rfl,next,choice,effect⟩ := h
      have facts : 1 ≤ n.val ∧ n.val ≤ j.val ∧ a.val.length = r.val.length ∧ a.val ⊆ r.val := by
        unfold Effect at effect
        split at effect
        · simp only [Prod.mk.injEq] at effect
          obtain ⟨rfl,rfl,rfl⟩ := effect
          exact ⟨pos,by omega,rfl,fun _ h => h⟩
        · obtain ⟨eq,_,count⟩ := effect
          change a.val = _ at eq
          change n.val = k.val+1 at count
          rw [eq]
          refine ⟨by omega,by omega,?_,compact_mem _ _ _ old _⟩
          unfold compact
          split <;> simp
      obtain ⟨positive,room,size,mem⟩ := facts
      refine ⟨⟨.step past inside rfl next reason choice effect,positive,room,?_,
        size.trans len,fun _ h => sub (mem h),?_⟩,?_⟩
      · omega
      · simp only [Vec.set_val_eq,List.length_set,ms]
      · simp only [cursor]
        omega
    · have stop : ¬i < r.len := inside
      simp only [sat.Search.analyze_loop1.body,ite_eq_right stop]
      apply (spec_ok ..).mpr
      exact ⟨i,by omega,pos,le,past⟩
  · exact ⟨.beginPass,by decide,le_rfl,nonempty,rfl,fun _ h => h,rfl⟩

abbrev Frame (A : Type) := Vec I32 × Vec Bool × sat.Rows I32 × sat.WatchLists sat.Watch ×
  sat.WatchLists sat.Watch × Vec I32 × Vec (Option Usize) × Vec Usize × Vec Usize ×
  Vec A × Vec Usize × Usize × Usize × Vec Bool × Vec I32 × Usize × Usize × Usize × Usize
abbrev Finish (A : Type) := Vec I32 × Vec Bool × sat.Rows I32 × sat.WatchLists sat.Watch ×
  sat.WatchLists sat.Watch × Vec I32 × Vec (Option Usize) × Vec Usize × Vec Usize ×
  Vec A × Vec Usize × Usize × Usize × Vec Bool × Vec I32 × Usize

def pack {A : Type} (s : sat.Search A) (row : Vec I32) (id count pos pivot : Usize) : Frame A :=
  (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
    s.activity,s.log,s.consumed,s.depth,s.seen,row,id,count,pos,pivot)

def search {A : Type} : Frame A → sat.Search A
  | (v,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,_,_,_,_,_) => ⟨v,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks⟩

def remaining {A : Type} : Frame A → Nat
  | (_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pos,_) => pos.val

def enabled {A : Type} (add : A → A → A) (bump : A) (base : Nat)
    (state : Frame A) (cut : Cut A) (front : List Nat) :=
  let s := search state
  let (_,_,_,_,_,_,_,_,_,_,_,_,_,_,tail,id,count,pos,pivot) := state
  ∃ lo hi : Usize,
    s.db.offsets.val[id.val]? = some lo ∧ s.db.offsets.val[id.val+1]? = some hi ∧
    lo.val ≤ hi.val ∧ hi.val ≤ s.db.data.val.length ∧
    ReasonBounds s.level (view s.activity s.seen tail count) (s.db.data.val.slice lo.val hi.val) ∧
    pos.val ≤ s.log.val.length ∧
    cut = (s.db.data.val.slice lo.val hi.val).foldl (addLit add bump s.level.val s.depth pivot)
      (view s.activity s.seen tail count) ∧
    (∀ i, i < pos.val → s.log.val[i]!.val < cut.seen.length) ∧
    (List.range pos.val).filter
      (fun j => decide (base ≤ j) && cut.seen[s.log.val[j]!.val]!) = front ∧
    cut.num = front.length ∧ 0 < cut.num ∧
    ∀ i, base < i → i < pos.val → ∃ src, s.cause.val[s.log.val[i]!.val]? = some (some src)

def Picked {A : Type} (state : Frame A) (cut : Cut A) (front : List Nat)
    (r : ControlFlow (Frame A) (Finish A)) :=
  let s := search state
  ∃ i : Usize, i.val ∈ front ∧ (∀ j ∈ front, j ≤ i.val) ∧
    let p := s.log.val[i.val]!
    match r with
    | done (u,v,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,row,x) =>
      front = [i.val] ∧ x = p ∧ row.val = cut.tail ∧ scores.val = cut.scores ∧
      marks.val = cut.seen.set p.val false ∧
      (u,v,db,bin,w,vals,causes,levels,order,log,ptr,depth) =
      (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
        s.log,s.consumed,s.depth)
    | cont (u,v,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,row,src,left,next,x) =>
      1 < cut.num ∧ x = p ∧ next = i ∧ left.val+1 = cut.num ∧
      s.cause.val[p.val]? = some (some src) ∧ row.val = cut.tail ∧
      scores.val = cut.scores ∧ marks.val = cut.seen.set p.val false ∧
      (u,v,db,bin,w,vals,causes,levels,order,log,ptr,depth) =
      (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
        s.log,s.consumed,s.depth)

inductive AnalysisPath {A : Type} (add : A → A → A) (bump : A) (base : Nat)
    (start : Frame A) : Frame A → Prop where
  | first : AnalysisPath add bump base start start
  | advance {p q cut front} (prior : AnalysisPath add bump base start p)
      (read : enabled add bump base p cut front) (event : Picked p cut front (cont q)) :
      AnalysisPath add bump base start q

theorem decreases {A : Type} (add : A → A → A) (bump : A) (base : Nat)
    {p q : Frame A} {cut : Cut A} {front : List Nat} (read : enabled add bump base p cut front)
    (event : Picked p cut front (cont q)) : remaining q < remaining p := by
  rcases p with ⟨v,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,tail,id,count,pos,pivot⟩
  rcases q with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,next,_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,filtered,_⟩ := read
  obtain ⟨i,mem,_,_,_,eq,_⟩ := event
  rw [← filtered] at mem
  change next = i at eq
  exact eq.symm ▸ List.mem_range.mp (List.mem_filter.mp mem).1

theorem analyze_first {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : sat.Search A) (row : Vec I32)
    (id count pos pivot : Usize) (bump : A) (base : Nat)
    (ready : ∀ p, AnalysisPath add bump base (pack s row id count pos pivot) p →
      ∃ cut front, enabled add bump base p cut front) :
    sat.Search.analyze_loop0 (operations add grow shrink large)
      s.learned s.phases s.db s.binary s.watches s.values s.cause s.level s.order
      s.activity s.log s.consumed s.depth s.seen row id bump count pos pivot ⦃ out =>
        ∃ p cut front, AnalysisPath add bump base (pack s row id count pos pivot) p ∧
          enabled add bump base p cut front ∧ Picked p cut front (done out) ⦄ := by
  unfold sat.Search.analyze_loop0
  apply loop.spec_decr_nat remaining (AnalysisPath add bump base (pack s row id count pos pivot))
  · rintro p past
    obtain ⟨cut,front,ok⟩ := ready p past
    apply spec_mono (P₀ := Picked p cut front)
    · rcases p with ⟨v,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,r,idx,c,j,x⟩
      obtain ⟨lo,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := ok
      exact production_pick add grow shrink large ⟨v,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks⟩ idx x bump r c j lo hi base
        h1 h2 h3 h4 h5 h6 cut h7 h8 front h9 h10 h11 h12
    · rintro (q|q) event
      · exact ⟨.advance past ok event,decreases add bump base ok event⟩
      · exact ⟨p,cut,front,past,ok,event⟩
  · exact .first

theorem key_val (l : I32) : (variableOf l).val = l.val.natAbs := by
  unfold variableOf
  rw [U32.cast_Usize_val_eq]
  have cast (x : I32) : (IScalar.hcast .U32 x).val = x.bv.toNat := by
    change (BitVec.signExtend 32 (x.bv : BitVec 32)).toNat = _
    simp
  have bound : l.bv.toNat < 2^32 := l.bv.isLt
  unfold magnitude
  rw [cast]
  change _ = l.bv.toInt.natAbs
  rw [BitVec.toInt_eq_toNat_cond]
  split
  next neg =>
    change l.bv.toInt < 0 at neg
    rw [BitVec.toInt_eq_toNat_cond] at neg
    change ((0 : BitVec 32) - l.bv).toNat = _
    rw [zero_sub, BitVec.toNat_neg]
    change (4294967296 - l.bv.toNat) % 4294967296 = (if 2*l.bv.toNat < 4294967296 then (l.bv.toNat : Int) else l.bv.toNat - 4294967296).natAbs
    omega
  next pos =>
    change ¬ l.bv.toInt < 0 at pos
    rw [BitVec.toInt_eq_toNat_cond] at pos
    omega

def sourceNumber : Option Usize → Nat
  | none => 0
  | some id => id.val + 1

-- The reason and level arrays are not cleared on a physical rollback.
-- Project metadata only for the occupied indices of the production log.
def atRank {A : Type} (s : sat.Search A) (rank : Nat) (e : Entry) : Prop :=
  ∃ x : Usize, ∃ v : I32, ∃ d : Usize, ∃ cause : Option Usize,
    s.log.val[rank]? = some x ∧ s.values.val[x.val]? = some v ∧
    s.level.val[x.val]? = some d ∧ s.cause.val[x.val]? = some cause ∧
    x.val = v.val.natAbs ∧ v ≠ 0#i32 ∧ e = ⟨v.val,d.val,sourceNumber cause,rank⟩

def mirror {A : Type} (s : sat.Search A) (trail : List Entry) :=
  trail.length = s.log.val.length ∧
  ∀ (i : Nat) (e : Entry), trail[i]? = some e → atRank s i e

theorem record_mirror {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (trail : List Entry) (paired : mirror s trail)
    (l : I32) (why : Option Usize) (nz : l ≠ 0#i32)
    (valid : (variableOf l).val < s.values.val.length)
    (unused : s.values.val[(variableOf l).val] = 0#i32)
    (cause : (variableOf l).val < s.cause.val.length)
    (level : (variableOf l).val < s.level.val.length)
    (room : s.log.val.length < Usize.max) :
    sat.Search.record ops s l why ⦃ out =>
      mirror out (trail ++ [⟨l.val,s.depth.val,sourceNumber why,trail.length⟩]) ⦄ := by
  apply spec_mono (record_exact ops s l why valid unused cause level room)
  rintro t ⟨log,added,rfl⟩
  change log.val = s.log.val ++ [variableOf l] at added
  obtain ⟨len,pairs⟩ := paired
  constructor
  · simp [added,len]
  intro i e hit
  by_cases old : i < trail.length
  · rw [List.getElem?_append_left old] at hit
    obtain ⟨x,v,d,c,atLog,value,depth,origin,slot,nonzero,rfl⟩ := pairs _ _ hit
    have ne : (variableOf l).val ≠ x.val := by
      intro eq
      rw [← eq,getElem?_pos s.values.val _ valid,unused] at value
      exact nonzero (Option.some.inj value).symm
    refine ⟨x,v,d,c,?_,?_,?_,?_,slot,nonzero,rfl⟩
    · change log.val[i]? = _
      rw [added,List.getElem?_append_left (by omega),atLog]
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_ne ne]
      exact value
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_ne ne]
      exact depth
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_ne ne]
      exact origin
  · have bound := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [List.length_append,List.length_singleton] at bound
    have last : i = trail.length := by omega
    subst i
    simp at hit
    subst e
    refine ⟨variableOf l,l,s.depth,why,?_,?_,?_,?_,key_val l,nz,rfl⟩
    · change log.val[trail.length]? = _
      simp [added,len]
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_self valid]
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_self level]
    · simp only [show index (magnitude l) = variableOf l from rfl,Vec.set_val_eq,List.getElem?_set_self cause]

-- Each physical row may be permuted when a watched head moves.
-- Indices are stable, including the zero-based ids stored in causes.
def aligned (rows : sat.Rows I32) (db : _root_.Array Clause) :=
  rows.offsets.val.length = db.size + 1 ∧
  ∀ (id : Usize) c, db[id.val]? = some c →
    ∃ ls, rowAt rows id ls ∧ (ls.map IScalar.val).Perm c

def representsSearch {A : Type} (base db : _root_.Array Clause) (s : sat.Search A)
    (trail : List Entry) (values : _root_.Array Entry) :=
  aligned s.db db ∧ mirror s trail.reverse ∧ Execution base db trail values

theorem record_refines {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    {base db : _root_.Array Clause} {trail : List Entry} {values : _root_.Array Entry}
    (before : representsSearch base db s trail values)
    (l : I32) (why : Option Usize) (nz : l ≠ 0#i32)
    (valid : (variableOf l).val < s.values.val.length)
    (unused : s.values.val[(variableOf l).val] = 0#i32)
    (cause : (variableOf l).val < s.cause.val.length)
    (level : (variableOf l).val < s.level.val.length)
    (room : s.log.val.length < Usize.max)
    (checked : checkPush db values (layer trail)
      ⟨l.val,s.depth.val,sourceNumber why,trail.length⟩ = true) :
    sat.Search.record ops s l why ⦃ out =>
      let e := Entry.mk l.val s.depth.val (sourceNumber why) trail.length
      representsSearch base db out (e :: trail) (Reachable.record values e) ⦄ := by
  obtain ⟨rows,pairs,run⟩ := before
  apply spec_mono (exposes _ _ (record_exact ops s l why valid unused cause level room))
  rintro t ⟨⟨log,_,eq⟩,actual⟩
  have same := record_mirror ops s trail.reverse pairs l why nz valid unused cause level room
  rw [actual] at same
  have extension := (spec_ok ..).mp same
  refine ⟨?_,?_,.assign run checked⟩
  · rw [eq]
    exact rows
  · simpa only [List.reverse_cons,List.length_reverse] using extension

theorem heap_reason {A : Type} {s : sat.Search A} {base db : _root_.Array Clause}
    {trail : List Entry} {values : _root_.Array Entry}
    (rep : representsSearch base db s trail values)
    (rank : Nat) (e : Entry) (hit : trail.reverse[rank]? = some e)
    (id : Usize) (source : e.reason = id.val+1)
    (c : Clause) (storedRow : db[id.val]? = some c) :
    ∃ x : Usize, s.log.val[rank]? = some x ∧ s.cause.val[x.val]? = some (some id) ∧
      ∃ ls, rowAt s.db id ls ∧ (ls.map IScalar.val).Perm c := by
  obtain ⟨x,v,d,why,log,_,_,origin,_,_,rfl⟩ := rep.2.1.2 _ _ hit
  cases why with
  | none => simp [sourceNumber] at source
  | some k =>
    have same : k = id := UScalar.eq_of_val_eq (Nat.succ.inj source)
    subst k
    exact ⟨x,log,origin,rep.1.2 id c storedRow⟩

-- Guard, sticky and parity operate on the exact integer significand.
-- The all-zero discarded suffix is an exact halfway tie only with guard set.
def bitRound (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 =>
    let high := n >>> (k+1)
    if n.testBit k && (n % 2^k != 0 || n.testBit (k+1)) then high+1 else high

theorem bit_round_exact (n k : Nat) : bitRound n k = nearestEven n (2^k) := by
  cases k with
  | zero => simp [bitRound,nearestEven,Nat.mod_one]
  | succ k =>
    simp only [bitRound,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,nearestEven]
    rw [Nat.pow_succ,Nat.mod_mul]
    have small := Nat.mod_lt n (show 0 < 2^k by positivity)
    have splitBit : n / 2^k % 2 = 0 ∨ n / 2^k % 2 = 1 := by omega
    rcases splitBit with low|high
    · rw [low, Nat.mul_zero]
      split <;> split <;> omega
    · rw [high,Nat.mul_one]
      split <;> split <;> omega

def quantize (n k : Nat) :=
  let spacing := n.log2-k-52
  min infinityUnits ((bitRound n (k+spacing)) <<< spacing)

theorem quantize_exact (n k : Nat) : quantize n k = roundUnits n k := by
  simp only [quantize,roundUnits,bit_round_exact,Nat.pow_add,Nat.shiftLeft_eq]

theorem unique_quantized_bits (n k : Nat) :
    ∃! w, w ≤ 2047*2^52 ∧ units w = quantize n k := by
  rw [quantize_exact]
  exact rounded_encoding n k

def finished {A : Type} (s : sat.Search A) (r : Vec I32) (pivot : Usize) : Finish A :=
  (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
   s.activity,s.log,s.consumed,s.depth,s.seen,r,pivot)

def firstCut {A : Type} (add : A → A → A) (bump : A) (base : Nat)
    (s : sat.Search A) (id : Usize) (t : sat.Search A) (r : Vec I32) (x : Usize) :=
  ∃ seed : Vec I32, seed.val = [0#i32] ∧ ∃ p cut front,
    AnalysisPath add bump base (pack s seed id 0#usize s.log.len 0#usize) p ∧
    enabled add bump base p cut front ∧ Picked p cut front (done (finished t r x))

-- Structural bounds only. No premise specifies the returned row, the
-- position of the pivot, the backjump level or the keep/drop choices.
def cutRoom {A : Type} (t : sat.Search A) (r : Vec I32) (x : Usize) :=
  0 < r.val.length ∧ ∃ v : I32, t.values.val[x.val]? = some v ∧
    v.val ≠ IScalar.min .I32 ∧
    ∀ h : I32, h.val = -v.val → SoundRow t t.seen (r.set 0#usize h)

theorem analyze_exact {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : sat.Search A) (row : Vec I32) (empty : row.val = [])
    (id : Usize) (bump : A) (base : Nat)
    (ready : ∀ seed : Vec I32, seed.val = [0#i32] →
      ∀ p, AnalysisPath add bump base (pack s seed id 0#usize s.log.len 0#usize) p →
      ∃ cut front, enabled add bump base p cut front)
    (bounds : ∀ t r x, firstCut add bump base s id t r x → cutRoom t r x) :
    sat.Search.analyze (operations add grow shrink large) s row id bump ⦃ result =>
      ∃ t r x, firstCut add bump base s id t r x ∧
        ∃ (v h : I32) (stop : Usize),
          t.values.val[x.val]? = some v ∧ h.val = -v.val ∧
          stop.val = r.val.length ∧ 1 ≤ result.1.1.val ∧ result.1.1.val ≤ stop.val ∧
          result.2.1 = {t with seen := result.2.1.seen} ∧
          Pass t (t.seen,r.set 0#usize h,0#usize,1#usize,1#usize)
            (result.2.1.seen,result.2.2,result.1.2,result.1.1,stop) ⦄ := by
  simp only [sat.Search.analyze,Vec.index_slice_index,Vec.index_mut_slice_index]
  apply spec_bind (Vec.push_spec row 0#i32 (by rw [empty,List.length_nil]; scalar_tac))
  intro seed pushed
  rw [empty,List.nil_append] at pushed
  apply spec_bind (analyze_first add grow shrink large s seed id 0#usize s.log.len
    0#usize bump base (ready seed pushed))
  rintro ⟨u,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,r,x⟩ prior
  let t : sat.Search A := ⟨u,ph,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks⟩
  have path : firstCut add bump base s id t r x := ⟨seed,pushed,prior⟩
  obtain ⟨nonempty,v,value,ok,legal⟩ := bounds t r x path
  obtain ⟨valid,read⟩ := List.getElem?_eq_some_iff.mp value
  apply spec_bind (Vec.index_usize_spec t.values x valid)
  intro a fetch
  rw [fetch,read]
  apply spec_bind (IScalar.sub_spec (x := 0#i32) (y := v) (by scalar_tac) (by scalar_tac))
  intro h eq
  have inv : h.val = -v.val := by simpa using eq
  apply spec_bind (Vec.index_mut_usize_spec r 0#usize nonempty)
  rintro ⟨_,write⟩ put
  simp only [uncurry'_pair] at put
  rw [put.2]
  have len : (r.set 0#usize h).val.length = r.val.length := by rw [Vec.set_val_eq,List.length_set]
  apply spec_bind (minimize_loop (operations add grow shrink large) t marks (r.set 0#usize h)
    (by rw [len]; exact nonempty) (legal h inv))
  rintro ⟨m,y,back,k⟩ ⟨stop,last,lo,hi,run⟩
  apply (spec_ok ..).mpr
  exact ⟨t,r,x,path,v,h,stop,value,inv,last.trans len,lo,hi,rfl,run⟩

theorem watch_order (v : _root_.Array Entry) (row : Clause) (lit other hit : Int)
    (out : Clause) (event : revisit v row lit other hit = some out) :
    out.Perm row := by
  cases row with
  | nil => simp [revisit] at event
  | cons a tail =>
    cases tail with
    | nil => simp [revisit] at event
    | cons b rest =>
      simp only [revisit,guard] at event
      split at event <;> try contradiction
      next active =>
        have has : a = -lit ∨ b = -lit := by
          simp at active
          tauto
        have oriented : ((if a == -lit then b else a) :: -lit :: rest).Perm (a :: b :: rest) := by
          by_cases first : a = -lit
          · simp only [beq_iff_eq,ite_eq_left first]
            rw [first]
            exact List.Perm.swap _ _ _
          · simp only [beq_iff_eq,ite_eq_right first]
            rw [has.resolve_left first]
        generalize h : (if a == -lit then b else a) = kept at oriented event
        repeat' split at event
        all_goals first
          | contradiction
          | exact (Option.some.inj event) ▸ List.Perm.refl _
          | exact (Option.some.inj event) ▸ oriented
          | exact (Option.some.inj event) ▸ (List.swap_perm _ _ _).trans oriented

theorem false_value {values : _root_.Array Entry} {x : Int}
    (bad : falseIn values x = true) : x ≠ 0 ∧ values[x.natAbs]!.lit = -x := by
  simp only [falseIn,Bool.and_eq_true,bne_iff_ne,Option.any_eq_true,beq_iff_eq] at bad
  obtain ⟨ne,e,hit,off⟩ := bad
  obtain ⟨valid,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  exact ⟨ne,by rw [getElem!_pos values _ valid,eq,off]⟩

-- For a conflict choose u = 0. For a unit choose its unique free
-- literal. Either situation must prevent the next decision.
theorem no_unpropagated (values : _root_.Array Entry) (row : Clause) (u : Int)
    (unique : row.Nodup)
    (pending : ∀ x ∈ row, falseIn values x = true ∨
      (x = u ∧ x ≠ 0 ∧ values[x.natAbs]!.lit = 0)) : quiet values row = false := by
  induction row with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases pending l (List.mem_cons_self ..) with off | ⟨eq,nz,free⟩
    · obtain ⟨nz,read⟩ := false_value off
      have ne : -l ≠ l := by omega
      have nonzero : -l ≠ 0 := by omega
      simp only [quiet,read,beq_iff_eq,ite_eq_right ne,ite_eq_right nonzero]
      exact ih nd (fun a ha => pending a (List.mem_cons_of_mem _ ha))
    · have all : ∀ x ∈ rest, falseIn values x = true := by
        intro x hx
        rcases pending x (List.mem_cons_of_mem _ hx) with ok | bad
        · exact ok
        · exact False.elim (fresh ((bad.1.trans eq.symm) ▸ hx))
      simp only [quiet,free,beq_iff_eq,ite_eq_right (Ne.symm nz),ite_true]
      simpa using all

#print axioms redundant_loop
#print axioms redundant_exact
#print axioms minimize_step
#print axioms compact_mem
#print axioms minimize_loop
#print axioms decreases
#print axioms analyze_first
#print axioms key_val
#print axioms record_mirror
#print axioms record_refines
#print axioms heap_reason
#print axioms bit_round_exact
#print axioms quantize_exact
#print axioms unique_quantized_bits
#print axioms analyze_exact
#print axioms watch_order
#print axioms false_value
#print axioms no_unpropagated

end Analysis
