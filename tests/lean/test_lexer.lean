import test_translation

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat


namespace Lexical
open Translation

def basic (c : U8) :=
  (97#u8 ≤ c ∧ c ≤ 122#u8) ∨ (65#u8 ≤ c ∧ c ≤ 90#u8) ∨
  (48#u8 ≤ c ∧ c ≤ 57#u8) ∨ c = 95#u8

def atom (c : U8) := basic c ∨ c = 39#u8 ∨ c = 36#u8
def digit (c : U8) := basic c ∨ c = 63#u8

set_option maxHeartbeats 2000000 in
theorem basic_exact (c : U8) : rtl.atom_byte c ⦃ b => b = true ↔ basic c ⦄ := by
  unfold rtl.atom_byte
  repeat' split
  all_goals rw [spec_ok]; simp only [basic,decide_eq_true_eq]; grind

theorem digits (bs : Slice U8) (start : Usize) (le : start.val ≤ bs.val.length) :
    rtl.digit_tail bs start ⦃ i => First start.val bs.val.length (fun j => digit bs.val[j]!) i ⦄ := by
  unfold rtl.digit_tail rtl.digit_tail_loop
  apply scan_first _ _ _ _ le
  intro i h
  simp only [rtl.digit_tail_loop.body]
  split
  next valid =>
    have inside : i.val < bs.val.length := valid
    apply spec_bind (Slice.index_usize_spec bs i inside)
    intro c read
    have atI : bs.val[i.val]! = c := by rw [getElem!_pos bs.val _ inside,read]
    apply spec_bind (basic_exact c)
    intro b yes
    split
    next hit =>
      apply advance _ _ _ i h inside bs.property
      rw [atI]
      exact Or.inl (yes.mp hit)
    next miss =>
      split
      next wild =>
        apply advance _ _ _ i h inside bs.property
        rw [atI]
        exact Or.inr wild
      next other =>
        apply (spec_ok ..).mpr
        refine ⟨h,?_⟩
        intro _ accepts
        rw [atI] at accepts
        exact miss (yes.mpr (accepts.resolve_right other))
  next no =>
    exact (spec_ok ..).mpr ⟨h,fun lt => False.elim (no lt)⟩

def quoted (bs : Slice U8) (i : Nat) := 39#u8 ∈ bs.val.take i

def front (bs : Slice U8) (i : Usize) (q : Bool) :=
  Translation.Prefix 0 bs.val.length (fun j => atom bs.val[j]!) i ∧
    (q = true ↔ quoted bs i.val)

theorem atom_step (bs : Slice U8) (i : Usize) (q next : Bool) (h : front bs i q)
    (inside : i.val < bs.val.length) (good : atom bs.val[i.val]!)
    (flag : next = true ↔ q = true ∨ bs.val[i.val]! = 39#u8) :
    (i + 1#usize) ⦃ j => front bs j next ∧
      bs.val.length - j.val < bs.val.length - i.val ⦄ := by
  apply spec_mono (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  intro j eq
  have inc : j.val = i.val+1 := by simpa using eq
  obtain ⟨⟨_,_,prefixOk⟩,prev⟩ := h
  refine ⟨⟨⟨Nat.zero_le _,by omega,?_⟩,?_⟩,by omega⟩
  · intro k lo hi
    by_cases same : k = i.val
    · exact same.symm ▸ good
    · exact prefixOk _ lo (by omega)
  · rw [inc,flag,prev,quoted,quoted,List.take_succ_eq_append_getElem inside,
      getElem!_pos bs.val _ inside,List.mem_append,List.mem_singleton,eq_comm (a := 39#u8)]

theorem main_word (bs : Slice U8) :
    rtl.atom_end_loop bs 0#usize false ⦃ out =>
      First 0 bs.val.length (fun j => atom bs.val[j]!) out.1 ∧
        (out.2 = true ↔ quoted bs out.1.val) ⦄ := by
  unfold rtl.atom_end_loop
  apply loop.spec_decr_nat (fun p => bs.val.length-p.1.val)
    (fun p => front bs p.1 p.2)
  · rintro ⟨i,q⟩ h
    change front bs i q at h
    simp only [rtl.atom_end_loop.body]
    split
    next valid =>
      have inside : i.val < bs.val.length := valid
      apply spec_bind (Slice.index_usize_spec bs i inside)
      intro c read
      have eq : bs.val[i.val]! = c := by rw [getElem!_pos bs.val _ inside,read]
      split
      next mark =>
        apply spec_bind (atom_step bs i q true h inside
          (Or.inr (Or.inl (eq.trans mark))) (by simp [eq,mark]))
        intro j step
        exact (spec_ok ..).mpr step
      next ordinary =>
        apply spec_bind (basic_exact c)
        intro b simple
        have flag : q = true ↔ q = true ∨ bs.val[i.val]! = 39#u8 := by simp [eq,ordinary]
        split
        next hit =>
          apply spec_bind (atom_step bs i q q h inside
            (Or.inl (by rw [eq]; exact simple.mp hit)) flag)
          intro j step
          exact (spec_ok ..).mpr step
        next miss =>
          split
          next endOfWord =>
            apply (spec_ok ..).mpr
            refine ⟨⟨h.1,?_⟩,h.2⟩
            intro _ good
            change atom bs.val[i.val]! at good
            rw [eq] at good
            exact miss (simple.mpr (good.resolve_right (fun other =>
              bne_iff_ne.mp endOfWord (other.resolve_left ordinary))))
          next dollar =>
            have ok : c = 36#u8 := by simpa only [bne_iff_ne,not_not] using dollar
            apply spec_bind (atom_step bs i q q h inside
              (Or.inr (Or.inr (eq.trans ok))) flag)
            intro j step
            exact (spec_ok ..).mpr step
    next endOfFile =>
      exact (spec_ok ..).mpr ⟨⟨h.1,fun lt => False.elim (endOfFile lt)⟩,h.2⟩
  · simp [front,Translation.Prefix,quoted]

theorem token_boundary (bs : Slice U8) :
    rtl.atom_end bs ⦃ last => last.val ≤ bs.val.length ∧ ∃ stop,
      First 0 bs.val.length (fun j => atom bs.val[j]!) stop ∧
      ((quoted bs stop.val ∧ First stop.val bs.val.length (fun j => digit bs.val[j]!) last)
      ∨ (¬quoted bs stop.val ∧ last = stop)) ⦄ := by
  unfold rtl.atom_end
  apply spec_bind (main_word bs)
  rintro ⟨i,b⟩ ⟨scan,flag⟩
  cases b
  · apply (spec_ok ..).mpr
    exact ⟨scan.1.2.1,i,scan,Or.inr ⟨fun h => Bool.noConfusion (flag.mpr h),rfl⟩⟩
  · apply spec_mono (digits bs i scan.1.2.1)
    intro n run
    exact ⟨run.1.2.1,i,scan,Or.inl ⟨flag.mp rfl,run⟩⟩

#print axioms basic_exact
#print axioms digits
#print axioms atom_step
#print axioms main_word
#print axioms token_boundary

end Lexical
