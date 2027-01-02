import FictionetLayerTcp.Groups.Tcp_owed_go_first_loop
import Pool
import TcpLayer.Effect.Tcp.PlaceAfter
import TcpLayer.Effect.Tcp.SameEnds

/-! # `Tcp::owed_go_first`, the one place proofs read it

It sets the mark `goes_first` of replies in the queue, and changes nothing else. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}

/-- A reply without its mark. -/
def unmarked (owed : Owed) : Owed := { owed with goes_first := false }

/-- Two queues are one but for the marks of their replies. -/
def SameButMarks (a b : Slice Owed) : Prop := a.val.map unmarked = b.val.map unmarked

theorem SameButMarks.length {a b : Slice Owed} (same : SameButMarks a b) : a.length = b.length := by
  simpa using congrArg List.length same

/-- `after` is `before` with no mark less. -/
structure MoreMarks (before after : Slice Owed) : Prop where
  same : SameButMarks after before
  kept : ∀ {i : Nat} {owed : Owed}, before.val[i]? = some owed →
    ∃ mark, after.val[i]? = some { owed with goes_first := owed.goes_first || mark }

private theorem loop_marks {start len size : Usize} (left : Nat) :
    ∀ {places out : Slice Owed} {nth : Usize}, len.val - nth.val = left →
      Tcp.owed_go_first_loop start len ends places size nth = ok out → MoreMarks places out := by
  induction left with
  | zero =>
    intro places out nth past run
    rw [Tcp.owed_go_first_loop, ite_eq_right (show ¬ nth < len by scalar_tac)] at run
    exact Library.ok_inj run ▸ ⟨rfl, fun held => ⟨false, by rwa [Bool.or_false]⟩⟩
  | succ left ih =>
    intro places out nth rest run
    rw [Tcp.owed_go_first_loop, ite_eq_left (show nth < len by scalar_tac)] at run
    obtain ⟨place, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, borrow, run⟩ := Library.bind_ok_inv run
    obtain ⟨same, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨mark, put, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, one, run⟩ := Library.bind_ok_inv run
    obtain ⟨owed, read, borrow⟩ := Library.bind_ok_inv borrow
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj borrow
    obtain ⟨after, kept⟩ := ih (by have := Library.add_val one; simp at this; omega) run
    have held : places.val[place.val]? = some owed := by
      clear ih run
      unfold Slice.index_usize at read
      split at read <;> simp_all
    obtain rfl : mark = (owed.goes_first || same) := by
      cases same <;> cases Library.ok_inj put <;> simp
    refine ⟨after.trans (List.ext_getElem? fun i => ?_), fun {i item} at_ => ?_⟩
    · simp only [Slice.set_val_eq, List.getElem?_map, List.getElem?_set]
      split
      · next is =>
        subst is
        rw [held, ite_eq_left (List.getElem?_eq_some_iff.mp held).1]
        rfl
      · rfl
    · by_cases is : place.val = i
      · subst is
        obtain rfl := Option.some.inj (held.symm.trans at_)
        obtain ⟨more, at_⟩ := kept (i := place.val) (owed := { owed with goes_first := owed.goes_first || same })
          (by simp [(List.getElem?_eq_some_iff.mp held).1])
        exact ⟨same || more, by simpa only [Bool.or_assoc] using at_⟩
      · exact kept (by rw [Slice.set_val_eq, List.getElem?_set, ite_eq_right is]; exact at_)

/-- What a run of it leaves. -/
theorem owed_go_first_frame (run : Tcp.owed_go_first mem s ends = ok t) : ∃ owed, t = { s with owed } := by
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  exact ⟨_, (Library.ok_inj run).symm⟩

/-- What leaves the queue alone goes through `Tcp::owed_go_first`. -/
theorem owed_go_first_map {f : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow}
    (put : ∀ owed, { f s with owed, owed_start := s.owed_start, owed_len := s.owed_len } = f { s with owed })
    (reads : (f s).owed = s.owed ∧ (f s).owed_start = s.owed_start ∧ (f s).owed_len = s.owed_len) :
    Tcp.owed_go_first mem (f s) ends = (do let t ← Tcp.owed_go_first mem s ends; ok (f t)) := by
  obtain ⟨owed, start, len⟩ := reads
  unfold Tcp.owed_go_first
  rw [owed, start, len, Std.bind_assoc]
  refine congrArg _ (funext fun ⟨places, back⟩ => ?_)
  simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]
  exact congrArg _ (funext fun _ => congrArg ok (put _))

theorem owed_go_first_marks (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) (run : Tcp.owed_go_first mem s ends = ok t) :
    ∃ owed, t = { s with owed } ∧ MoreMarks (lw.view s.owed) (lw.view owed) := by
  obtain ⟨back, borrow, put⟩ := lw.as_mut s.owed
  simp only [Tcp.owed_go_first, borrow, bind_ok, uncurry_apply_pair] at run
  obtain ⟨places, loop, run⟩ := Library.bind_ok_inv run
  have marked := loop_marks _ rfl loop
  exact ⟨_, (Library.ok_inj run).symm, (put _ marked.same.length).symm ▸ marked⟩

private theorem loop_marked {start len size : Usize} (left : Nat) : ∀ {places out : Slice Owed} {nth : Usize},
    len.val - nth.val = left → size.val = places.length → start.val < size.val → len.val ≤ size.val →
      Tcp.owed_go_first_loop start len ends places size nth = ok out → ∀ {k item}, nth.val ≤ k → k < len.val →
        out.val[(start.val + k) % size.val]? = some item → item.ends = ends → item.goes_first = true := by
  induction left with
  | zero => intros; omega
  | succ left ih =>
    intro places out nth rest whole inside fits run k item from_ before at_ its
    obtain ⟨place, placed, is⟩ := place_after_spec (nth := nth) inside (by omega)
    have within : place.val < places.length := by rw [is, ← whole]; exact Nat.mod_lt _ (by omega)
    obtain ⟨owed, read, held⟩ := Library.ok_of_spec (Slice.index_usize_spec places place within)
    obtain ⟨same, compare, equal⟩ := same_ends_spec owed.ends ends
    obtain ⟨next, one, after⟩ := Library.usize_add_ok nth 1#usize (by scalar_tac)
    rw [Tcp.owed_go_first_loop, ite_eq_left (show nth < len by scalar_tac)] at run
    simp only [placed, Slice.index_mut_usize, read, bind_tc_ok, compare, one, ← apply_ite ok, bind_ok,
      uncurry_apply_pair] at run
    replace after : next.val = nth.val + 1 := by simpa using after
    obtain here | later := Nat.eq_or_lt_of_le from_
    · obtain ⟨mark, there⟩ := (loop_marks _ rfl run).kept (i := place.val) (by
        rw [Slice.set_val_eq, List.getElem?_set_self within])
      rw [← here, ← is, there] at at_
      cases at_
      cases same with
      | true => rfl
      | false => exact absurd (equal.mpr its) Bool.false_ne_true
    · exact ih (by omega) (by simpa using whole) inside fits run (by omega) before at_ its

/-- It marks each reply between `ends`. -/
theorem owed_go_first_marked (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) (run : Tcp.owed_go_first mem s ends = ok t)
    (inside : t.owed_start.val < (lw.view t.owed).length) (fits : t.owed_len.val ≤ (lw.view t.owed).length) {k : Nat}
    {item : Owed} (before : k < t.owed_len.val)
    (at_ : (lw.view t.owed).val[(t.owed_start.val + k) % (lw.view t.owed).length]? = some item) (its : item.ends = ends) :
    item.goes_first = true := by
  obtain ⟨back, borrow, put⟩ := lw.as_mut s.owed
  simp only [Tcp.owed_go_first, borrow, bind_ok, uncurry_apply_pair] at run
  obtain ⟨places, loop, run⟩ := Library.bind_ok_inv run
  have length := (loop_marks _ rfl loop).same.length
  cases Library.ok_inj run
  have size := Slice.len_val (lw.view s.owed)
  simp only [put _ length] at inside fits at_
  rw [length, ← size] at inside fits at_
  exact loop_marked _ rfl size inside fits loop (Nat.zero_le _) before at_ its

private theorem loop_total {start len size : Usize} (left : Nat) : ∀ {places : Slice Owed} {nth : Usize},
    len.val - nth.val = left → size.val = places.length → start.val < size.val → len.val ≤ size.val →
      ∃ out, Tcp.owed_go_first_loop start len ends places size nth = ok out := by
  induction left with
  | zero =>
    intro places nth past _ _ _
    exact ⟨places, by rw [Tcp.owed_go_first_loop, ite_eq_right (show ¬ nth < len by scalar_tac)]⟩
  | succ left ih =>
    intro places nth rest whole inside fits
    obtain ⟨place, placed, is⟩ := place_after_spec (nth := nth) inside (by omega)
    have within : place.val < places.length := by rw [is, ← whole]; exact Nat.mod_lt _ (by omega)
    obtain ⟨owed, read, -⟩ := Library.ok_of_spec (Slice.index_usize_spec places place within)
    have lent : places.index_mut_usize place = ok (owed, places.set place) := by
      simp only [Slice.index_mut_usize, read, bind_tc_ok]
    obtain ⟨same, compare, -⟩ := same_ends_spec owed.ends ends
    obtain ⟨next, one, after⟩ := Library.usize_add_ok nth 1#usize (by scalar_tac)
    rw [Tcp.owed_go_first_loop, ite_eq_left (show nth < len by scalar_tac)]
    simp only [placed, lent, compare, one, ← apply_ite ok, bind_ok, uncurry_apply_pair]
    exact ih (by simp at after; omega) (by simpa using whole) inside fits

/-- It never fails on a queue that lies in its storage. -/
theorem owed_go_first_total {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst} (inside : s.owed_start.val < (lw.view s.owed).length)
    (fits : s.owed_len.val ≤ (lw.view s.owed).length) : ∃ t, Tcp.owed_go_first mem s ends = ok t := by
  obtain ⟨back, borrow, -⟩ := lw.as_mut s.owed
  have size := Slice.len_val (lw.view s.owed)
  obtain ⟨_, loop⟩ := loop_total (ends := ends) (nth := 0#usize) _ rfl size (size ▸ inside) (size ▸ fits)
  exact ⟨_, by simp only [Tcp.owed_go_first, borrow, loop, bind_ok, uncurry_apply_pair]; rfl⟩

/-- Where nothing is owed the queue is written back as it was read. -/
theorem owed_go_first_none {places : Slice Owed} {back : Slice Owed → Ow} (none_ : s.owed_len = 0#usize)
    (borrow : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back)) :
    Tcp.owed_go_first mem s ends = ok { s with owed := back places } := by
  simp only [Tcp.owed_go_first, borrow, bind_ok, uncurry_apply_pair]
  rw [Tcp.owed_go_first_loop, none_, ite_eq_right (lt_irrefl _), bind_ok]

end TcpEffect
