import FictionetStack.Groups.sockets_TcpEntry_EMPTY
import CoreProofs.Lemmas.Loop.For
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse

/-! # The row `add_tcp` takes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The entry of a row just taken: a new socket's, under its generation and its handle's tag. -/
def newTcpEntry (generation : U32) (tag : U64) : sockets.TcpEntry :=
  { sockets.TcpEntry.EMPTY with tag, generation, state := .Named }

/-- A new socket has the settings every socket starts with. -/
theorem newTcpEntry_settings (generation : U32) (tag : U64) :
    (newTcpEntry generation tag).settings = sockets.tcp.Settings.NEW := by
  simp [newTcpEntry, sockets.TcpEntry.EMPTY]

/-- The row of `h` was free (`old`) in `before`. In `after` it holds a new socket's entry, its
generation one higher and its tag the handle's, and every other row is as it was. -/
structure TcpRowTaken (tcp : sockets.TcpMemory TM TE B G C O) (before after : sockets.tcp.TcpSockets TM TE B G C O)
    (h : sockets.TcpHandle) (entries final : Slice sockets.TcpEntry) (old : sockets.TcpEntry) (generation : U32) :
    Prop where
  tag : h.tag ≠ 0#u64
  read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries
  left : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok final
  was : entries[UScalar.cast .Usize h.row]? = some old
  free : old.state = .Free
  grown : generation.val = old.generation.val + 1
  now : final[UScalar.cast .Usize h.row]? = some (newTcpEntry generation h.tag)
  others : ∀ i : Usize, i ≠ UScalar.cast .Usize h.row → final[i]? = entries[i]?

/-- The same of the entries a walk of `add` from `index` was given and left. -/
private structure Walked (tcp : sockets.TcpMemory TM TE B G C O) (index : Usize) (before after : TE)
    (h : sockets.TcpHandle) (entries final : Slice sockets.TcpEntry) (slot : Usize) (old : sockets.TcpEntry)
    (generation : U32) : Prop where
  tag : h.tag ≠ 0#u64
  read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before = ok entries
  left : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after = ok final
  from_ : index.val ≤ slot.val
  width : sockets.row_u32 slot = ok (some h.row)
  was : entries[slot]? = some old
  free : old.state = .Free
  grown : generation.val = old.generation.val + 1
  now : final[slot]? = some (newTcpEntry generation h.tag)
  others : ∀ i : Usize, i ≠ slot → final[i]? = entries[i]?

/-- Past a row whose place has no `u32` number, no place has one. -/
theorem row_u32_narrow {low high : Usize} (narrow : sockets.row_u32 low = ok none) (le : low.val ≤ high.val) :
    sockets.row_u32 high = ok none := by
  unfold sockets.row_u32 at narrow ⊢
  simp only [lift, Std.bind_ok] at narrow ⊢
  split at narrow
  · rename_i past
    exact ite_eq_left (show high.val > _ from Nat.lt_of_lt_of_le past le)
  · cases Library.ok_inj narrow

/-- The place of a row number has a number. -/
theorem row_u32_of_cast (r : U32) : ∃ row, sockets.row_u32 (UScalar.cast .Usize r) = ok (some row) := by
  unfold sockets.row_u32
  simp only [lift, Std.bind_ok]
  rw [ite_eq_right (by
    show ¬ (UScalar.cast UScalarTy.Usize r).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val
    rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq, show core.num.U32.MAX.val = 2 ^ 32 - 1 from rfl]
    have : r.val < 2 ^ 32 := r.hBounds
    omega)]
  exact ⟨_, rfl⟩

private theorem walk (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (set : U32) (rows : Usize) :
    ∀ (t : TE) (count index : Usize) res, sockets.tcp.TcpSockets.add_loop tcp t count set rows index = ok res →
      ∀ h, res.1 = .Ok h → ∃ entries final slot old generation,
        Walked tcp index t res.2.1 h entries final slot old generation := by
  intro t count index
  generalize distance : rows.val - index.val = n
  induction n using Nat.strong_induction_on generalizing t count index with
  | _ n ih =>
  subst n
  intro res run h named
  rw [sockets.tcp.TcpSockets.add_loop.eq_def] at run
  by_cases inRange : index < rows
  · rw [ite_eq_left inRange] at run
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index rows inRange
    have less : rows.val - next.val < rows.val - index.val := by
      change index.val < rows.val at inRange
      omega
    obtain ⟨entries, back, read, borrowed, view⟩ := entriesLaw t
    rw [borrowed, Std.bind_ok] at run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    -- A row given back as it was lent: the walk goes on over the same rows.
    have goes : ∀ {given : Option sockets.TcpEntry},
        (∀ i : Usize, (entries.set_opt index given)[i]? = entries[i]?) →
        sockets.tcp.TcpSockets.add_loop tcp (back (entries.set_opt index given)) count set rows next = ok res →
        ∃ entries final slot old generation, Walked tcp index t res.2.1 h entries final slot old generation := by
      intro given same run
      obtain ⟨entries', final, slot, old, generation, rest⟩ := ih _ less _ count next rfl res run h named
      cases Library.ok_inj ((view (entries.set_opt index given) (by simp [Slice.length])).symm.trans rest.read)
      exact ⟨entries, final, slot, old, generation,
        { rest with
          read
          from_ := by have := rest.from_; omega
          was := (same slot).symm.trans rest.was
          others := fun i other => (rest.others i other).trans (same i) }⟩
    have lentBack : ∀ i : Usize, (entries.set_opt index entries[index]?)[i]? = entries[i]? := by
      intro i
      cases at_ : entries[index]? with
      | none => rw [slice_set_opt_none_getElem?]
      | some e =>
        by_cases here : i = index
        · subst i
          rw [slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp
            ((slice_getElem?_eq_val entries index).symm.trans at_)).1, at_]
        · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm here)]
    cases at_ : entries[index]? with
    | none =>
      rw [at_] at run lentBack
      dsimp only at run
      rw [added, Std.bind_ok] at run
      exact goes lentBack run
    | some e =>
      rw [at_] at run lentBack
      dsimp only at run
      obtain ⟨free, isFree, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i isTrue
        subst isTrue
        have state : e.state = .Free := by cases s : e.state <;> simp [s] at isFree ⊢
        split at run
        · obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
          obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
          obtain ⟨count', _, run⟩ := Library.bind_ok_inv run
          obtain ⟨row, width, run⟩ := Library.bind_ok_inv run
          cases row with
          | none =>
            -- No later row has a number either.
            dsimp only at run
            rw [added, Std.bind_ok] at run
            obtain ⟨_, _, slot, _, _, rest⟩ := ih _ less _ count' next rfl res run h named
            cases Library.ok_inj ((row_u32_narrow width (by have := rest.from_; omega)).symm.trans rest.width)
          | some row =>
            cases Library.ok_inj run
            cases named
            have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries index).symm.trans at_)).1
            have sum := Library.add_val grown
            exact ⟨entries, _, index, e, generation,
              { tag := tag_of_ne_zero tagged fun zero => by
                  rw [zero] at sum
                  exact absurd sum (Nat.succ_ne_zero _).symm
                read
                left := view _ (by simp [Slice.length])
                from_ := le_rfl
                width
                was := at_
                free := state
                grown := sum
                now := slice_set_opt_some_getElem?_self _ _ _ bound
                others := fun i other => slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other) }⟩
        · rw [added, Std.bind_ok] at run
          exact goes lentBack run
      · rw [added, Std.bind_ok] at run
        exact goes lentBack run
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    cases named

/-- An `add_tcp` that answers a handle took a free row, and the handle names it. -/
theorem add_tcp_taken (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {h : sockets.TcpHandle}
    (ran : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, after)) :
    ∃ entries final old generation, TcpRowTaken tcp ss.tcp after.tcp h entries final old generation := by
  unfold sockets.SocketSet.add_tcp at ran
  obtain ⟨⟨_, ts⟩, add, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  unfold sockets.tcp.TcpSockets.add at add
  obtain ⟨rows, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, t, count⟩, loop, add⟩ := Library.bind_ok_inv add
  cases Library.ok_inj add
  obtain ⟨entries, final, slot, old, generation, row⟩ := walk entriesLaw _ rows _ _ _ _ loop h rfl
  cases row_u32_cast_back row.width
  exact ⟨entries, final, old, generation,
    { tag := row.tag, read := row.read, left := row.left, was := row.was, free := row.free, grown := row.grown
      now := row.now, others := row.others }⟩

/-- The handle `add_tcp` gives has a tag other than 0. -/
theorem add_tcp_tagged (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {h : sockets.TcpHandle}
    (ran : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, after)) : h.tag ≠ 0#u64 := by
  obtain ⟨_, _, _, _, taken⟩ := add_tcp_taken entriesLaw ran
  exact taken.tag

end StackEffect
