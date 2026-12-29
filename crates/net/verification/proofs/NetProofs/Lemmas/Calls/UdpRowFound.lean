import NetProofs.Lemmas.Calls.UdpRowHeld

/-! # A free UDP row is found by the next add

`add_udp` answers `Full` only when no row is free with a generation left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- An add that answers `Full` passed no free row with a generation left. -/
private theorem scan_full {p : PublicProfile} {capacity start : Usize} {before after : p.UdpTable} {answer}
    (walk : UdpAddScan p.udp capacity before start answer after)
    (table : UdpSocketOccupiedTable p.udp before capacity) :
    answer = .Err () → ∀ (entries : Slice sockets.UdpEntry) (slot : Usize) e row,
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries →
      entries[slot]? = some e → e.state = .Free → e.generation < core.num.U32.MAX → start.val ≤ slot.val →
      sockets.row_u32 slot = ok (some row) → False := by
  -- A free row looked at before its turn is as it was.
  have stays : ∀ {was now : Option sockets.UdpEntry} {e : sockets.UdpEntry}, was = some e → e.state = .Free →
      (now = was ∨ ∃ e : sockets.UdpEntry, was = some e ∧ e.state = .Leaving ∧ now = some { e with state := .Free }) →
      now = some e := by
    rintro was now e rfl free (rfl | ⟨_, eq, leaving, _⟩)
    · rfl
    · cases eq; rw [free] at leaving; cases leaving
  induction walk with
  | @end_ state at_ finished =>
    intro _ entries slot e row read here _ _ from_ _
    obtain ⟨_, read', length, _, _⟩ := table.backing
    cases Library.ok_inj (read.symm.trans read')
    have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm.trans here)).1
    rw [← Slice.length, length] at bound
    exact finished (show at_.val < capacity.val by omega)
  | @passed before mid next after at_ nextIndex answer inside advance reclaim readMid fields _ ih =>
    intro full entries slot e row read here free left from_ width
    obtain ⟨midTable, _, midEntries, beforeRead, midRead, step⟩ := reclaimed table inside reclaim
    cases Library.ok_inj (read.symm.trans beforeRead)
    obtain ⟨_, passedEntry, midRead', at_here, busy, nextRead⟩ := readMid
    cases Library.ok_inj (midRead.symm.trans midRead')
    have still := stays here free (step.rows slot)
    have advanced : nextIndex.val = at_.val + 1 := Library.add_val advance
    by_cases same : slot = at_
    · subst slot
      rw [still] at at_here; cases at_here
      exact busy.elim (· free) (· left)
    · have apart : slot.val ≠ at_.val := fun h => same (UScalar.eq_of_val_eq h)
      exact ih (passed_table midTable midRead nextRead fields) full midEntries slot e row nextRead still free left
        (by omega) width
  | @unrepresentable before mid next after at_ nextIndex answer generation tag inside advance reclaim narrow mint _ ih =>
    intro full entries slot e row read here free left from_ width
    cases Library.ok_inj ((row_u32_narrow narrow from_).symm.trans width)
  | returned => nofun

/-- With a free row whose generation is not the last, `add_udp` does not answer `Full`. -/
theorem add_udp_finds {p : PublicProfile} {capacity : Usize} {ss next : p.Sockets} {answer}
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp ss = ok (answer, next)) {entries : Slice sockets.UdpEntry} {r : U32}
    {e : sockets.UdpEntry}
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok entries)
    (here : entries[UScalar.cast .Usize r]? = some e) (free : e.state = .Free)
    (left : e.generation < core.num.U32.MAX) : answer ≠ .Err () := by
  intro full
  obtain ⟨_, did, _, _⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer.rows p.storage.udpEntries p.storage.udpGrow table ran
  obtain ⟨_, width⟩ := row_u32_of_cast r
  cases did with
  | full scan => exact scan_full scan table full entries _ e _ read here free left (Nat.zero_le _) width
  | free | made => cases full

end NetCalls
