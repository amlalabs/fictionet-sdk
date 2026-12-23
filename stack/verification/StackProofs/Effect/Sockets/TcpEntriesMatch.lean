import CoreProofs.Lemmas.Loop.Admissible
import StorageLaws
import StackProofs.Effect.Sockets.TcpRows
import FictionetStack
import Library

/-! `TcpSockets.entries_match`, the check and reset of a new socket set's entries, when it takes them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The reset of a new socket set leaves every entry empty. -/
private theorem entries_reset {rows : Usize} : ∀ (before : Slice sockets.TcpEntry) (at_ : Usize) after,
    sockets.tcp.TcpSockets.entries_match_loop rows before at_ = ok after → before.length = rows.val →
    (∀ i entry, i < at_.val → before.val[i]? = some entry → entry = sockets.TcpEntry.EMPTY) →
    after.length = rows.val ∧ ∀ (i : Nat) (entry : sockets.TcpEntry), after.val[i]? = some entry →
      entry = sockets.TcpEntry.EMPTY := by
  apply sockets.tcp.TcpSockets.entries_match_loop.fixpoint_induct rows
    (motive := fun f => ∀ before at_ after, f before at_ = ok after → before.length = rows.val →
      (∀ i entry, i < at_.val → before.val[i]? = some entry → entry = sockets.TcpEntry.EMPTY) →
      after.length = rows.val ∧ ∀ (i : Nat) (entry : sockets.TcpEntry), after.val[i]? = some entry →
        entry = sockets.TcpEntry.EMPTY)
  · exact Loop.answers_admissible2 _
  · intro loop ih before at_ after run count reset
    dsimp only at run
    split at run
    · rename_i inside
      obtain ⟨_, write, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      have within : at_.val < before.length := by rw [count]; exact inside
      obtain ⟨_, actual, replace⟩ := Library.ok_of_spec
        (Slice.update_spec before at_ sockets.TcpEntry.EMPTY within)
      obtain rfl := Library.ok_inj (actual.symm.trans write)
      have step : next.val = at_.val + 1 := Library.add_val advance
      refine ih _ next after run (by simpa [Slice.length, replace] using count) fun i entry less read => ?_
      rw [replace, Slice.set_val_eq, List.getElem?_set] at read
      split at read
      · exact (Option.some.inj read).symm
      · exact reset i entry (by omega) read
    · rename_i outside
      cases Library.ok_inj run
      refine ⟨count, fun i entry read => reset i entry ?_ read⟩
      have less : i < before.val.length := (List.getElem?_eq_some_iff.mp read).1
      have : before.val.length = rows.val := count
      have : ¬ at_.val < rows.val := outside
      omega

/-- A table it takes has as many entries as the TCP layer has rows, and each is reset. The host stays. -/
theorem tcpSockets_entries_match_true (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {before after : TcpSocks}
    (took : sockets.tcp.TcpSockets.entries_match tcp before = ok (true, after)) :
    ∃ entries rows, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok entries ∧
      sockets.tcp.TcpSockets.rows tcp after = ok rows ∧ entries.length = rows.val ∧
      ∀ (i : Nat) (entry : sockets.TcpEntry), entries.val[i]? = some entry → entry = sockets.TcpEntry.EMPTY := by
  unfold sockets.tcp.TcpSockets.entries_match at took
  obtain ⟨count, counted, took⟩ := Library.bind_ok_inv took
  obtain ⟨⟨entries, back⟩, lent, took⟩ := Library.bind_ok_inv took
  obtain ⟨actual, restore, _, native, readBack⟩ := entriesLaw before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
  change (if (actual.len != count) = true then _ else _) = ok (true, after) at took
  split at took
  · cases (Library.ok_pair_inj took).1
  · rename_i matched
    have length : actual.length = count.val := by
      have same : actual.len = count := by simpa only [bne_iff_ne, ne_eq, not_not] using matched
      rw [← same]; rfl
    obtain ⟨fresh, loop, took⟩ := Library.bind_ok_inv took
    cases (Library.ok_pair_inj took).2
    obtain ⟨size, empty⟩ := entries_reset _ _ _ loop length fun i _ less => absurd less (Nat.not_lt_zero i)
    refine ⟨fresh, count, readBack fresh (size.trans length.symm), ?_, size, empty⟩
    rw [tcpSockets_rows_eq] at counted ⊢
    exact counted

end StackEffect
