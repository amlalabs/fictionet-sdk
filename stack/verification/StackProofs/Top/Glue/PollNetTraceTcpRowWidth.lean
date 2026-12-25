import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollReturnsTcpTable
import TcpLayer.Top.Calls.NewAllRows
import TcpLayer.Top.Join.RowsEnough

/-! # Every TCP entry of a network has a row of the layer, and fits a handle

A new socket set has an entry for each row of the TCP layer, no call changes the number of entries, and the layer
never has fewer rows than it started with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The table has `size` entries. -/
def TcpEntriesSized (tcp : sockets.TcpMemory TM TE B G C O) (size : Nat) (table : TcpSocks) : Prop :=
  ∀ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries → entries.length = size

variable (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entriesLaw

theorem tcpEntriesSized_frame (size : Nat) : TcpSettingsFrame tcp (TcpEntriesSized tcp size) where
  same sized kept := by unfold TcpEntriesSized; rw [kept.entries]; exact sized
  forgot rooms sized final read := by
    obtain ⟨_, _, was, now, length, _⟩ := rooms.read entriesLaw
    cases Library.ok_inj (now.symm.trans read)
    exact length.trans (sized _ was)
  written {before entries back slot next} sized lent _ := by
    intro final read
    obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
    cases Library.ok_inj ((readBack _ (by simp [Slice.length])).symm.trans read)
    exact (show _ = actual.length by simp [Slice.length]).trans (sized _ readBefore)

theorem tcpEntriesSized_set (size : Nat) : TcpSettingsSet tcp (TcpEntriesSized tcp size) := by
  intro before after handle options answer run sized final read
  obtain ⟨entries, _, readBefore, _⟩ := entriesLaw before.entries
  obtain ⟨_, readAfter, length, _⟩ := (tcp_set_options_kept entriesLaw run).kept.tags entries readBefore
  cases Library.ok_inj (readAfter.symm.trans read)
  exact length.trans (sized _ readBefore)

omit entriesLaw

variable {p : PublicProfile} {initial final : p.State}

/-- No public call changes the number of entries. -/
theorem PublicCall.tcpEntriesSized (call : PublicCall p initial final) {size : Nat}
    (sized : TcpEntriesSized p.tcp size initial.sockets.tcp) : TcpEntriesSized p.tcp size final.sockets.tcp :=
  (tcpEntriesSized_frame p.storage.tcpEntries size).step (tcpEntriesSized_set p.storage.tcpEntries size)
    call.socket_step sized

theorem PublicTrace.tcpEntriesSized (calls : PublicTrace p initial final) {size : Nat}
    (sized : TcpEntriesSized p.tcp size initial.sockets.tcp) : TcpEntriesSized p.tcp size final.sockets.tcp := by
  induction calls with
  | nil => exact sized
  | cons call _ ih => exact ih (call.tcpEntriesSized sized)

theorem public_net_tcp_entries_fit (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    {entries : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref final.sockets.tcp.entries = ok entries) :
    entries.length < 2 ^ 32 ∧ ∃ rows,
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        final.sockets.tcp.host.rows = ok rows ∧ entries.length ≤ rows.val := by
  obtain ⟨n, counted, again⟩ := TcpTop.new_all_rows p.storage.tcpLayer start.tcpNew start.installed
  obtain ⟨_, _, table, _, rows, top, _, _, made, _, took, _, rowsRead, width, _, _, _, _, _, sockets⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  have host : initial.sockets.tcp.host = start.tcpHost := (socket_set_new_fields start.socketsNew).tcpHostEq
  obtain ⟨fresh, count, readFresh, countRead, size, _⟩ :=
    StackEffect.tcpSockets_entries_match_true p.storage.tcpEntries took
  obtain rfl : rows = count := Library.ok_inj (rowsRead.symm.trans countRead)
  have sized : TcpEntriesSized p.tcp rows.val initial.sockets.tcp := by
    intro entries read
    rw [sockets] at read
    cases Library.ok_inj (readFresh.symm.trans read)
    exact size
  obtain rfl : rows = n := by
    rw [StackEffect.tcpSockets_rows_eq] at countRead
    rw [sockets] at host
    rw [← host] at counted
    exact Library.ok_inj (countRead.symm.trans counted)
  have length := calls.tcpEntriesSized sized entries read
  -- The same network, made with a configuration that asks for every row it has.
  let whole : PublicNetStart p initial := { start with tcpCfg := { start.tcpCfg with connections := rows }, tcpNew := again }
  obtain ⟨first, last, _, _, _, model, _, replay, reached, _⟩ := public_net_trace_correspondence p whole calls
  obtain ⟨_, _, live⟩ := reached.tcpLive
  obtain ⟨m, now, enough⟩ := TcpLayerTopJoin.rows_enough live
  rw [replay.follows.base, model.tcpCfg] at enough
  refine ⟨?_, m, now, by rw [length]; exact enough⟩
  rw [length, ← row_u32_cast width, U32.cast_Usize_val_eq]
  exact top.hBounds

#print axioms public_net_tcp_entries_fit

end StackGlue.Poll
