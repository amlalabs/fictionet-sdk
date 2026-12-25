import StackProofs.Acceptance.Reads
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpStatus
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup

/-! # The whole-stack statement, `CallShows.reads`: the options of a socket

Two arms of `ReadsTrue`: `tcpOptions` and `udpOptions`, each with its refusal. The options read are the
ones the ledger has for a socket the program holds, and the read is refused exactly for a handle it
does not hold. From `ProgramOf` at the state of the call, and for TCP that the settings of every entry
fit a duration (`PublicTcpTableKept`, kept by Glue over every call).

Two arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

private theorem row_val (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  have bound : x.val < 2 ^ 32 := x.hBounds
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalarTy.numBits, h]; omega
  | inr h => simp [UScalarTy.numBits, h]; omega

private theorem far_read {ms : U64} {span : Option time.Duration}
    (read : TcpSpanRead sockets.tcp.FAR ms span) : millisOf span = ms.val := by
  rcases read with ⟨rfl, rfl⟩ | ⟨d, -, rfl, micros⟩
  · simp [millisOf, sockets.tcp.FAR]; simp [U64.max, U64.rMax, U64.numBits]
  · simp [millisOf, micros]

private theorem zero_read {ms : U64} {span : Option time.Duration}
    (read : TcpSpanRead 0#u64 ms span) : span.elim 0 (·.micros.val / 1000) = ms.val := by
  rcases read with ⟨rfl, rfl⟩ | ⟨d, -, rfl, micros⟩
  · rfl
  · simp [micros]

/-- The user timeout read is the one asked for, in whole milliseconds. -/
private theorem timeout_read {us : U64} {asked span : Option time.Duration}
    (kept : us.val = asked.elim U64.max (fun d => min d.micros.val (U64.max - 1)))
    (read : TcpTimeoutRead us span) : millisOf span = millisOf asked := by
  have never : sockets.tcp.FAR.val = U64.max := by simp [sockets.tcp.FAR]; simp [U64.max, U64.rMax, U64.numBits]
  cases asked with
  | none =>
    rcases read with ⟨-, rfl⟩ | ⟨_, some_, -⟩
    · rfl
    · exact absurd (UScalar.eq_of_val_eq (kept.trans never.symm)) some_
  | some d =>
    have most : d.micros.val ≤ U64.max := by scalar_tac
    simp only [Option.elim_some] at kept
    rw [U64.max_eq] at kept never most
    rcases read with ⟨rfl, -⟩ | ⟨_, -, rfl, micros⟩
    · omega
    · simp only [millisOf, micros]
      omega

/-- `options` of a TCP socket answers the options the program set, and refuses a handle it does not hold. -/
theorem readsTrue_tcpOptions (program : ProgramOf o s before g r) (table : PublicTcpTableKept p before.sockets.tcp)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle}
    (ran : sockets.tcp.TcpSockets.options p.tcp before.sockets.tcp handle = ok answer) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.tcpOptions handle answer) := by
  have seen := TcpOptionsObserved.of_run p.storage.tcpEntries
    (fun slot entry at_ => by obtain ⟨es, read, here⟩ := at_.entryAt; exact table.fit read here) ran
  cases seen with
  | stale refused =>
    intro held
    obtain ⟨e, -, ⟨es, read, here⟩, tag⟩ := (program.tcps handle).mp held
    obtain ⟨entries, read', other⟩ := tcpSockets_row_of_err_iff.mp refused
    cases Library.ok_inj (read.symm.trans read')
    refine other e ?_ tag
    show es.val[(UScalar.cast .Usize handle.row : Usize).val]? = some e
    rw [row_val]; exact here
  | settings slot entry options at_ read =>
    obtain ⟨es, entries, here⟩ := at_.entryAt
    have named : TcpNamed before.sockets handle entry := ⟨minted, ⟨es, entries, by rw [← at_.place]; exact here⟩, at_.tag⟩
    have kept := (program.tcp handle entry named).options
    exact ⟨(program.tcps handle).mpr ⟨entry, named⟩,
      { timeout := timeout_read kept.userTimeout read.timeout
        keepAlive := (far_read read.keep_alive).trans kept.keepAlive
        ackDelay := (zero_read read.ack_delay).trans kept.ackDelay
        nagle := read.nagle.trans kept.nagle
        hopLimit := read.hop_limit.trans kept.hopLimit
        tos := read.tos.trans kept.tos
        congestion := read.congestion_control.trans kept.algorithm
        timestamps := read.timestamps.trans kept.timestamps }⟩

/-- A handle that names an entry is not refused by the lookup. -/
theorem udp_named_not_refused {table : p.UdpTable} {handle : sockets.UdpHandle} {es : Slice sockets.UdpEntry}
    {e : sockets.UdpEntry} (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es)
    (here : es.val[handle.row.val]? = some e) (tag : e.tag = handle.tag)
    (refused : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Err ())) : False := by
  obtain ⟨entries, read', found⟩ := udpSockets_lookup p.storage.udpEntries table handle
  cases Library.ok_inj (read.symm.trans read')
  rcases found with ⟨-, other⟩ | ⟨slot, entry, selected, -⟩
  · exact other e here tag
  · cases Library.ok_inj (refused.symm.trans selected)

/-- The row the lookup selects is the handle's. -/
private theorem udp_selected_place {table : p.UdpTable} {handle : sockets.UdpHandle} {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot)) : slot.val = handle.row.val := by
  obtain ⟨entries, -, found⟩ := udpSockets_lookup p.storage.udpEntries table handle
  rcases found with ⟨refused, -⟩ | ⟨slot', entry, selected', place, -⟩
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (selected'.symm.trans selected); exact place

/-- `options` of a UDP socket answers the options the program set, and refuses a handle it does not hold. -/
theorem readsTrue_udpOptions (program : ProgramOf o s before g r)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64)
    {answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.options p.udp before.sockets.udp handle = ok answer) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.udpOptions handle answer) := by
  have seen := UdpOptionsObserved.of_run p.storage.udpEntries ran
  cases seen with
  | stale refused =>
    intro held
    obtain ⟨e, -, ⟨es, read, here⟩, tag⟩ := (program.udps handle).mp held
    exact udp_named_not_refused read here tag refused
  | settings slot entries entry selected read here tag =>
    have named : UdpNamed before.sockets handle entry :=
      ⟨minted, ⟨entries, read, by rw [← udp_selected_place selected]; exact here⟩, tag⟩
    exact ⟨(program.udps handle).mpr ⟨entry, named⟩, (program.udp handle entry named).options.symm⟩

#print axioms readsTrue_tcpOptions
#print axioms readsTrue_udpOptions

end StackAccept
