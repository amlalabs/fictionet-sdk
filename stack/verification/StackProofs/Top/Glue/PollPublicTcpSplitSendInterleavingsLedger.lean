import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsCalls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsCommit
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPolls
import StackProofs.Effect.Sockets.Close

/-! # Every history has a ledger, and what it says at `send_written` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {deviceMtu : U32}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A room cannot both stand and be over. -/
theorem TcpRoomOver.not_stands {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {table : TcpSocks}
    (over : TcpRoomOver tcp loan table) : ¬ TcpRoomStands tcp laws loan table := by
  intro stands
  obtain ⟨entry, selected, _, length, count⟩ := stands.entry
  have same : ∀ {slot' entry'}, TcpEntryAt tcp table loan.handle slot' entry' → entry' = entry := by
    intro slot' entry' other
    obtain rfl : slot' = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
    obtain ⟨_, one, at_⟩ := selected.read
    obtain ⟨_, two, at_'⟩ := other.read
    obtain rfl := Library.ok_inj (one.symm.trans two)
    exact Option.some.inj (at_'.symm.trans at_)
  cases over with
  | refused row => cases Library.ok_inj (row.symm.trans selected.selected)
  | noRoom other none =>
    obtain rfl := same other
    obtain ⟨_, _, _, _, _, run⟩ := stands.row
    have positive := run.nonempty
    rw [← length, none] at positive
    exact absurd positive (by decide)
  | pollEnded _ _ next => exact u64_next_ne _ (next.symm.trans stands.epoch)

/-- `close` knows the handle of a socket that is in the set. -/
theorem tcpSockets_close_known {table after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    (found : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (ran : sockets.tcp_calls.TcpSockets.close tcp table handle = ok (.Err .InvalidHandle, after)) : False := by
  cases StackEffect.close_to_run ran with
  | stale row => rw [found] at row; cases Library.ok_inj row

theorem tcpSockets_abort_refused {table after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {e}
    (found : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (ran : sockets.tcp_calls.TcpSockets.abort tcp table handle = ok (.Err e, after)) : False := by
  unfold sockets.tcp_calls.TcpSockets.abort at ran
  rw [found, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, reset⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases reset with
  | true =>
    simp only [↓reduceIte, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
    cases (Library.ok_pair_inj ran).1
  | false => cases (Library.ok_pair_inj ran).1

/-- `abort` refuses only a handle the lookup refuses, and then leaves the table. -/
theorem tcpSockets_abort_err_spec {table after : TcpSocks} {handle : sockets.TcpHandle} {e}
    (ran : sockets.tcp_calls.TcpSockets.abort tcp table handle = ok (.Err e, after)) :
    sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ∧ after = table := by
  have run := ran
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨r, found, run⟩ := Library.bind_ok_inv run
  cases r with
  | Ok slot => exact (tcpSockets_abort_refused found ran).elim
  | Err u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact ⟨found, ((Library.ok_pair_inj run).2).symm⟩

theorem permit_ipv4_bootstrap_tcp {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {handle : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    after.tcp = before.tcp := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => cases (Library.ok_pair_inj ran).2; rfl
  | Ok _ =>
    obtain ⟨⟨said, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases said with
    | Ok _ =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases (Library.ok_pair_inj ran).2
      rfl
    | Err _ => cases (Library.ok_pair_inj ran).2; rfl

theorem end_ipv4_bootstrap_tcp {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {handle : sockets.UdpHandle} {answer}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    after.tcp = before.tcp := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    rfl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨held, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases held with
    | none => cases (Library.ok_pair_inj ran).2; rfl
    | some _ =>
      obtain ⟨⟨_, unspecified⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      cases unspecified <;> (cases (Library.ok_pair_inj ran).2; rfl)

/-- A `send_room` that answered a room gave one that stands, with the caller's octets. -/
theorem NativeTcpRoomCall.gives (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut)
    {before after : State} (call : NativeTcpRoomCall driver tcp udp deviceMtu before after)
    {handle : sockets.TcpHandle} {written : Slice U8} (gave : call.gave handle = some written)
    (wf : TcpSendRingsWf laws before.sockets.tcp) :
    ∃ loan : TcpRoomLoan, loan.handle = handle ∧ loan.written = written ∧ loan.epoch = before.sockets.tcp.epoch ∧
      TcpRoomStands tcp laws loan after.sockets.tcp ∧
      ∀ old, old.handle = handle → TcpRoomStands tcp laws old before.sockets.tcp →
        loan = { old with written := written } ∧ written.length = old.written.length := by
  cases call with
  | splitSend call =>
    cases call with
    | room asked answer back octets ran length returned rest =>
      cases answer with
      | Err _ => cases gave
      | Ok first =>
        unfold NativeTcpRoomCall.gave at gave
        dsimp only at gave
        split at gave
        · rename_i same
          obtain rfl := Option.some.inj gave
          obtain rfl : asked = handle := by
            cases asked; cases handle; simp only at same; rw [same.1, same.2]
          have call : TcpSendRoomCall tcp before.sockets.tcp asked octets (.Ok first) after.sockets.tcp := by
            rw [returned]; exact .of_run entries ran
          obtain ⟨loan, named, written, count, stands, replaces⟩ := call.gives laws wf (length first rfl)
          exact ⟨loan, named, written, count, stands, replaces⟩
        · cases gave
    | written => cases gave
  | _ => cases gave

/-- Every public call that gives the handle no new room keeps the room that stands or
ends it, and it ends it only in the ways `Ends` names. -/
theorem NativeTcpRoomCall.keeps_or_ends (laws : TcpStorageLaws TcpMem)
    (entries : SliceLawful EntriesRef EntriesMut) {before after : State}
    (call : NativeTcpRoomCall driver tcp udp deviceMtu before after) {loan : TcpRoomLoan}
    (none : call.gave loan.handle = none) (stands : TcpRoomStands tcp laws loan before.sockets.tcp) :
    TcpRoomStands tcp laws loan after.sockets.tcp ∨
      (call.Ends loan.handle ∧ TcpRoomOver tcp loan after.sockets.tcp) := by
  have keep : TcpSlotFrame tcp loan.slot before.sockets.tcp after.sockets.tcp →
      TcpRoomStands tcp laws loan after.sockets.tcp ∨
        (call.Ends loan.handle ∧ TcpRoomOver tcp loan after.sockets.tcp) := fun frame => .inl (stands.of_frame frame)
  have still : after.sockets.tcp = before.sockets.tcp → TcpRoomStands tcp laws loan after.sockets.tcp ∨
      (call.Ends loan.handle ∧ TcpRoomOver tcp loan after.sockets.tcp) := fun same => .inl (by rw [same]; exact stands)
  cases call with
  | tcpRead _ => exact .inl stands
  | setAddressing _ _ _ sockEq => exact still (by rw [sockEq])
  | readWake call => exact still (by rw [call.observe.2])
  | readTcpReport call =>
    cases call with
    | icmpError handle answer ran _ => exact keep (TcpIcmpErrorRead.of_run entries ran).frame
    | abandoned handle answer ran _ => exact keep (TcpAbandonedRead.of_run entries ran).frame
  | bind _ _ _ _ tcpEq _ _ => exact still tcpEq
  | maintenance _ ran _ =>
    obtain ⟨_, _, _, _, _, _, clocked⟩ := public_maintenance_iff.mp ran
    exact keep (by rw [clocked]; exact .of_host (.refl _ _) rfl rfl id id)
  | pollEgress _ _ ran => exact .inr ⟨.egressPolled, stands.over_by_poll_egress entries ran⟩
  | pollIngress _ _ ran =>
    rcases stands.after_poll_ingress_single entries ran with ⟨_, kept⟩ | ⟨frame, over⟩
    · exact .inl kept
    · exact .inr ⟨.ingressPolled frame, over⟩
  | splitSend call =>
    cases call with
    | written handle count answer ran rest =>
      have call := TcpSendWrittenCall.of_run entries ran
      by_cases own : handle = loan.handle
      · subst own
        exact .inr ⟨.committed, call.over⟩
      · exact keep (call.other laws (stands.other own))
    | room asked answer back octets ran length returned rest =>
      have call : TcpSendRoomCall tcp before.sockets.tcp asked octets answer after.sockets.tcp := by
        rw [returned]; exact .of_run entries ran
      by_cases own : asked = loan.handle
      · subst own
        cases answer with
        | Ok _ => simp [NativeTcpRoomCall.gave] at none
        | Err _ => exact (stands.room_not_refused call).elim
      · exact keep (call.other laws (stands.other own))
  | mixed call =>
    cases call with
    | configure _ _ _ _ sockEq => exact still (by rw [sockEq])
    | poll _ _ ran => exact .inr ⟨.polled, stands.over_by_poll entries ran⟩
    | add_tcp res ran _ _ =>
      unfold sockets.SocketSet.add_tcp at ran
      obtain ⟨⟨_, _⟩, added, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj ran
      obtain ⟨_, selected, _⟩ := stands.entry
      rcases tcpSockets_add_keeps_or_names entries selected.slot_eq added with kept | ⟨named, rfl, row, over⟩
      · exact keep (by rw [← same]; exact kept)
      · exact .inr ⟨.reused row, by rw [← same]; exact over⟩
    | listen h ep res ts ran _ _ sockEq =>
      by_cases own : h = loan.handle
      · subst own
        exact keep (by rw [sockEq]; exact (stands.listen_refused ran).2)
      · exact keep (by rw [sockEq]; exact tcpSockets_listen_other laws entries (stands.other own) ran)
    | connect h _ _ _ ts _ _ ran _ _ sockEq =>
      by_cases own : h = loan.handle
      · subst own
        exact still (by rw [sockEq]; exact (stands.connect_refused ran).2)
      · exact keep (by rw [sockEq]; exact tcpSockets_connect_other laws entries (stands.other own) ran)
    | set_options _ _ _ _ ran _ _ sockEq =>
      exact keep (by rw [sockEq]; exact tcpSockets_set_options_frame laws entries loan.slot ran)
    | send_inplace h first payload back res ts some_ fits room written sent _ _ sockEq =>
      have second := TcpSendWrittenCall.of_run entries written
      by_cases own : h = loan.handle
      · subst own
        exact .inr ⟨.adjacent, by rw [sockEq]; exact second.over⟩
      · have one : TcpSlotFrame tcp loan.slot before.sockets.tcp _ :=
          (TcpSendRoomCall.of_run entries (written := TcpProtoSpec.HostCalls.writtenOver first payload.val) room).other
            laws (stands.other own)
        have middle := stands.of_frame one
        exact keep (by rw [sockEq]; exact one.trans (second.other laws (middle.other own)))
    | consume _ _ _ _ ran _ _ sockEq =>
      exact keep (by rw [sockEq]; exact tcpSockets_consume_frame laws loan.slot ran)
    | send_slice h _ _ _ _ ran _ _ sockEq =>
      by_cases own : h = loan.handle
      · subst own
        exact .inr ⟨.copied, by rw [sockEq]; exact tcpSockets_send_slice_over entries stands.given ran⟩
      · exact keep (by rw [sockEq]; exact tcpSockets_send_slice_other laws entries (stands.other own) ran)
    | recv_slice _ _ _ _ _ _ ran _ _ sockEq =>
      exact keep (by rw [sockEq]; exact tcpSockets_recv_slice_frame laws loan.slot ran)
    | close h res _ ran _ _ sockEq =>
      by_cases own : h = loan.handle
      · subst own
        cases res with
        | Ok _ => exact .inr ⟨.closed, by rw [sockEq]; exact tcpSockets_close_over entries (by simp) ran⟩
        | Err refused =>
          cases refused with
          | InvalidHandle => exact (tcpSockets_close_known stands.found ran).elim
          | InvalidState => exact .inr ⟨.closedGone, by rw [sockEq]; exact tcpSockets_close_over entries (by simp) ran⟩
      · exact keep (by rw [sockEq]; exact tcpSockets_close_other laws entries (stands.other own) ran)
    | abort h res _ ran _ _ sockEq =>
      by_cases own : h = loan.handle
      · subst own
        cases res with
        | Ok _ => exact .inr ⟨.aborted, by rw [sockEq]; exact tcpSockets_abort_over entries ran⟩
        | Err _ => exact keep (by rw [sockEq]; exact (tcpSockets_abort_refused stands.found ran).elim)
      · exact keep (by rw [sockEq]; exact tcpSockets_abort_other laws entries (stands.other own) ran)
    | remove_tcp h res ran _ _ =>
      rcases socketSet_remove_tcp_keeps_or_ends laws entries stands ran with kept | ⟨rfl, rfl, over⟩
      · exact keep kept
      · exact .inr ⟨.removed, over⟩
    | release_tcp h res ran _ _ =>
      rcases socketSet_release_tcp_keeps_or_ends laws entries stands ran with kept | ⟨rfl, rfl, over⟩
      · exact keep kept
      · exact .inr ⟨.released, over⟩
    | add_udp _ ran _ _ =>
      unfold sockets.SocketSet.add_udp at ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      exact still (by rw [← (Library.ok_pair_inj ran).2])
    | udp_facade_stutter _ tcpEq _ _ _ _ => exact still tcpEq
    | permit_ipv4_bootstrap _ _ ran _ _ => exact still (permit_ipv4_bootstrap_tcp ran)
    | end_ipv4_bootstrap _ _ _ ran _ _ => exact still (end_ipv4_bootstrap_tcp ran)
    | udp_bind _ _ _ _ _ _ _ _ _ _ tcpEq _ _ _ _ => exact still tcpEq
    | udp_layer_call _ _ _ _ _ _ tcpEq _ _ _ _ => exact still tcpEq

/-- Every history of public calls has a ledger for every handle. -/
theorem tcp_room_ledger (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut)
    {handle : sockets.TcpHandle} {before after : State}
    (calls : NativeTcpRoomCalls driver tcp udp deviceMtu before after)
    (wf : calls.GivesFrom handle (fun state => TcpSendRingsWf laws state.sockets.tcp)) {room : Option TcpRoomLoan}
    (start : ∀ loan, room = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan before.sockets.tcp) :
    ∃ last, TcpRoomLedger laws handle room calls last ∧
      ∀ loan, last = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan after.sockets.tcp := by
  induction calls generalizing room with
  | nil state => exact ⟨room, .nil, start⟩
  | @cons before middle after call rest ih =>
    obtain ⟨here, later⟩ := wf
    cases gave : call.gave handle with
    | some written =>
      obtain ⟨loan, named, octets, count, stands, replaces⟩ := call.gives laws entries gave (here (by rw [gave]; simp))
      obtain ⟨last, ledger, kept⟩ := ih later (room := some loan) (by rintro _ ⟨rfl⟩; exact ⟨named, stands⟩)
      refine ⟨last, .gave named (by rw [gave, octets]) count stands (fun old same => ?_) ledger, kept⟩
      obtain ⟨owner, stood⟩ := start old same
      rw [octets]
      exact replaces old owner stood
    | none =>
      cases room with
      | none =>
        obtain ⟨last, ledger, kept⟩ := ih later (room := none) (by simp)
        exact ⟨last, .none gave ledger, kept⟩
      | some loan =>
        obtain ⟨named, stood⟩ := start loan rfl
        subst named
        rcases call.keeps_or_ends laws entries gave stood with stands | ⟨ends, over⟩
        · obtain ⟨last, ledger, kept⟩ := ih later (room := some loan) (by rintro _ ⟨rfl⟩; exact ⟨rfl, stands⟩)
          exact ⟨last, .kept gave stands ledger, kept⟩
        · obtain ⟨last, ledger, kept⟩ := ih later (room := none) (by simp)
          exact ⟨last, .ended ends over ledger, kept⟩

theorem TcpRoomLedger.stands {laws : TcpStorageLaws TcpMem} {handle : sockets.TcpHandle} {before after : State}
    {calls : NativeTcpRoomCalls driver tcp udp deviceMtu before after} {room last : Option TcpRoomLoan}
    (ledger : TcpRoomLedger laws handle room calls last)
    (start : ∀ loan, room = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan before.sockets.tcp) :
    ∀ loan, last = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan after.sockets.tcp := by
  induction ledger with
  | nil => exact start
  | none _ _ ih => exact ih (by simp)
  | gave named _ _ stands _ _ ih => exact ih (by rintro _ ⟨rfl⟩; exact ⟨named, stands⟩)
  | kept _ stands _ ih => exact ih (by rintro loan ⟨rfl⟩; exact ⟨(start _ rfl).1, stands⟩)
  | ended _ _ _ ih => exact ih (by simp)

/-- A positive `send_written` taken after a history. The connection holds what it held,
then the octets that lie in the free room now. They are the caller's own when the ledger
ends with a room, and then they are the first ones left in that room. When the ledger ends
with none, this says nothing about whose they are, also where the poll count came round to
that of an old room. -/
theorem TcpRoomLedger.commit {laws : TcpStorageLaws TcpMem} (entries : SliceLawful EntriesRef EntriesMut)
    {handle : sockets.TcpHandle} {before after : State}
    {calls : NativeTcpRoomCalls driver tcp udp deviceMtu before after} {room last : Option TcpRoomLoan}
    (ledger : TcpRoomLedger laws handle room calls last)
    (start : ∀ loan, room = some loan → loan.handle = handle ∧ TcpRoomStands tcp laws loan before.sockets.tcp)
    (wf : TcpSendRingsWf laws after.sockets.tcp) {count : Usize} (positive : count ≠ 0#usize) {table : TcpSocks}
    (ran : sockets.tcp_data.TcpSockets.send_written tcp after.sockets.tcp handle count = ok (.Ok (), table)) :
    ∃ slot conn conn', slot.val = handle.row.val ∧
      (TcpRows).row after.sockets.tcp.host.rows slot = ok (some conn) ∧
      (TcpRows).row table.host.rows slot = ok (some conn') ∧
      ringBytes (bufLaw laws) conn'.send_buffer =
        ringBytes (bufLaw laws) conn.send_buffer ++ tcpTail (bufLaw laws) conn.send_buffer count.val ∧
      ∀ loan, last = some loan → count.val ≤ loan.written.length ∧
        tcpTail (bufLaw laws) conn.send_buffer count.val = loan.written.val.take count.val := by
  have stands := ledger.stands start
  have call := TcpSendWrittenCall.of_run entries ran
  obtain ⟨slot, entry, conn, conn', selected, read, now, _, counted⟩ := call.accepted laws wf positive
  refine ⟨slot, conn, conn', selected.row, read, now, counted.accepted, fun loan same => ?_⟩
  obtain ⟨rfl, stood⟩ := stands loan same
  obtain ⟨entry', selected', _, length, _⟩ := stood.entry
  obtain ⟨conn'', read', _, _, _, run⟩ := stood.row
  obtain rfl : slot = loan.slot := UScalar.eq_of_val_eq (selected.row.trans selected'.row.symm)
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  obtain ⟨_, fits, _⟩ := (tcpSockets_send_written_taken_iff laws entries wf selected' positive).mp ⟨_, ran⟩
  rw [length] at fits
  exact ⟨fits, run.tail fits⟩

end StackGlue.Poll
