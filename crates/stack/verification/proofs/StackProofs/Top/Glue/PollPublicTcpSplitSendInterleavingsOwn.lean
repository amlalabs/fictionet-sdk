import TcpLayer.Top.Calls.EmptyRing
import TcpLayer.Top.Calls.RowReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsReturns

/-! # Calls on the room's own handle that do not end it

While a room stands the connection takes data, so a listen or a connect on its handle is
refused before anything is written to the row. A second `send_room` is never refused, and
gives the same run again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem TcpRoomStands.found {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {table : TcpSocks}
    (stands : TcpRoomStands tcp laws loan table) :
    sockets.tcp.TcpSockets.row_of tcp table loan.handle = ok (.Ok loan.slot) :=
  let ⟨_, selected, _⟩ := stands.entry
  selected.selected

theorem tcpRowState_sending {laws : TcpStorageLaws TcpMem} {host : Tcp TM B G C O} {slot : Usize}
    {row : conn.Conn B G} (read : (TcpRows).row host.rows slot = ok (some row))
    (sending : TcpTop.TakesSend (bufLaw laws) row) :
    ∃ state, stream.Tcp.row_state TcpMem host slot = ok (some state) ∧
      (state = .SynSent ∨ state = .SynReceived ∨ state = .Established ∨ state = .CloseWait) := by
  rw [TcpTop.row_state_some read]
  rcases sending.state with state | state | state | state <;> rw [state] <;> exact ⟨_, rfl, by simp⟩

/-- A room stands only where the buffer has free octets. -/
theorem TcpRoomRun.free {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful bR bM} {loan : TcpRoomLoan} {r : ring.Ring B} (run : TcpRoomRun law loan r) :
    r.len.val < (law.view r.storage).length := by
  have positive := run.nonempty
  rw [run.whole] at positive
  unfold tcpFirstRun at positive
  omega

theorem TcpRoomStands.listen_refused {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan}
    {table after : TcpSocks} {endpoint} {answer} (stands : TcpRoomStands tcp laws loan table)
    (ran : sockets.tcp_calls.TcpSockets.listen tcp table loan.handle endpoint = ok (answer, after)) :
    (∃ e, answer = .Err e) ∧ TcpSlotFrame tcp loan.slot table after := by
  obtain ⟨conn, read, _, _, sending, run⟩ := stands.row
  unfold sockets.tcp_calls.TcpSockets.listen at ran
  rw [stands.found, Std.bind_ok] at ran
  dsimp only at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨_, rfl⟩, .refl _ _⟩
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨said, opened⟩, open_, ran⟩ := Library.bind_ok_inv ran
    unfold sockets.tcp_calls.TcpSockets.open_passive at open_
    obtain ⟨⟨_, host⟩, called, open_⟩ := Library.bind_ok_inv open_
    obtain ⟨rfl, rows⟩ := tcpHostCall_openPassive_sending read sending
      (Nat.zero_le _ |>.trans_lt run.free) called
    unfold sockets.tcp_calls.TcpSockets.open_refused at open_
    simp only [uncurry_apply_pair, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at open_
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj open_
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨said, last⟩, again, ran⟩ := Library.bind_ok_inv ran
    have kept : TcpSlotFrame tcp loan.slot table { table with host := host } :=
      .of_host (.of_rows rows) rfl rfl id id
    obtain ⟨_, state, opened⟩ := tcpRowState_sending (host := host) (by rw [rows]; exact read) sending
    unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at again
    have refused : said = .Err .InvalidState ∧ last = { table with host := host } := by
      rcases opened with rfl | rfl | rfl | rfl <;>
      · simp only [state, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at again
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj again
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := refused
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨_, refusal, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, same, refusal⟩ := Library.bind_ok_inv refusal
    obtain rfl := Library.ok_inj same
    obtain rfl := Library.ok_inj refusal
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨_, rfl⟩, kept⟩

theorem TcpRoomStands.connect_refused {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan}
    {table after : TcpSocks} {i i' : ifaceOn! lm im} {remote} {endpoint} {answer}
    (stands : TcpRoomStands tcp laws loan table)
    (ran : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem table loan.handle i remote endpoint =
      ok (answer, after, i')) : answer = .Err .InvalidState ∧ after = table := by
  obtain ⟨conn, read, _, _, sending, _⟩ := stands.row
  unfold sockets.tcp_calls.TcpSockets.connect sockets.tcp.TcpSockets.state_at at ran
  rw [stands.found, Std.bind_ok] at ran
  dsimp only at ran
  obtain ⟨_, state, opened⟩ := tcpRowState_sending read sending
  rcases opened with rfl | rfl | rfl | rfl <;>
  · simp only [state, Std.bind_ok, sockets.tcp.state_of, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, same⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, (Prod.mk.inj same).1.symm⟩

/-- The loan's octets are the ones that lie past the held ones. -/
theorem TcpRoomRun.tail {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful bR bM} {loan : TcpRoomLoan} {r : ring.Ring B} (run : TcpRoomRun law loan r)
    {count : Nat} (fits : count ≤ loan.written.length) : tcpTail law r count = loan.written.val.take count := by
  have free := run.free
  have room : 0 < (law.view r.storage).length := by omega
  have whole := run.whole
  have place := run.place
  have below : (r.start.val + r.len.val) % (law.view r.storage).length < (law.view r.storage).length :=
    Nat.mod_lt _ room
  have inside : loan.place + loan.written.length ≤ (law.view r.storage).length := by
    rw [whole, place]
    unfold tcpFirstRun
    omega
  apply List.ext_getElem?
  intro i
  by_cases lt : i < count
  · rw [tcpTail_getElem? law r room lt, List.getElem?_take_of_lt lt, ← run.octets i (by omega), Nat.add_mod,
      ← place, Nat.mod_eq_of_lt (show i < (law.view r.storage).length by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem?_eq_none (by rw [tcpTail_length law r count room]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- What `send_room` lent, with the caller's octets in it. -/
theorem TcpRoomFilled.run {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful bR bM} {before after : ring.Ring B} {loan : TcpRoomLoan} (wf : RingWf law before)
    (filled : TcpRoomFilled law before after loan.written) (nonempty : 0 < loan.written.length)
    (whole : loan.written.length = tcpFirstRun law before)
    (place : loan.place = (before.start.val + before.len.val) % (law.view before.storage).length) :
    TcpRoomRun law loan after := by
  have start : after.start = before.start := by rw [filled.ring]
  have len : after.len = before.len := by rw [filled.ring]
  have size := filled.size
  have room : 0 < (law.view before.storage).length := by
    by_contra none
    have := Nat.eq_zero_of_not_pos none
    unfold tcpFirstRun at whole
    omega
  have inside : loan.place + loan.written.length ≤ (law.view before.storage).length := by
    have := Nat.mod_lt (before.start.val + before.len.val) room
    unfold tcpFirstRun at whole
    omega
  refine ⟨by rw [filled.ring]; exact TcpTop.ring_other_memory wf size, nonempty,
    by rw [start, len, size]; exact place, ?_, fun i lt => ?_⟩
  · unfold tcpFirstRun at whole ⊢
    rw [start, len, size]
    exact whole
  · have tail := congrArg (·[i]?) filled.tail
    rw [← tail, tcpTail_getElem? law after (by rw [size]; exact room) lt, start, len, size, Nat.add_mod, ← place,
      Nat.mod_eq_of_lt (show i < (law.view before.storage).length by omega), Nat.mod_eq_of_lt (by omega)]

/-- `send_room` that answered a room gave one that stands. A room of the handle that stood
before is the same run, and the caller's octets now lie over all of it. -/
theorem TcpSendRoomCall.gives (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {written first : Slice U8} (wf : TcpSendRingsWf laws before)
    (length : written.length = first.length)
    (call : TcpSendRoomCall tcp before handle written (.Ok first) after) :
    ∃ loan : TcpRoomLoan, loan.handle = handle ∧ loan.written = written ∧ loan.epoch = before.epoch ∧
      TcpRoomStands tcp laws loan after ∧
      ∀ old, old.handle = handle → TcpRoomStands tcp laws old before →
        loan = { old with written := written } ∧ written.length = old.written.length := by
  obtain ⟨slot, entry, conn, selected, read, whole, _, filled, _⟩ := call.filled laws wf length
  obtain ⟨conn', buffer, read', now, lent⟩ := filled.row
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  cases call with
  | @room _ slot' entry' connection _ _ _ selected' named state _ nonempty left kept =>
    obtain rfl : slot' = slot := UScalar.eq_of_val_eq (selected'.row.trans selected.row.symm)
    obtain ⟨conn', read'', owner⟩ := named.owner laws
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read''))
    have own : conn.orphaned = false ∧ conn.generation = connection.generation := by
      unfold fictionet_layer_tcp.conn.Conn.matches_name at owner
      cases orphaned : conn.orphaned with
      | true => rw [orphaned] at owner; simp at owner
      | false => rw [orphaned] at owner; exact ⟨rfl, by simpa using owner⟩
    obtain ⟨_, asked, yes⟩ := TcpTop.row_takes_send_iff laws read
    obtain ⟨_, same, takes⟩ := yes.mp (Library.ok_inj (asked.symm.trans state))
    obtain rfl := Option.some.inj same
    have sending : TcpTop.TakesSend (bufLaw laws) { conn with send_buffer := buffer } :=
      ⟨takes.state, takes.fin, by rw [lent.ring]; exact takes.sequence⟩
    let loan : TcpRoomLoan :=
      ⟨handle, slot', connection.generation, before.epoch,
        (conn.send_buffer.start.val + conn.send_buffer.len.val) %
          ((bufLaw laws).view conn.send_buffer.storage).length, written⟩
    have at_ := kept.selects selected' rfl
    have selects := TcpEntryAt.of_entries (after := after) (by rfl) at_
    have run : TcpRoomRun (bufLaw laws) loan buffer :=
      lent.run (wf _ _ read own.1) (by change 0 < written.length; omega) (by change written.length = _; omega) rfl
    refine ⟨loan, rfl, rfl, rfl, ⟨⟨_, selects, named.opened, ?_, rfl⟩, by rw [left], by rw [left], by rw [left],
      _, now, own.2, own.1, sending, run⟩, ?_⟩
    · change (Slice.len first).val = written.length
      rw [Slice.len_val, length]
    · rintro old rfl stands
      obtain ⟨entry'', other, opened, _, _⟩ := stands.entry
      obtain ⟨conn', readOld, generation, _, _, run'⟩ := stands.row
      have slots : old.slot = slot' := UScalar.eq_of_val_eq (other.row.trans selected'.row.symm)
      rw [slots] at readOld
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans readOld))
      have lengths : written.length = old.written.length := by rw [run'.whole, length, whole]
      refine ⟨?_, lengths⟩
      have place := run'.place
      have names := own.2.symm.trans generation
      have counts := stands.epoch
      cases old
      simp only [loan, TcpRoomLoan.mk.injEq] at slots place names counts ⊢
      exact ⟨trivial, slots.symm, names, counts, place.symm, trivial⟩

/-- No `send_room` is refused on a handle whose room stands. -/
theorem TcpRoomStands.room_not_refused {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan}
    {before after : TcpSocks} {written : Slice U8} {e : sockets.tcp.SendError}
    (stands : TcpRoomStands tcp laws loan before)
    (call : TcpSendRoomCall tcp before loan.handle written (.Err e) after) : False := by
  obtain ⟨entry, selected, opened, _, _⟩ := stands.entry
  obtain ⟨conn, read, generation, owned, sending, run⟩ := stands.row
  have slots : ∀ {slot' entry'}, TcpEntryAt tcp before loan.handle slot' entry' → slot' = loan.slot := fun other =>
    UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
  have selected_same : ∀ {entry'}, TcpEntryAt tcp before loan.handle loan.slot entry' → entry' = entry := by
    intro entry' other
    obtain ⟨_, one, at_⟩ := selected.read
    obtain ⟨_, two, at_'⟩ := other.read
    obtain rfl := Library.ok_inj (one.symm.trans two)
    exact Option.some.inj (at_'.symm.trans at_)
  cases call with
  | invalidHandle refused => cases Library.ok_inj (refused.symm.trans selected.selected)
  | noConnection other unnamed =>
    have live : TcpEntryLive entry conn := ⟨by rw [generation]; exact opened, owned, by
      rcases sending.state with state | state | state | state <;> (rw [state]; simp)⟩
    have wf : ∀ other, (TcpRows).row before.host.rows loan.slot = ok (some other) → other.orphaned = false →
        RingWf (bufLaw laws) other.send_buffer := fun other seen _ => by
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans seen))
      exact run.wf
    rcases tcpSockets_send_name_returns laws wf selected with ⟨_, _, _, named⟩ | ⟨dead, _⟩
    · rw [slots other] at unnamed
      cases Library.ok_inj (named.symm.trans unnamed)
    · exact dead ⟨conn, read, live⟩
  | notSending other _ state =>
    obtain rfl := slots other
    obtain ⟨_, asked, yes⟩ := TcpTop.row_takes_send_iff laws read
    exact nomatch (yes.mpr ⟨_, rfl, sending⟩).symm.trans (Library.ok_inj (asked.symm.trans state))
  | @full _ _ connection room _ other named _ lent empty =>
    obtain rfl := slots other
    obtain ⟨conn', read', owner⟩ := named.owner laws
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
    have free := run.free
    cases (TcpEffect.send_room_effect _ _ _ _ _).mp lent with
    | missing select =>
      obtain ⟨_, _, select', _, held, _⟩ := TcpLayerTopDataSendRoom.named_mut_spec TcpMem laws before.host connection
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (select.symm.trans select')
      have open_ : conn.incarnation.state ≠ .Closed := by
        rcases sending.state with state | state | state | state <;> (rw [state]; simp)
      have names : TcpEffect.ownsName conn connection.generation := by
        refine ⟨?_, owned⟩
        rw [generation]
        exact Option.some.inj (opened.symm.trans (selected_same other ▸ named.opened))
      cases held conn (by rw [named.row]; exact read) open_ names
    | @live row _ _ write select runsLent =>
      obtain ⟨_, _, select', _, _, put⟩ := TcpLayerTopDataSendRoom.named_mut_spec TcpMem laws before.host _
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.symm.trans select')
      obtain ⟨read'', _⟩ := put row rfl
      rw [named.row] at read''
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read''))
      cases room with
      | some pair =>
        obtain ⟨first, second⟩ := pair
        obtain ⟨_, whole, _⟩ := freeRuns_lent (bufLaw laws) run.wf runsLent
        have none := empty first second rfl
        have positive := run.nonempty
        rw [run.whole, ← whole] at positive
        omega
      | none =>
        cases (TcpEffect.free_runs_mut_effect _ _ _ _).mp runsLent with
        | full view room zero _ =>
          obtain rfl := Library.ok_inj (((bufLaw laws).as_ref conn.send_buffer.storage).symm.trans view)
          have value := Library.sub_ok_val room
          rw [Slice.len_val, zero] at value
          have : (0#usize : Usize).val = 0 := rfl
          omega

end StackGlue.Poll
