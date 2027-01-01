import StackProofs.Top.Glue.PollPublicTcpSplitSendRing
import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Top.Calls.Status

/-! # What a split send does to the connection

`send_room` lends exactly the first run of the free room, and what the caller leaves
goes there. `send_written` takes the octets that lie past the held ones when it is
called. Between the two, nothing counts the caller's octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes ringSlice_mod)
open TcpLayerTopFrameSendHeld (RowsHeld)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Every ring of the table's connections is well formed. -/
def TcpSendRingsWf (laws : TcpStorageLaws TcpMem) (table : TcpSocks) : Prop :=
  ∀ slot conn, (TcpRows).row table.host.rows slot = ok (some conn) → conn.orphaned = false →
    RingWf (bufLaw laws) conn.send_buffer

/-- A row that matches a name is its program's. -/
theorem tcpMatches_owned {conn : conn.Conn B G} {generation : U64}
    (owner : fictionet_layer_tcp.conn.Conn.matches_name (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
      (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst conn generation = ok true) : conn.orphaned = false := by
  rw [fictionet_layer_tcp.conn.Conn.matches_name_eq] at owner
  exact ((TcpEffect.matchesName_iff conn _).mp (Library.ok_inj owner)).2

/-- The row of a named connection: it is there, and the name is its owner's. -/
theorem TcpSendNamed.owner (laws : TcpStorageLaws TcpMem) {table : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
    {connection : fictionet_interface_streams.tcp.TcpName}
    (named : TcpSendNamed tcp table slot entry connection) :
    ∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧
      fictionet_layer_tcp.conn.Conn.matches_name (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
        (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
        (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst conn connection.generation = ok true := by
  have run := named.ran
  unfold sockets.tcp_calls.TcpSockets.send_name at run
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => cases Library.ok_inj run
  | some other =>
    obtain ⟨status, asked, run⟩ := Library.bind_ok_inv run
    cases status with
    | none => simp [core.option.Option.is_some] at run
    | some _ =>
      simp only [core.option.Option.is_some] at run
      obtain rfl : other = connection := core.result.Result.Ok.inj (Library.ok_inj run)
      obtain ⟨held, _, read, _⟩ := laws.rows.1 table.host.rows other.row
      by_contra unowned
      cases Library.ok_inj (asked.symm.trans (TcpTop.status_none read fun row same owned => (unowned
        ⟨row, named.row ▸ same ▸ read, by
          rw [fictionet_layer_tcp.conn.Conn.matches_name_eq, (TcpEffect.matchesName_iff row _).mpr owned]⟩).elim))

/-- The layer's SEND on a row that the name owns. -/
theorem tcp_send_written_rows (laws : TcpStorageLaws TcpMem) {host next : Tcp TM B G C O} {now : U64}
    {connection : fictionet_interface_streams.tcp.TcpName} {count : Usize} {conn : conn.Conn B G}
    {said : fictionet_interface_streams.tcp.TcpHostAnswer}
    (wf : RingWf (bufLaw laws) conn.send_buffer)
    (read : (TcpRows).row host.rows connection.row = ok (some conn))
    (owner : fictionet_layer_tcp.conn.Conn.matches_name (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
        (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
        (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst conn connection.generation = ok true)
    (ran : Tcp.host_call TcpMem host now (.SendWritten connection count false) = ok (said, next)) :
    TcpHostSendWritten laws host next now connection.row count said := by
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok] at ran
  simp only [uncurry_apply_pair, TcpEffect.Tcp.host_send_eq, TcpEffect.text_untimed_eq] at ran
  have clock : TcpLayerStepClock.stepped host now =
      { host with clock := TcpLayerStepClock.effNow host now } := by
    unfold TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    split <;> rfl
  rw [clock] at ran
  obtain ⟨found, put, read', borrow⟩ := laws.rows.1 host.rows connection.row
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have written := laws.rows.2.1 host.rows connection.row conn put borrow
  simp only [borrow, Std.bind_ok, uncurry_apply_pair, owner, ↓reduceIte] at ran
  set moment := TcpLayerStepClock.effNow host now with momentEq
  have later : (if moment > conn.now then ok moment else ok conn.now : Result U64) =
      ok (if moment > conn.now then moment else conn.now) := by split <;> rfl
  rw [later, Std.bind_ok] at ran
  set row : fictionet_layer_tcp.conn.Conn B G :=
    { conn with now := if moment > conn.now then moment else conn.now } with rowEq
  obtain ⟨⟨outcome, row'⟩, sent, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨outcome', row'', sent', _, _, _, _, _, accepted⟩ :=
    TcpLayerTopDataUser.user_send_written_spec (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row count false wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (sent.symm.trans sent')
  obtain ⟨rows, others⟩ := written row'
  have whole : ∀ untimed said', said' = said →
      { host with text_untimed := untimed, clock := moment, rows := put (some row') } = next →
      ((said' = .Taken ∧ TcpConnTaken laws conn row' moment count) ∨ ((∃ e, said' = .Refused e) ∧ row' = row)) →
      TcpHostSendWritten laws host next now connection.row count said := by
    rintro _ _ rfl rfl outcome
    exact ⟨rfl, rows, fun i other => by rw [others i, ite_eq_right other],
      conn, row', read, by rw [others _, ite_eq_left rfl], outcome⟩
  cases (TcpEffect.send_written_urgent_effect _ _ _ _ _ _ _ _).mp sent with
  | taken _ _ _ _ commit =>
    obtain ⟨_, room, _, _, buffer, len, _⟩ := accepted rfl
    obtain ⟨said', next'⟩ := Library.ok_pair_inj ran
    exact whole _ _ said' next' (.inl ⟨rfl, congrArg (TcpEffect.plainRow row count) buffer, by rw [wf.stored]; exact room, len,
      ringBytes_counted (bufLaw laws) (by rw [buffer]) (by rw [buffer]) len⟩)
  | refused _ | pastLimit _ _ | noRoom _ _ _ _ =>
    obtain ⟨e, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨said', next'⟩ := Library.ok_pair_inj ran
    exact whole _ _ said' next' (.inr ⟨⟨e, rfl⟩, rfl⟩)

/-- The run lent is the first run of the free room as it lay, and the host after the
loan has `written` in it and nothing else changed. -/
theorem TcpSendRoomCall.filled (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {written first : Slice U8} (wf : TcpSendRingsWf laws before)
    (length : written.length = first.length)
    (call : TcpSendRoomCall tcp before handle written (.Ok first) after) :
    ∃ slot entry conn, TcpEntryAt tcp before handle slot entry ∧
      (TcpRows).row before.host.rows slot = ok (some conn) ∧
      first.length = tcpFirstRun (bufLaw laws) conn.send_buffer ∧
      first.val = tcpTail (bufLaw laws) conn.send_buffer first.length ∧
      TcpHostRoomFilled laws before.host after.host slot written ∧
      RowsHeld TcpMem laws before.host after.host.rows := by
  cases call with
  | @room _ _ _ _ _ second _ selected named state lent nonempty left kept =>
    cases (TcpEffect.send_room_effect _ _ _ _ _).mp lent with
    | @live conn restore _ write owned free =>
      have live := TcpEffect.named_mut_live owned
      obtain ⟨_, _, owned', _, _, put⟩ :=
        TcpLayerTopDataSendRoom.named_mut_spec TcpMem laws before.host _
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (owned.symm.trans owned')
      obtain ⟨read, written'⟩ := put conn rfl
      rw [named.row] at read written'
      have ring := wf _ _ read live.2.2
      obtain ⟨room, run, whole⟩ := freeRuns_lent (bufLaw laws) ring free
      have fits : first.length ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val := by
        rw [run]; exact Nat.min_le_left _ _
      obtain ⟨rows, host, count, others⟩ := written' { conn with send_buffer := write (some (written, second)) }
      have hostEq : after.host = { before.host with rows := rows } := by rw [left]; exact host
      have rowsEq : after.host.rows = rows := by rw [hostEq]
      refine ⟨_, _, conn, selected, read, run, ?_, ⟨by rw [rowsEq]; exact hostEq, by rw [rowsEq]; exact count,
        fun i other => by rw [rowsEq, others i, ite_eq_right other],
        conn, _, read, by rw [rowsEq, others _, ite_eq_left rfl],
        freeRuns_filled (bufLaw laws) ring free length⟩, ?_⟩
      · rw [← tcpTail_take (bufLaw laws) conn.send_buffer fits, ← whole]
        exact (List.take_left' rfl).symm
      · obtain ⟨_, _, lent', rows', shape, held, _⟩ :=
          TcpLayerTopDataSendRoom.send_room_write_spec TcpMem laws before.host _ written
            (fun row at_ owns => wf _ row at_ owns.2)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
        obtain ⟨over, rest⟩ := writtenOver_runs (second := second) length
        unfold TcpLayerTopDataSendRoom.roomWritten at shape
        simp only [over, rest] at shape
        have same : after.host.rows = rows' := by
          have := congrArg (·.rows) shape
          rw [left]
          exact this
        rw [same]
        exact held

/-- The host after a SEND the layer was called with. -/
theorem TcpSendWrittenCall.host (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} {answer} (wf : TcpSendRingsWf laws before)
    (call : TcpSendWrittenCall tcp before handle count answer after) :
    after.host = before.host ∨
    ∃ slot entry said, TcpEntryAt tcp before handle slot entry ∧ answer = tcpWrittenAnswer said ∧
      TcpHostSendWritten laws before.host after.host before.now slot count said := by
  cases call with
  | invalidHandle _ => exact .inl rfl
  | zero _ _ cleared | invalidCount _ _ _ cleared | noConnection _ _ _ _ _ cleared =>
    exact .inl (by rw [cleared.frame])
  | called selected _ _ _ named ran _ _ =>
    obtain ⟨conn, read, owner⟩ := named.owner laws
    have at_ := named.row
    exact .inr ⟨_, _, _, selected, rfl, at_ ▸ tcp_send_written_rows laws (wf _ _ read (tcpMatches_owned owner)) (at_ ▸ read) owner ran⟩

/-- An accepted count takes exactly the octets that lie past the held ones now. -/
theorem TcpSendWrittenCall.accepted (laws : TcpStorageLaws TcpMem) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} (wf : TcpSendRingsWf laws before) (positive : count ≠ 0#usize)
    (call : TcpSendWrittenCall tcp before handle count (.Ok ()) after) :
    ∃ slot entry conn conn', TcpEntryAt tcp before handle slot entry ∧
      (TcpRows).row before.host.rows slot = ok (some conn) ∧
      (TcpRows).row after.host.rows slot = ok (some conn') ∧
      TcpHostSendWritten laws before.host after.host before.now slot count .Taken ∧
      TcpConnTaken laws conn conn' (TcpLayerStepClock.effNow before.host before.now) count := by
  generalize answered : (core.result.Result.Ok () : core.result.Result Unit sockets.tcp.SendError) = answer at call
  cases call with
  | invalidHandle _ | invalidCount _ _ _ _ | noConnection _ _ _ _ _ _ => cases answered
  | zero _ none _ => exact (positive none).elim
  | @called _ _ _ _ said selected _ _ _ named ran _ _ =>
    obtain ⟨conn, read, owner⟩ := named.owner laws
    have at_ := named.row
    have wrote := at_ ▸ tcp_send_written_rows laws (wf _ _ read (tcpMatches_owned owner)) (at_ ▸ read) owner ran
    obtain rfl : said = .Taken := by cases said <;> first | rfl | cases answered
    obtain ⟨_, conn', read', after', outcome⟩ := wrote.row
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
    rcases outcome with ⟨_, taken⟩ | ⟨⟨_, refused⟩, _⟩
    · exact ⟨_, _, _, _, selected, read, after', wrote, taken⟩
    · cases refused

/-- The caller's octets are the ones accepted, as long as the calls made between the
loan and `send_written` left the storage and the place of the free room alone: `lent` is
the buffer the loan left, `now` the one `send_written` found. -/
theorem TcpRoomFilled.tail_of_kept (law : PoolProofs.Lawful tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    {before lent now : ring.Ring B} {written : Slice U8} {count : Nat}
    (filled : TcpRoomFilled law before lent written) (fits : count ≤ written.length)
    (storage : law.view now.storage = law.view lent.storage)
    (place : (now.start.val + now.len.val) % (law.view lent.storage).length =
      (lent.start.val + lent.len.val) % (law.view lent.storage).length) :
    tcpTail law now count = written.val.take count := by
  have place' : (now.start.val + now.len.val) % (law.view lent.storage).val.length =
      (lent.start.val + lent.len.val) % (law.view lent.storage).val.length := place
  unfold tcpTail
  rw [storage, ← ringSlice_mod, place', ringSlice_mod]
  change tcpTail law lent count = _
  rw [← tcpTail_take law lent fits, filled.tail]

end StackGlue.Poll
