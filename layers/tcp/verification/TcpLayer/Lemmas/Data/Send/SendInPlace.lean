import TcpLayer.Lemmas.Data.Send.HostSendRefused
import TcpLayer.Lemmas.Data.Send.HostSendTaken
import TcpLayer.Lemmas.Data.User.Helpers.LiveLast
import TcpLayer.Lemmas.Data.User.Helpers.RowInPlace
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A SEND on a row of the table

The table writes octets in a row's send buffer and counts them there (`write_send_at`). It
steps the host's clock to the time of the call when it takes an octet, and leaves the row's. For the
record it is the SEND of those octets at that time; a refused write moves no clock, and is the refused SEND at
the host's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataUserHelpers
open TcpLayerTopRowsInvPlus TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopDataSend

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

/-- The SEND of `data`, which already lies in the free room of the row's buffer (`written`),
on the row itself. -/
theorem send_in_place_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (untimed : Bool)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {nm : fictionet_interface_streams.tcp.TcpName} {data : Slice U8}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (Slice.len data) false = ok (.Ok (), row'))
    (written : ∀ lnew : Usize, lnew.val = row.send_buffer.len.val + data.val.length →
      ringBytes (bufLaw laws) { row.send_buffer with len := lnew } =
        ringBytes (bufLaw laws) row.send_buffer ++ data.val) :
    ∃ es, es = sendSteps mem s nm (Slice.len data) false data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.Taken, []) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } (l ++ es)
      (h ++ [.above (.call (.SendWritten nm (Slice.len data) false, data)), .up (.answer (.Taken, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have related := H.toRel
  obtain ⟨read, wrote⟩ := selected_row laws place
  obtain ⟨count, others, there⟩ := wrote row'
  have slot : SlotSome mem s nm.row row :=
    slotSome_of_row_some laws (let ⟨n, counted, _⟩ := rows.count_ok; ⟨n, counted⟩) read
  have live : row.state ≠ .Closed := by
    obtain ⟨_, _, ran', _, _, _, _, _, taken⟩ := user_send_written_spec
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row
      (Slice.len data) false (rows.slot_wf nm.row row slot).send_ring
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran'.symm.trans ran)
    obtain ⟨refusal, is, none_, _⟩ := user_send_refusal_spec row
    have open_ := (none_.mp (Library.ok_inj (is.symm.trans (taken rfl).1))).2
    intro closed
    rcases open_ with state | state | state | state <;> cases closed.symm.trans state
  obtain ⟨init, last, split, matched, positive, trace, time⟩ := live_last now related reads rows slot owned live
  have id_ : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  obtain ⟨es, named, after, timed, onTime, step⟩ := send_written_live_step
    (s2 := { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') }) (now1 := effNow s now) (at_ := row.now) now nm (Slice.len data) false data related reads rows notBefore due
    (effNow_val s now) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl count
    others slot owned live ran there id_ matched positive split trace time (Nat.le_refl _)
    ((related.clock_inv.row_now_le nm.row row slot).trans
      (effNow_val s now ▸ Nat.le_max_right _ _))
    (fun r seen _ _ _ => by
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans seen))
      exact written)
    read rfl rfl rfl rfl rfl
  exact ⟨es, named, .of_step after step records, timed, onTime⟩

/-- The SEND that a live row refuses, on the row itself. -/
theorem send_refused_in_place_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {nm : fictionet_interface_streams.tcp.TcpName} {data : Slice U8}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation) (live : row.state ≠ .Closed)
    {e : user.CallError} {te : fictionet_interface_streams.tcp.TcpError} (told : tcp_error_of e = ok te)
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (Slice.len data) false = ok (.Err e, row')) :
    ∃ es, es = sendSteps mem s nm (Slice.len data) false data
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l 0#u64) (.Refused te, []) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := back (some row') } (l ++ es)
      (h ++ [.above (.call (.SendWritten nm (Slice.len data) false, data)), .up (.answer (.Refused te, []))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l 0#u64) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l 0#u64)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l 0#u64) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have related := H.toRel
  obtain ⟨read, wrote⟩ := selected_row laws place
  obtain ⟨count, others, there⟩ := wrote row'
  have slot : SlotSome mem s nm.row row :=
    slotSome_of_row_some laws (let ⟨n, counted, _⟩ := rows.count_ok; ⟨n, counted⟩) read
  obtain ⟨init, last, split, matched, positive, trace, time⟩ := live_last 0#u64 related reads rows slot owned live
  have id_ : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId tcpNameId; rw [owned.1]
  obtain ⟨es, named, after, timed, onTime, step⟩ := send_refused_live_step (s2 := { s with rows := back (some row') })
    (now1 := s.clock) (at_ := row.now) 0#u64 nm (Slice.len data) false data related reads rows notBefore due
    (max_eq_right (Nat.zero_le _)).symm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl count others slot owned live ran
    there id_ matched positive split trace time (Nat.le_refl _) (related.clock_inv.row_now_le nm.row row slot) e rfl told
  exact ⟨es, named, .of_step after step records, timed, onTime⟩

end TcpLayerTopDataSend
