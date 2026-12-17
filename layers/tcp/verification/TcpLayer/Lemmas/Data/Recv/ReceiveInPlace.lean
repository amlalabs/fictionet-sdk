import TcpLayer.Lemmas.Data.Recv.ClosedReceive
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Lemmas.Data.Recv.ReceiveTaken
import TcpLayer.Lemmas.Data.User.Helpers.LiveLast
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A RECEIVE on a row of the table

The table copies unread octets out of a row and consumes them there (`read_recv_at`). It moves
no clock, neither the host's nor the row's. For the record it is the RECEIVE of those octets at
the host's clock, on a row in any state: a CLOSED one still gives what arrived in order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUserHelpers
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

theorem receive_in_place_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} (data : Slice U8)
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (numbered : row.generation ≠ 0#u64 → tcpNameId nm ∈ names (toHostLog l))
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
    (consumed : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row') :
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := back (some row') } (l ++ es)
      (h ++ [.above (.call (.ReceiveRead nm count, data)),
        .up (.answer (.Received count, ringBytes (bufLaw laws) row.recv_buffer))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l 0#u64) es ∧
      ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ names (toHostLog l) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have related := H.toRel
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) := by
    obtain ⟨found, _, seen, again⟩ := laws.rows.1 s.rows nm.row
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (again.symm.trans place)
    exact seen
  obtain ⟨counted, others⟩ := laws.rows.2.1 s.rows nm.row row back place row'
  have slot : SlotSome mem s nm.row row :=
    slotSome_of_row_some laws (let ⟨n, is, _⟩ := rows.count_ok; ⟨n, is⟩) read
  have inClock := related.clock_inv.row_now_le nm.row row slot
  have clock : s.clock.val = max (callTime 0#u64) s.clock.val := by simp [callTime]
  have other : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i :=
    fun i other => (others i).trans (ite_eq_right other)
  have wrote : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row')) nm.row = ok (some row') :=
    (others nm.row).trans (ite_eq_left rfl)
  have least : count.val = min count.val row.recv_buffer.len.val := (Nat.min_eq_left held).symm
  have unread : 0 < row.recv_buffer.len.val := by omega
  have step : ReceiveStep mem laws config key cookieKey deviceMtu s cs l h 0#u64 nm (.ReceiveRead nm count, data)
      (.Received count, ringBytes (bufLaw laws) row.recv_buffer) { s with rows := back (some row') } := by
    by_cases closed : row.state = .Closed
    · have ends : RowEnd (bufLaw laws) row (cs (tcpNameId nm)) := by
        have id_ : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId tcpNameId; rw [owned.1]
        exact id_ ▸ records.ends nm.row row slot
      have named := numbered fun zero => by
        have none_ : row.recv_buffer.len.val = 0 := by rw [(ends.fresh closed zero).1]; rfl
        omega
      refine closed_receive (s2 := { s with rows := back (some row') }) (now1 := s.clock) (rowNow := row.now) related reads rows notBefore due clock slot owned closed named
        ends
        { clock := rfl, owed := rfl, start := rfl, len := rfl, key := rfl, turn := rfl, reports := rfl, advice := rfl
          mask := rfl, deferred := rfl, count := counted, other := other, generation := rfl, cookies := rfl
          cookieMtu := rfl, deviceMtu := rfl }
        (Nat.le_refl _) inClock (fun e refused => ?_) (fun _ => ⟨count, row', rfl, least, consumed, wrote⟩)
      unfold TcpEffect.receiveRefusal at refused
      rw [ite_eq_left (show row.recv_buffer.len > 0#usize from unread)] at refused
      cases refused
    · obtain ⟨init, last, split, matched, positive, trace, time⟩ :=
        live_last 0#u64 related reads rows slot owned closed
      obtain ⟨_, window, scale⟩ := receive_row rows slot
      refine receive_taken (s2 := { s with rows := back (some row') }) (now1 := s.clock) (at_ := row.now)
        ⟨related, reads, rows, notBefore, due, clock, slot, owned, closed, split, matched, positive, trace, time,
          Nat.le_refl _, inClock, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, counted, other, rfl, rfl, rfl, rfl⟩
        (.inl unread) ⟨count, row', rfl, least, consumed, wrote⟩ rfl window scale
  obtain ⟨es, after, timed, _, step, off⟩ := step
  exact ⟨es, .of_step after step records, timed, off⟩

#print axioms receive_in_place_plus

end TcpLayerTopDataRecv
