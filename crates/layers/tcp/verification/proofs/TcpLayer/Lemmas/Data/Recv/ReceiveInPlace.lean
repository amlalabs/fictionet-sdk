import TcpLayer.Lemmas.Data.Recv.ClosedReceive
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Lemmas.Data.Recv.ReceiveTaken
import TcpLayer.Lemmas.Data.Recv.ReceiveUnchanged
import TcpLayer.Lemmas.Data.User.Helpers.LiveLast
import TcpLayer.Lemmas.Data.User.Helpers.RowInPlace
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A RECEIVE on a row of the table

The table copies unread octets out of a row and consumes them there (`read_recv_at`). It steps
the host's clock to the time of the call when it takes an octet, and leaves the row's. For the record it
is the RECEIVE of those octets at that time, on a row in any state: a CLOSED one still gives what arrived
in order. A read that gives no octet, or that the row refuses, leaves the row as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUserHelpers
open TcpLayerTopRowsInvPlus TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type}

/-- A read of at most `asked` octets on the row itself: what it answers, and the row it leaves. -/
inductive ReadInPlace {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn)
    (asked : Usize) : fictionet_interface_streams.tcp.TcpHostAnswer × List U8 → conn.Conn Bf Rn → Prop
  /-- The next `n` unread octets, as many as fit in `asked`. -/
  | given {n : Usize} {out : List U8} {row' : conn.Conn Bf Rn} (some_ : 0 < n.val)
      (least : n.val = min asked.val row.recv_buffer.len.val)
      (consumed : user.Conn.consume
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row n = ok row')
      (octets : out.take asked.val = (ringBytes (bufLaw laws) row.recv_buffer).take asked.val) :
      ReadInPlace laws row asked (.Received n, out) row'
  /-- None is unread and the data goes on, or `asked` is 0. -/
  | nothing (numbered : row.generation ≠ 0#u64) (least : 0 = min asked.val row.recv_buffer.len.val)
      (accepts : TcpEffect.receiveRefusal row = none) : ReadInPlace laws row asked (.Received 0#usize, []) row
  /-- None is unread and the data ended. -/
  | refused {e : user.CallError} {te : fictionet_interface_streams.tcp.TcpError} (numbered : row.generation ≠ 0#u64)
      (refusal : TcpEffect.receiveRefusal row = some e) (told : tcp_error_of e = ok te) :
      ReadInPlace laws row asked (.Refused te, []) row

theorem receive_in_place_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {nm : fictionet_interface_streams.tcp.TcpName} {asked : Usize} (data : Slice U8)
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (numbered : row.generation ≠ 0#u64 → tcpNameId nm ∈ names (toHostLog l))
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row = ok (some row, back))
    (owned : TcpEffect.ownsName row nm.generation)
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8} (ran : ReadInPlace laws row asked x row') :
    ∃ es, es = TcpLayerTopRowsInvPlus.receiveSteps mem s nm (.ReceiveRead nm asked, data)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) x ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { s with clock := effNow s now, rows := back (some row') } (l ++ es)
      (h ++ [.above (.call (.ReceiveRead nm asked, data)), .up (.answer x)]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ names (toHostLog l) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have related := H.toRel
  obtain ⟨read, wrote⟩ := selected_row laws place
  obtain ⟨counted, other, there⟩ := wrote row'
  have slot : SlotSome mem s nm.row row :=
    slotSome_of_row_some laws (let ⟨n, is, _⟩ := rows.count_ok; ⟨n, is⟩) read
  have inClock := (related.clock_inv.row_now_le nm.row row slot).trans
    (effNow_val s now ▸ Nat.le_max_right _ _)
  have clock := effNow_val s now
  have step : ReceiveStep mem laws config key cookieKey deviceMtu s cs l h now nm (.ReceiveRead nm asked, data)
      x { s with clock := effNow s now, rows := back (some row') } := by
    by_cases closed : row.state = .Closed
    · have ends : RowEnd (bufLaw laws) row (cs (tcpNameId nm)) := by
        have id_ : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId tcpNameId; rw [owned.1]
        exact id_ ▸ records.ends nm.row row slot
      have named : tcpNameId nm ∈ names (toHostLog l) := numbered (by
        cases ran with
        | nothing numbered | refused numbered => exact numbered
        | given some_ least =>
          intro zero
          have none_ : row.recv_buffer.len.val = 0 := by rw [(ends.fresh closed zero).1]; rfl
          omega)
      have answer {ans out} := closed_receive (count := asked) (data := data) (ans := ans) (out := out)
        (s2 := { s with clock := effNow s now, rows := back (some row') }) (now1 := effNow s now)
        (rowNow := row.now) related reads rows notBefore due clock slot owned closed named ends
        { clock := rfl, owed := rfl, start := rfl, len := rfl, key := rfl, turn := rfl, reports := rfl, advice := rfl
          mask := rfl, deferred := rfl, count := counted, other := other, generation := rfl, cookies := rfl,
          deviceMtu := rfl }
        (Nat.le_refl _) inClock
      cases ran with
      | given some_ least consumed octets =>
        have accepts : TcpEffect.receiveRefusal row = none := by
          unfold TcpEffect.receiveRefusal
          exact ite_eq_left (show 0 < row.recv_buffer.len.val by omega)
        exact answer (fun e refused => by rw [accepts] at refused; cases refused)
          (fun _ => ⟨_, _, rfl, least, .inr consumed, there⟩) octets fun some_ => (some_ accepts).elim
      | nothing _ least accepts =>
        refine answer (fun e refused => by rw [accepts] at refused; cases refused)
          (fun _ => ⟨_, _, rfl, least, .inl ⟨rfl, rfl⟩, there⟩) ?_ fun some_ => (some_ accepts).elim
        have length := ringBytes_length (bufLaw laws) row.recv_buffer
          ((rows.slot_wf nm.row row slot).recv_wf (LetGo.not_of_held owned.2))
        rw [List.take_nil]
        exact (List.eq_nil_of_length_eq_zero (by rw [List.length_take, length]; exact least.symm)).symm
      | refused _ refusal told =>
        exact answer (fun e refused => by
            obtain rfl := Option.some.inj (refusal.symm.trans refused)
            exact ⟨⟨_, told, rfl⟩, there⟩)
          (fun accepts => by rw [refusal] at accepts; cases accepts)
          (by rw [ringBytes_of_refusal (by rw [refusal]; nofun)]) fun _ => rfl
    · obtain ⟨init, last, split, matched, positive, trace, time⟩ :=
        live_last now related reads rows slot owned closed
      have live : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs (effNow s now) row.now
          { s with clock := effNow s now, rows := back (some row') } row init last :=
        ⟨related, reads, rows, notBefore, due, clock, slot, owned, closed, split, matched, positive, trace, time,
          Nat.le_refl _, inClock, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, counted, other, rfl, rfl, rfl⟩
      cases ran with
      | given some_ least consumed octets =>
        obtain ⟨window, scale⟩ := receive_row rows slot
        exact receive_taken live (.inl (by omega)) ⟨_, _, rfl, least, consumed, there⟩ octets window scale
      | nothing _ _ accepts => exact receive_none live (goesOn_of_refusal accepts) there
      | refused _ refusal told =>
        obtain ⟨rfl, fin, empty⟩ := live.closing_of_refusal refusal
        rw [TcpEffect.tcp_error_of_eq] at told
        obtain rfl := Library.ok_inj told
        exact receive_closing live fin empty there
  obtain ⟨es, named, after, timed, onTime, step, off⟩ := step
  exact ⟨es, named, .of_step after step records, timed, onTime, off⟩

end TcpLayerTopDataRecv
