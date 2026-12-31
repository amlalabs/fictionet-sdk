import TcpLayer.Lemmas.Handshake.Cookie.TakeMtu
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Cookie.Path.Arrival
import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Final.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx

/-!
# The take of a seated cookie confirmation

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: once the lookup (and the tick) named a
LISTEN row and the confirm hook seated the connection there (the host `s3`
with the seated row `c` in the slot), the general path at the device MTU
gives the seated row the <ACK> in the same call. `seat_take`: the row takes it on the SYN-RECEIVED go
path (`seated_arrival`: no reply, ESTABLISHED), a full owed ring does not
refuse it (`seated_no_owed_reset`), and the take answers `Row at_` with the
final row `c'` written back and its report flag noted
(`take_general_with_mtu_seated_spec`; a confirmation carries no SYN, so the
row step reads no MTU).

Native check (`cookie_seat_fact.rs`): in
every seated confirmation (281,037 to 351,255 per run) the take answers
`Row(at_)`, queues no reply, and the row ends ESTABLISHED.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

variable {M Bf Rn Rw Ow : Type}

/-- The lookup that named slot `at_`: the first lookup's slot `initial`, its
tick (closing it or not), and when it closed, the second lookup. -/
theorem lookup_parts {mem : memory.Memory M Bf Rn Rw Ow} {clocked after : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {eff : U64} {at_ : Usize}
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded eff at_) :
    ∃ initial closed,
      Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
        ok (some initial) ∧
      Tcp.tick_row_for_take mem clocked initial eff = ok (closed, after) ∧
      (if closed then Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) else initial = at_) := by
  cases lookup with
  | kept find tick => exact ⟨at_, false, find, tick, rfl⟩
  | moved find tick findAgain => exact ⟨_, true, find, tick, findAgain⟩

/-- **The take of a seated confirmation.** See the module comment. -/
theorem seat_take {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {start clocked after : Tcp M Bf Rn Rw Ow} {startNow clock : U64}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {row accepted seatedRow : conn.Conn Bf Rn} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {free sent : U64} {back : Option (conn.Conn Bf Rn) → Rw} {x : TcpProtoSpec.Segment}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded clock at_)
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags syns net = ok false)
    (run : Run mem laws config key cookieKey deviceMtu after cs l at_ row clock sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (acked : peerIsn = core.num.U32.wrapping_sub sg.seq 1#u32)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg syns clock deviceMtu =
      ok { after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) })
    (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hrel : SegRel sg x) (fit : sg.at.val + sg.text.val ≤ bytes.length) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn) (back3 : Option (conn.Conn Bf Rn) → Rw),
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent clock) sg
        bytes sack sackLen ce' = ok (.None, c') ∧
      c'.incarnation.state = .Established ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (back (some (TcpEffect.cookieSynAckSent seatedRow sent clock))) at_ =
        ok (some (TcpEffect.cookieSynAckSent seatedRow sent clock), back3) ∧
      Tcp.take_general_with_mtu mem start net bytes syns ce startNow deviceMtu =
        ok (.Row at_, { ({ after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) } :
            Tcp M Bf Rn Rw Ow) with
          rows := back3 (some c')
          reports_owed := c'.reports.pending || after.reports_owed }) := by
  set c := TcpEffect.cookieSynAckSent seatedRow sent clock with hc
  have accepted' : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends clock deviceMtu =
        ok accepted := run.accept
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening accepted' run.seatIss
      run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  -- the slot after the seat holds the seated row
  obtain ⟨-, rowsAfter⟩ := laws.rows.2.1 after.rows at_ row back slotMut c
  have seatedAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c)) at_ =
      ok (some c) := by
    rw [rowsAfter at_]; simp
  obtain ⟨o3, back3, read3, write3⟩ := laws.rows.1 (back (some c)) at_
  rw [seatedAt] at read3
  obtain rfl := (TcpLayerScoreboard.ok_inj read3).symm
  -- the arrival on the seated row
  obtain ⟨sack, sackLen, ce', c', arrivesRow, -, opens, -, -, established⟩ :=
    TcpLayerCookieSeatedAck.seated_arrival run.listening accepted' run.seatIss run.synAckEnd acked rfl wf
      (TcpLayerCookieFinal.seated_wake run clock (Nat.le_refl _)) bits hrel after.key decoded bytes fit net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer c sg)
  -- the take
  obtain ⟨initial, closed, find, tick, select⟩ := lookup_parts lookup
  obtain ⟨present, ecr, marks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  obtain ⟨tos, hop, resetMarks⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.resetMarks_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c'
  have noReset : Tcp.row_would_owe_reset mem { after with rows := back (some c) } at_ sg = ok false :=
    TcpLayerCookieSeatedAck.seated_no_owed_reset laws run.listening accepted' run.seatIss
      run.synAckEnd bits seatedAt
  have taken := (TcpLayerCookieTake.take_general_with_mtu_seated_spec mem laws start net bytes syns ce
    startNow clock deviceMtu decoded sg initial at_ clocked after { after with rows := back (some c) }
    closed c back3 ends false present ecr advance dec seg ign
    (TcpLayerCookieListenSplit.noSyn_of_confirmBits bits) marks find tick select confirm write3 st0 readEnds
    (fun _ => noReset)).2 (fun h => Bool.false_ne_true h.2) .None c' tos hop arrivesRow resetMarks
  exact ⟨sack, sackLen, ce', c', back3, opens, established, write3, taken.1 rfl⟩

end TcpLayerCookieCompose
