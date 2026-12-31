import TcpLayer.Lemmas.Handshake.Cookie.Compose.Take
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Cold
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Arrival

/-!
# `take_general` on a seated window probe

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the counterpart of
`TcpLayerCookieCompose.seat_take` (`Compose/Take.lean`) for a window probe
(`cookie_of` validated at ISN SEG.SEQ). `open_cookie_listener` seats the
SYN-RECEIVED row and `take_general_with_mtu` gives it the probe, which it
does not process: the row changes only in what it owes (`NonProcRow`), owes
the <ACK>, and the take answers `Arrived.Row at_`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralClassify (NonProcRow)
open TcpLayerCookieSeatedPremises TcpLayerCookieListenSplit

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The take on a seated window probe.** -/
theorem probe_take {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32}
    {start clocked after : Tcp M Bf Rn Rw Ow} {startNow clock : U64}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {at_ : Usize} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {row accepted seatedRow : conn.Conn Bf Rn} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {back : Option (conn.Conn Bf Rn) → Rw} {free sent : U64}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (lookup : ListenLookup mem clocked after net decoded clock at_)
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags syns net = ok false)
    (run : Run mem laws config key cookieKey deviceMtu after cs l at_ row clock sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (probe : peerIsn = sg.seq)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg syns clock deviceMtu =
      ok { after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) })
    (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some row, back))
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {x : TcpProtoSpec.Segment} (hrel : SegRel sg x) (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (clockFar : clock.val < seq.FAR.val) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn) (back3 : Option (conn.Conn Bf Rn) → Rw),
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent clock) sg
        bytes sack sackLen ce' = ok (.None, c') ∧
      NonProcRow (TcpEffect.cookieSynAckSent seatedRow sent clock) c' ∧ c'.owes = true ∧ c'.ack_owed = true ∧
      c' = { TcpEffect.cookieSynAckSent seatedRow sent clock with
        owes := true,
        incarnation.ack_owed := true,
        incarnation.recv_cold.invalid_ack_at :=
          if x.segLen = 0 then (TcpEffect.cookieSynAckSent seatedRow sent clock).now
          else (TcpEffect.cookieSynAckSent seatedRow sent clock).incarnation.recv_cold.invalid_ack_at } ∧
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
  obtain ⟨-, rowsAfter⟩ := laws.rows.2.1 after.rows at_ row back slotMut c
  have seatedAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c)) at_ =
      ok (some c) := by
    rw [rowsAfter at_]; simp
  obtain ⟨o3, back3, read3, write3⟩ := laws.rows.1 (back (some c)) at_
  rw [seatedAt] at read3
  obtain rfl := (TcpLayerScoreboard.ok_inj read3).symm
  obtain ⟨sack, sackLen, ce', c', arrivesRow, opens, -, -, nonProc, owes, acked, rowEq⟩ :=
    probe_arrival run.listening accepted' run.seatIss run.synAckEnd probe rfl wf run.seatedCold
      run.seatedNever clockFar
      (TcpLayerCookieFinal.seated_wake run clock (Nat.le_refl _)) bits hrel after.key decoded bytes fit net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer c sg)
  obtain ⟨initial, closed, find, tick, select⟩ := TcpLayerCookieCompose.lookup_parts lookup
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
  exact ⟨sack, sackLen, ce', c', back3, opens, nonProc, owes, acked, rowEq, write3, taken.1 rfl⟩

end TcpLayerCookieProbe
