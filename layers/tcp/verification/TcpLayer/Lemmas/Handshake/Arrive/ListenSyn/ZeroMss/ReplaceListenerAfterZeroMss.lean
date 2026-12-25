import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
import TcpLayer.Lemmas.Cookie.QuietOfFlags
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.NoTuple
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynProbeAt
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynZeroOfHeader
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Frame.Outer.ArriveConnListenAgain
import TcpLayer.Lemmas.Frame.Outer.UserConnAcceptSyn
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Listen.NoRoomReply
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.Handshake.Listen.SynByte
import TcpLayer.Lemmas.Cookie.ConfirmQuiet

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option warningAsError false -- WIP
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # TcpLayerTopHandshakeArriveListenSyn: a listener's reply to a SYN with a zero MSS, and the listener kept -/

variable {M Bf Rn Rw Ow : Type}

/-- A selected passive listener with queue space rejects a SYN failing its
MSS check at the device MTU (RFC 9293 section 3.7.1) through the native reset
(`listen_with_mtu`) and places the actual response in the owed ring: the row's
step on the general path at the device MTU (`AtRow`, read through `reach`). -/
theorem take_listener_zero_mss_with_room {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (host clocked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (unmapped : TcpEffect.mappedOf net = false)
    (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now eff : U64) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (wire : Segment) (slot : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (present : Bool) (echo : U32)
    (reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem clocked slot net bytes decoded sg ce eff deviceMtu r s' →
      Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu = ok (r, s'))
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present echo)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut clocked.rows slot =
      ok (some row, back))
    (endsRead : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (room : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length)
    (capacity : ((owedLaw laws).view clocked.owed).length ≤ Usize.max / 2)
    (start : clocked.owed_start.val < ((owedLaw laws).view clocked.owed).length)
    (rowTime : row.now.val ≤ eff.val) (wake : row.timers.wake = seq.FAR)
    (listening : row.incarnation.state = .Listen) (passive : row.incarnation.opened = .Passive)
    (_ordinary : row.reopen.from_tw = false)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (_stamps : sg.stamps = decoded.options.timestamps.map (fun timestamp => (timestamp.value, timestamp.echo)))
    (flags : wire.header.flags = Flags.ofNat sg.flags.val)
    (sequence : wire.header.seq = UInt32.ofNat sg.seq.val)
    (text : sg.text.val = wire.data.length) (textBound : sg.text.val < 4294967296)
    (noRst : wire.header.flags.rst = false) (noAck : wire.header.flags.ack = false)
    (syn : wire.header.flags.syn = true) (noFin : wire.header.flags.fin = false) :
    ∃ (next : Tcp M Bf Rn Rw Ow) (listener : conn.Conn Bf Rn) (ack : U32) (item : Owed),
      Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu = ok (.Row slot, next) ∧
      next.rows = back (some listener) ∧
      listener.incarnation.state = .Listen ∧ listener.settings = row.settings ∧
      listener.now = eff ∧ listener.generation = row.generation ∧
      listener.bound = row.bound ∧ listener.reports = row.reports ∧ listener.incarnation.ends = ends ∧
      listener.incarnation.timers.wake = seq.FAR ∧ ColdMaskSound listener ∧
      next.owed_len.val = clocked.owed_len.val + 1 ∧
      ((owedLaw laws).view next.owed).val[
        (clocked.owed_start.val + clocked.owed_len.val) % ((owedLaw laws).view clocked.owed).length]? =
        some item ∧
      item.ends = ends ∧ item.seq = 0#u32 ∧ item.ack = ack ∧
      item.flags = (arrive.RST ||| arrive.ACK) ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = echo ∧
      UInt32.ofNat ack.val = wire.header.seq + UInt32.ofNat wire.segLen ∧
      arrive.reset_for sg = ok (.ResetAck ack) ∧
      ∃ accepted restored : conn.Conn Bf Rn, ∃ offset : U32, ∃ mask : U8,
        user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff deviceMtu = ok accepted ∧
        arrive.Conn.listen_again mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored ∧
        listener = { restored with incarnation.cold_mask := mask, changed := true } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        Tcp.owe_with_ts mem
          { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
          ends (.ResetAck ack) 0#u8 none present 0#u32 echo = ok next := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let atClock : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨accepted, acceptedRun, acceptedState, generation, endpoints, bound, clock, _, _, _, _, _, _, reports, _⟩ :=
    accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) atClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff deviceMtu
  have chosen := accept_syn_with_mtu_estimator_spec bR bM eR eM (bufLaw laws) atClock accepted
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening acceptedRun
  obtain ⟨_, _, settings, _⟩ := chosen
  have opened := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_opened bR bM eR eM (bufLaw laws)
    atClock accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff deviceMtu acceptedRun
  have full : (TcpEffect.deviceMss ends.network deviceMtu).val ≤
      (if atClock.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) := by
    have same : sg.stamps.isSome = decoded.options.timestamps.isSome := by
      rw [_stamps, Option.isSome_map]
    obtain ⟨ends', endsRead', _, _, endsNet⟩ :=
      ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
    rw [endsRead] at endsRead'
    obtain rfl := ok_inj endsRead'
    have swapMss : TcpEffect.deviceMss ends.network deviceMtu = TcpEffect.deviceMss net deviceMtu := by
      have endsNet' : ends.network = swapNet net := by cases net <;> exact endsNet
      rw [endsNet']; cases net <;> rfl
    show _ ≤ (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0)
    rw [same, swapMss]
    unfold ListenSynMssUsable at rejected
    exact Nat.le_of_not_lt rejected
  have zero : accepted.agreed.send_mss = 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_zero_of_full bR bM eR eM _ _ _ _ _ sg ends eff deviceMtu
      acceptedRun full
  have rstBit : (sg.flags &&& arrive.RST) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).rst = true at flag
    rw [← flags, noRst] at flag
    cases flag
  have ackBit : (sg.flags &&& arrive.ACK) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).ack = true at flag
    rw [← flags, noAck] at flag
    cases flag
  have synBit : (sg.flags &&& arrive.SYN) != 0#u8 := by
    apply (flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by decide)).mpr
    change (Flags.ofNat sg.flags.val).syn = true
    rwa [← flags]
  have finBit : (sg.flags &&& arrive.FIN) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).fin = true at flag
    rw [← flags, noFin] at flag
    cases flag
  obtain ⟨reply, resetRun, _, _, answer⟩ :=
    TcpLayerDispatch.reset_for_spec sg wire sequence flags text textBound
  obtain ⟨ack, rfl, ackValue⟩ := answer noRst noAck
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec clocked.key ends
  have acceptedEmpty : accepted.send_buffer.len = 0#usize := by
    obtain ⟨c', run', facts⟩ := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws)
      atClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
    rw [acceptedRun] at run'
    rw [TcpLayerArrive.ok_inj run']
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩ := facts
    exact empty
  have endsNet : ends.network = swapNet net := by
    obtain ⟨ends', endsRead', _, _, endsNet'⟩ :=
      ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
    rw [endsRead] at endsRead'
    obtain rfl := ok_inj endsRead'
    cases net <;> exact endsNet'
  obtain ⟨listener, returned, state, keepSettings, keepClock, keepGen, keepBound, keepReports,
      keepEnds, _, listenerWake, cold, _, restored, mask, restoreRun, restoredShape, clearDeferred⟩ :=
    listen_zero_mss_readback bR bM eR eM atClock accepted clocked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu offset (.ResetAck ack)
      rstBit ackBit synBit finBit offsetRun
      (TcpLayerMappedPeer.mapped_peer_of_source endsNet unmapped)
      acceptedRun acceptedState (opened.trans passive)
      zero acceptedEmpty resetRun
  have step :
      arrive_row_with_mtu bR bM eR eM row clocked.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) eff
        deviceMtu = ok (.ResetAck ack, listener) := by
    simp only [TcpEffect.arrive_row_with_mtu_eq]
    have current : (if eff > row.now then ok eff else ok row.now) = ok eff := by
      split
      · rfl
      · rename_i notLater
        exact congrArg Result.ok (UScalar.eq_of_val_eq (Nat.le_antisymm rowTime (Nat.le_of_not_gt notLater)))
    have idle : seq.reached row.incarnation.timers.wake eff = ok false := by
      rw [wake]; exact TcpLayerTier1.reached_far _
    simp only [current, bind_ok, idle, Bool.false_eq_true, ↓reduceIte, listening, endsRead]
    split
    · rename_i zeroMtu
      subst zeroMtu
      exact returned
    · exact returned
  have notFull : clocked.owed_len ≠ Slice.len ((owedLaw laws).view clocked.owed) := by
    intro full
    have lengthEq := congrArg UScalar.val full
    rw [Slice.len_val] at lengthEq
    exact (Nat.ne_of_lt room) lengthEq
  let writesRow : Tcp M Bf Rn Rw Ow :=
    { clocked with
      rows := back (some listener)
      reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨next, enqueue, written, _, _, _, _, _, _, _, _, _, _, _, queued⟩ :=
    owe_with_ts_spec laws writesRow (Nat.zero_lt_of_lt room) capacity start room ends (.ResetAck ack)
      0#u8 none present 0#u32 echo
  have notNone : arrive.Reply.ResetAck ack ≠ .None := by intro impossible; cases impossible
  obtain ⟨len, _, item, stored, itemEnds, _, _, itemPresent, itemValue, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    queued notNone
  have listenZero : TcpLayerTopCloseSpec.resetTimestampValue listener = 0#u32 := by
    unfold TcpLayerTopCloseSpec.resetTimestampValue
    rw [state]
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row clocked.rows slot =
      ok (some row) := by
    obtain ⟨_, _, readAny, writeAny⟩ := laws.rows.1 clocked.rows slot
    rw [mutate] at writeAny
    simpa only [← (Prod.mk.inj (ok_inj writeAny)).1] using readAny
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem clocked slot net
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss deviceMtu row
    read (by rw [listening]; exact conn.State.noConfusion)
  have view := (owedLaw laws).as_ref clocked.owed
  have marksEq : present = sg.stamps.isSome ∧ echo = TcpLayerTakeGeneral.stampEcr sg := by
    rcases marks with ⟨none_, p, e⟩ | ⟨_, some_, p⟩
    · simp [TcpLayerTakeGeneral.stampEcr, none_, p, e]
    · simp [TcpLayerTakeGeneral.stampEcr, some_, p]
  have owedEq : (if listener.reports.pending
      then { clocked with rows := back (some listener), reports_owed := true }
      else { clocked with rows := back (some listener) }) = writesRow := by
    cases pending : listener.reports.pending <;> simp [writesRow, pending]
  have owe : TcpLayerTakeGeneral.Owe mem writesRow net decoded sg (.ResetAck ack) 0#u8 none 0#u32 next :=
    .reset notNone endsRead (by rw [← marksEq.1, ← marksEq.2]; exact enqueue)
  rw [← owedEq] at owe
  have done := reach _ _ (.taken handoff view (fun full => (notFull full).elim) (.none rfl)
    (.live mutate step (.none rfl) (.quiet (Or.inr (Or.inr state))) owe))
  exact ⟨next, listener, ack, item, done, written, state, keepSettings.trans settings,
    keepClock.trans clock, keepGen.trans generation, keepBound.trans bound, keepReports.trans reports,
    keepEnds.trans endpoints, listenerWake, cold, len, stored, itemEnds, itemSeq, itemAck, itemFlags,
    itemPresent, itemValue, itemEcho, ackValue, resetRun,
    accepted, restored, offset, mask, acceptedRun, restoreRun, restoredShape, clearDeferred, enqueue⟩

/-- With room for a reply, at a nonzero device MTU, the arrival is the general
path at that MTU (`take_with_mtu_general`, the segment is a SYN), which keeps
the listening slot through its quiet tick and enters the row's receive path:
any `AtRow` step of the slot at the device MTU is the take's result. The
segment is a <SYN>, which the confirm hook never seats (RFC 4987 §3.6), at any
key. -/
theorem take_listen_room {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (syn : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true)
    (device : deviceMtu ≠ 0#u32) :
    ∃ (eff : U64) (start clocked : Tcp M Bf Rn Rw Ow)
      (back : Option (conn.Conn Bf Rn) → Rw) (sg : arrive.Seg) (ends : conn.Ends)
      (present : Bool) (echo : U32),
      let stepped : conn.Conn Bf Rn := { row with now := eff }
      eff.val = max host.clock.val (callTime now) ∧
      TcpRowsEquiv mem start { host with clock := eff } ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut clocked.rows slot =
        ok (some stepped, back) ∧
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu =
        Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present echo ∧
      clocked.reports_owed = start.reports_owed ∧ clocked.advice_owed = start.advice_owed ∧
      clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length ∧
      (∀ r s', TcpLayerTakeGeneral.AtRow mem clocked slot net bytes decoded sg ce eff deviceMtu r s' →
        Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu = ok (r, s')) := by
  obtain ⟨wire, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have raw : Received (netOf net) (tcpOcts bytes.val) (.accept wire) := by
    cases net <;> exact received
  have read := selected
  obtain ⟨_, _, _, read⟩ := read
  obtain ⟨eff, clock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  let start : Tcp M Bf Rn Rw Ow := { host with clock := eff }
  have startRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows slot =
      ok (some row) := read
  have startFind : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    TcpLayerTopDataTake.find_for_congr mem host start net _ _ rfl (fun _ => rfl) _ find
  obtain ⟨_, first, readFirst, writeFirst⟩ := laws.rows.1 start.rows slot
  rw [startRead] at readFirst
  obtain rfl := ok_inj readFirst
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let clocked : Tcp M Bf Rn Rw Ow := { start with rows := first (some stepped) }
  obtain ⟨postCount, postRows⟩ := laws.rows.2.1 start.rows slot row first writeFirst stepped
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, postCount, ?_, ?_, rfl, rfl, rfl⟩
    · intro j different
      exact (postRows j).trans (ite_eq_right different)
    · exact (postRows slot).trans (ite_eq_left rfl)
  obtain ⟨_, second, readSecond, writeSecond⟩ := laws.rows.1 clocked.rows slot
  rw [update.at_row] at readSecond
  obtain rfl := ok_inj readSecond
  have clockedRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row clocked.rows slot =
      ok (some stepped) := update.at_row
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have wake := ((rows.slot_wf slot row selected).listener state).1
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [ClosingTimerInactive, state])).2
  have clockBound := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · rename_i notLater
      exact UScalar.eq_of_val_eq (Nat.le_antisymm clockBound (Nat.le_of_not_gt notLater))
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · simp [rel.host_queue.reports_owed_sound h slot row selected]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · simp [rel.host_queue.advice_owed_sound h slot row selected]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, clocked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row first writeFirst
      (by rw [wake]; simp) (by rw [twFar]; simp) (by change row.state ≠ .Closed; rw [state]; exact conn.State.noConfusion)]
    simp only [rowNow, reportFlag, adviceFlag, stepped, clocked]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := raw.2.2.2.1
    rw [← raw.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (raw.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  obtain ⟨ends, endsRead, _, _, _⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have deviceRead : host.device_mtu = deviceMtu := rel.clock_inv.device_mtu_eq
  have wireSyn : wire.header.flags.syn = true := by rw [header]; exact syn
  have takeEq : Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu =
      Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu := by
    obtain ⟨-, b, hb, hsynb⟩ := TcpLayerListenMtu.syn_byte_of_received raw wireSyn
    rw [TcpEffect.Tcp.take_with_mtu_general mem host net bytes sy ce now host.device_mtu
      (by rw [deviceRead]; exact device) (Or.inr ⟨b, hb, hsynb⟩), deviceRead]
  have roomAfter : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by
    rw [update.owed, update.owed_len]
    exact room
  refine ⟨eff, start, clocked, second, sg, ends, present, echo, effVal, tcpRowsEquiv_refl mem _,
    update, writeSecond, takeEq, segRead, endsRead, stamps, rfl, rfl, roomAfter, ?_⟩
  intro r s' atRow
  exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept clock decode segRead (by rwa [flags])
    (.row startFind tick (TcpLayerCookieQuiet.open_cookie_listener_quiet mem clockedRead
      (TcpLayerCookieQuiet.quiet_of_syn (by rw [flags]; exact syn))) atRow))

/-- The listener restored after a zero-MSS accept keeps the LISTEN row's listener port:
`accept_syn` and `listen_again` keep the row's binding. -/
theorem listener_keeps_port {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row accepted restored listener : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sp : fictionet_proto_tcp.segment.Permitted} {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {offset : U32} {mask : U8}
    (accepts : user.Conn.accept_syn_with_mtu bR bM eR eM { row with now := eff } mss ws sp sg ends eff
      deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with
          ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    listener.listener_port = row.listener_port := by
  have kept : TcpLayerOuter.Has row.bound row.listener_port none row.send_cold.iw_sent accepted := by
    refine (TcpLayerOuter.user_Conn_accept_syn_with_mtu_out _ _ _ _ _ _ _ _ _ _ _ _ ?_).run _ accepts
    exact ⟨rfl, rfl, fun _ h => (nomatch h), Or.inl rfl⟩
  have again : TcpLayerOuter.Has row.bound row.listener_port none row.send_cold.iw_sent restored := by
    refine (TcpLayerOuter.arrive_Conn_listen_again_out _ _ _ _ _ ?_).run _ restore
    exact ⟨kept.1, kept.2⟩
  rw [shape]
  exact again.2.1

/-- The listener restored after a zero-MSS accept records no end and is released as the LISTEN
row is. -/
theorem listener_unended {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row accepted restored listener : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sp : fictionet_proto_tcp.segment.Permitted} {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {offset : U32} {mask : U8} (quiet : row.incarnation.ended = none)
    (accepts : user.Conn.accept_syn_with_mtu bR bM eR eM { row with now := eff } mss ws sp sg ends eff
      deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with
          ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    listener.incarnation.ended = none ∧ listener.orphaned = row.orphaned := by
  obtain ⟨end_, owner⟩ :=
    TcpLayerOuter.accept_syn_with_mtu_no_end (c := { row with now := eff }) quiet accepts
  have again := TcpLayerOuter.Out.no_end
    (c := { accepted with incarnation.send_cold := { accepted.send_cold with
      ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } })
    (TcpLayerOuter.arrive_Conn_listen_again_out bR bM eR eM _) end_ restore
  rw [shape]
  exact ⟨again.1, again.2.trans owner⟩

/-- A rejected SYN can replace the listener's native row while the
application record, listening address, and settings stay the same. -/
theorem rowMatchesInc_listener_replacement {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {history : List (CallsEv Msg)} {nm : Nat} {old row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE history nm old inc)
    (oldListen : old.state = .Listen) (listening : row.state = .Listen)
    (sameBound : row.bound = old.bound) (samePort : row.ends.local_port = old.ends.local_port)
    (sameListener : row.listener_port = old.listener_port)
    (sameSettings : row.settings = old.settings) (sameOpen : row.opened = old.opened)
    (sameProbe : row.retrans.probe_at = old.retrans.probe_at)
    (unended : old.incarnation.ended = none →
      row.incarnation.ended = none ∧ row.orphaned = old.orphaned) :
    RowMatchesInc deviceMtu lwB lwE history nm row inc := by
  have clean := matched.listen_sync oldListen
  have empty := clean.2.2.1
  have noTuple : ¬ HasFourTuple row.state := by
    rw [listening]
    exact id
  refine TcpLayerTopFrame.rowMatchesInc_of_noTuple noTuple fun f gated off => ?_
  rw [listening] at off
  cases f <;> try (first | exact absurd gated (by decide) | exact absurd off (by decide))
  all_goals dsimp only [TcpLayerTopFrame.Fld.holds]
  case in_names => exact matched.in_names
  case not_ended => exact matched.not_ended
  case passive_binding_sync =>
    show (listens inc.log = true → ∃ p, row.listener_port = some p ∧
        awaitsAt nm (toHostLog history) = some ⟨boundToAddr row.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens inc.log = false → row.listener_port = none)
    rw [sameListener, sameBound]
    exact matched.passive_binding_sync
  case not_awaiting_rst => exact matched.not_awaiting_rst
  case not_pending_abort => exact matched.not_pending_abort
  case no_abort_call => exact matched.no_abort_call
  case no_owed_rst => exact matched.no_owed_rst
  case no_pending_obl => exact matched.no_pending_obl
  case our_syns_ws => exact matched.our_syns_ws
  case path_room => exact matched.path_room
  case stream_closed => exact matched.stream_closed
  case sent_le_now => exact fun _ _ => by rw [empty]; rfl
  case phase_eq =>
    rw [matched.phase_eq]
    unfold rowPhase
    rw [oldListen, listening]
  case listening_eq => rw [matched.listening_eq, oldListen, listening]
  case listen_sync => exact fun _ => by rw [sameBound, samePort]; exact clean
  case settings_sync =>
    simp only [conn.Conn.nagle, conn.Conn.keep_alive_ms, conn.Conn.user_timeout_ms,
      conn.Conn.tos, conn.Conn.hop_limit, sameSettings, sameOpen]
    exact matched.settings_sync
  case settings_reads =>
    simp only [sameSettings]
    exact matched.settings_reads
  case probe_at_sync =>
    exact TcpLayerTopFrame.probeAt_far
      (sameProbe.trans (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync oldListen))
      (fun hf _ => by rw [listening] at hf; exact hf.elim)
  case release_orphaned =>
    have kept := matched.release_orphaned
    have noRelease := TcpLayerLogReleased.releasedIn_false_of_noRelease
      (fun e he t h => by have hok := clean.2.2.2.2.1 e he; subst h; simp [UserCall.isSetting] at hok)
    exact ⟨fun given => (Bool.false_ne_true (noRelease.symm.trans given)).elim,
      (unended kept.2).1⟩

/-- The row from rejecting the provisional SYN meets the listener slot
invariant for the original application record. -/
theorem listener_slot_wf_after_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log) (notBefore : NotBeforeInv deviceMtu mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port)
    (accepts : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    TcpLayerTopCloseFrame.SlotWf laws config deviceMtu cs log slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have acceptedFacts := accept_syn_row_wf rows notBefore selected listening accepts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _⟩ :=
    accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, keepSettings, _⟩ := accept_syn_with_mtu_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, restoreRun, layout, _, wake, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  rw [restore] at restoreRun
  obtain rfl := ok_inj restoreRun
  obtain ⟨_, inc, historical, oldMatches, oldGen⟩ :=
    (rows.slot_wf slot row selected).listener listening
  have newState : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have sameOwner : slotRecordId slot listener = slotRecordId slot row := by simp [slotRecordId, newGen]
  have matched := rowMatchesInc_listener_replacement
    (unended := fun quiet => listener_unended quiet accepts restore shape)
    (sameListener := listener_keeps_port accepts restore shape) oldMatches listening newState
    (by rw [shape, layout]; exact bound)
    (by rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port)
    (by rw [shape, layout]; exact keepSettings)
    (by rw [shape, layout]; exact opened)
    (by rw [shape, layout]; exact accept_syn_with_mtu_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts (TcpLayerTopFrame.probeAt_listen_far oldMatches.probe_at_sync listening))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear acceptedFacts.recvRing
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear acceptedFacts.sendRing
  · rw [shape, layout]; exact acceptedFacts.receiveCapacity
  · rw [shape, layout]; exact acceptedFacts.sendCapacity
  · rw [shape, layout]; exact acceptedFacts.earlyCapacity
  · rw [shape, layout]; exact acceptedFacts.sackedCapacity
  · rw [shape, layout]; exact acceptedFacts.sackBoard
  · rw [shape, layout]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) accepted.early _ _ _ rfl
  · rw [shape, layout]; exact acceptedFacts.ackDelay
  · rw [shape, layout]; exact Nat.zero_le _
  · rw [shape, layout]; exact acceptedFacts.keepAliveBound
  · rw [shape, layout]; exact acceptedFacts.userTimeoutBound
  · rw [shape, layout, keepSettings]; exact (rows.slot_wf slot row selected).keep_alive_intvl_ms_ok
  · rw [shape, layout, keepSettings]; exact (rows.slot_wf slot row selected).keep_alive_probes_ok
  · rw [shape, layout]; exact acceptedFacts.idlePolicy
  · rw [newState]; exact conn.State.noConfusion
  · intro _
    rw [sameOwner]
    exact ⟨by rw [shape]; exact wake, inc, historical, matched, by rwa [newGen]⟩
  · rw [newState]; exact False.elim
  · rw [shape, layout]; exact FlightSlotWf.of_cleared _ _ _ _ _ _
  · rw [shape, layout]
    have counted := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_none_counted accepts
    exact fun _ => counted
  · rw [shape, layout]; exact fun _ => rfl

/-- Every row-local obligation still holds after the rejected SYN
returns the selected slot to LISTEN. -/
theorem listener_slot_inv_after_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log) (notBefore : NotBeforeInv deviceMtu mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener)
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs log host.clock
      host.reports_owed host.advice_owed slot row) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs log host.clock
      host.reports_owed host.advice_owed slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨_, _, reset, advice, shift, window, timers, r2⟩ :
      accepted.state = .SynReceived ∧ accepted.generation = row.generation ∧
      accepted.reset = .None ∧ accepted.retrans.negative_advice_owed = false ∧
      tcpShiftFor ((bufLaw laws).view accepted.recv_buffer.storage).length =
        tcpShiftFor config.receive_bytes.val ∧
      accepted.recv.edge.val - accepted.recv.next.val ≤ 1073741824 ∧
      AcceptedSynTimers accepted ∧ accepted.retrans.r2_syn_ms = 180000#u64 := by
    have facts := accept_syn_row_wf rows notBefore selected listening accepts
    exact ⟨facts.state, facts.generation, facts.reset, facts.noAdvice,
      facts.receiveStorageShift, facts.receiveWindow, facts.timers, facts.synR2⟩
  obtain ⟨actual, actualRun, _, gen, endpoints, bound, now, _, _, _, _, _, _, reports, acceptedIss,
      acceptedUna, _, acceptedMax, _⟩ :=
    accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_mtu_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, noReopen, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  rw [restore] at actualRestore
  obtain rfl := ok_inj actualRestore
  have wf := listener_slot_wf_after_zero_mss rows notBefore selected listening port accepts restore shape
  have state : listener.state = .Listen := by rw [shape, layout]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact gen
  have flight : listener.send.una = listener.send.max := by
    rw [shape, layout]; exact acceptedUna.trans acceptedMax.symm
  have owner : slotRecordId slot listener = slotRecordId slot row := by simp [slotRecordId, newGen]
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]
    exact (congrArg conn.Ends.local_port endpoints).trans port
  have quiet : row.incarnation.ended = none := by
    obtain ⟨_, _, _, m, _⟩ := (rows.slot_wf slot row selected).listener listening
    exact m.release_orphaned.2
  have oldActive (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs log slot listener inc) :
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs log slot row inc := by
    obtain ⟨_, latest, matched⟩ := this
    rw [owner] at latest matched
    exact ⟨by rw [listening]; exact conn.State.noConfusion, latest,
      rowMatchesInc_listener_replacement
        (unended := fun _ => ⟨quiet, (listener_unended quiet accepts restore shape).2.symm⟩)
        (sameListener := (listener_keeps_port accepts restore shape).symm) matched state listening
        (by rw [shape, layout]; exact bound.symm) newPort.symm
        (by rw [shape, layout]; exact settings.symm)
        (by rw [shape, layout]; exact opened.symm)
        (by rw [shape, layout]; exact (accept_syn_with_mtu_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts (by obtain ⟨_, _, _, m, _⟩ := (rows.slot_wf slot row selected).listener listening; exact TcpLayerTopFrame.probeAt_listen_far m.probe_at_sync listening)).symm)⟩
  have noProto (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs log slot listener inc) :
      inc.proto = [] := (this.2.2.listen_sync state).2.2.1
  have rtConfig := timers.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rtFloor := timers.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sameNextRtt : listener.next_rtt_config = row.next_rtt_config := by
    rw [shape, layout]
    change accepted.next_rtt_config = ({ row with now := eff }).next_rtt_config
    exact TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_next_rtt_config bR bM eR eM accepts
  refine
    { row_now_le := by rw [shape, layout]; rw [clock]; exact (congrArg UScalar.val now).le
      row_ecn_hold_clock := fun h => (noTuple h).elim
      row_fresh_isn := FreshIsnClock.of_no_four noTuple
      reports_owed_sound := fun h => by rw [shape, layout]; rw [reports]; exact old.reports_owed_sound h
      advice_owed_sound := fun _ => by rw [shape, layout]; exact advice
      toRowClauses := old.toRowClauses.frame [.coldMask, .coldTx, .coldRx, .state, .reset,
          .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
          .recvEdge, .recvStorage, .recvLen, .r2Syn, .ends, .tsOffset, .receiveShift, .scaling,
          .earlyLen, .offerTimestamps, .activeTsOffer, .stamps]
        (by row_same)
        (by
          row_rest
          case coldMaskSound =>
            exact cold
          case liveNoReset =>
            exact fun _ => by rw [shape, layout]; exact reset
          case liveNoCloseReport =>
            exact fun h => by
              rw [shape, layout]; rw [reports]
              exact old.live_no_close_report (by rw [listening]; exact conn.State.noConfusion)
          case estFinNone =>
            exact fun h => by rw [state] at h; cases h
          case closedFinNone =>
            exact fun h => by rw [state] at h; cases h
          case issLt =>
            rw [shape, layout]
            show accepted.send.iss.val < _
            rw [acceptedIss]; have := seq.CYCLE_val; omega
          case estRecvFin =>
            exact fun h => by rw [state] at h; cases h
          case rxShiftEq =>
            rw [shape, layout]; exact shift
          case retransLimitsWf =>
            rw [shape, layout]; exact r2
          case synUnaIssSync =>
            exact fun h => (noTuple h).elim
          case tsOffsetSync =>
            exact fun h => (noTuple h).elim
          case receiveShiftSync =>
            exact fun h => (noTuple h).elim
          case preSyncClean =>
            refine ⟨?_, ?_, ?_⟩
            · intro h
              rw [state] at h
              cases h
            · intro _
              rw [shape, layout]
              exact ⟨rfl, rfl, rfl, window⟩
            · intro h
              rw [state] at h
              cases h
          case sendMaxLeBuf =>
            exact fun h => (noTuple h).elim)
      slot_wf := wf
      reopen_saved_sync := fun _ _ h => by rw [shape, layout] at h; rw [noReopen] at h; cases h
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := ?_
      time_wait_exact := fun _ _ h => by rw [state] at h; cases h
      time_wait_only := fun _ => by rw [shape, layout]; simp [conn.Timers.NONE_eq]
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := by rw [shape, layout]; exact ⟨rtConfig, rtFloor⟩
      timers_wake_eq := by rw [shape, layout]; simp [conn.Timers.NONE_eq]
      owed_conn_replies := fun inc h owed => by rw [noProto inc h] at owed; exact (owed rfl).elim
      active_open_syn_due := fun _ _ h => by rw [state] at h; cases h
      ack_deadline_armed := fun inc _ _ h found => by rw [noProto inc h] at found; simp at found
      unacked_rto_armed := fun inc _ h found => by rw [noProto inc h] at found; cases found
      unacked_retransmit_armed := fun _ _ outstanding => by
        rw [flight] at outstanding; exact absurd outstanding (Nat.lt_irrefl _)
      zwp_armed := fun _ _ _ _ nonempty => by rw [shape, layout] at nonempty; exact (Nat.lt_irrefl 0 nonempty).elim
      window_waits := fun _ active => .of_opening active.2.2 (.inl state)
      fin_queued_progress := ?_
      fin_queued_ready := ?_
      text_kept := fun _ _ => .of_empty (by rw [shape, layout]; rfl)
      resend_kept := fun _ _ => .of_state (by rw [state]; nofun)
      unsent_progress := fun _ _ h => (noTuple h).elim
      pending_reset_tracked := fun h => by rw [shape, layout] at h; exact (h reset).elim
      pending_report_pullable := fun inc h pending => by
        have pullable := old.pending_report_pullable inc (oldActive inc h) pending
        exact ⟨by rw [shape, layout]; rw [reports]; exact pullable.1, pullable.2⟩ }
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE_eq] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE_eq] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE_eq] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE_eq] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE_eq] at h
  · have ka : listener.keep_alive_at = seq.FAR := by rw [shape, layout]
    have ut : listener.user_timeout_at = seq.FAR := by rw [shape, layout]
    have idle : listener.timers.idle = seq.FAR := by rw [shape, layout]; simp [conn.Timers.NONE_eq]
    have owe : listener.keep_alive_owed = conn.KeepAlive.No := by rw [shape, layout]
    refine ⟨by rw [idle, ka, ut]; simp, fun _ => owe, fun _ => ⟨ka, ut, owe⟩, fun _ => ?_,
      KaOwedDue.of_no owe⟩
    simp [ka, ut, keepAliveDeadline, userTimeoutDeadline, state]
  · intro _ _ h
    rw [shape, layout] at h
    cases h
  · intro _ _ h
    rw [shape, layout] at h
    cases h

/-- Install the actually restored listener in the same record after the
host reply is recorded. -/
theorem replace_listener_after_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key cookieKey deviceMtu next log events := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
  have slotFacts := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows notBefore due selected
  have newFacts := listener_slot_inv_after_zero_mss rows notBefore selected listening port clock
    accepts restore shape cold slotFacts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _, _, _, _, _, _, reset, report, _⟩ :=
    accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_mtu_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, noFloor, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  rw [restore] at actualRestore
  obtain rfl := ok_inj actualRestore
  have state : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have newBound : listener.bound = row.bound := by rw [shape, layout]; exact bound
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]
    exact (congrArg conn.Ends.local_port endpoints).trans port
  have newReset : listener.reset = row.reset := by rw [shape, layout]; exact reset
  have newReports : listener.reports = row.reports := by rw [shape, layout]; exact report
  have newPending : rowPendingReports listener = rowPendingReports row := by
    unfold rowPendingReports
    rw [newReports]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  refine (TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_unreopened
    (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [state]; intro h0; cases h0))
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc matched => ?_) (fun _ => ?_)
    (Or.inr ⟨by rw [shape, layout]; exact noFloor, by rw [listening]; exact conn.State.noConfusion⟩)).1
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h
    exact (h clear).elim
  · exact rowMatchesInc_listener_replacement
      (unended := fun quiet => listener_unended quiet accepts restore shape)
      (sameListener := listener_keeps_port accepts restore shape) matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
      (by rw [shape, layout]; exact accept_syn_with_mtu_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync listening))
  · simpa only [update.clock, reports, advice] using newFacts

end TcpLayerTopHandshakeArriveListenSyn
