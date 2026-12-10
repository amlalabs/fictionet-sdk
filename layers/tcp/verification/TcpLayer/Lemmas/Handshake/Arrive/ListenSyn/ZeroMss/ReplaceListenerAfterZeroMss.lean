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
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # TcpLayerTopHandshakeArriveListenSyn: a listener's reply to a SYN with a zero MSS, and the listener kept -/

/-- The first decoded MSS is a wire option. If that option leaves no room
under the listener's current Timestamp offer, the listener may reset the SYN. -/
theorem listen_zero_mss_reply_ok {B E : Type}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (incoming : Arrival) (reply : Segment) (offer : Bool)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (options : TcpSegmentRfc.Rep decoded.options incoming.segment.options)
    (offerRead : row.settings.offer_timestamps = offer)
    (admitted : discardsSyn incoming = false)
    (unicast : discardsBroadcast incoming = false)
    (syn : incoming.segment.header.flags.syn = true)
    (rst : incoming.segment.header.flags.rst = false)
    (noFin : incoming.segment.header.flags.fin = false)
    (reset : RstFormOk incoming.segment reply) :
    ListenOk offer incoming (.reply reply) true := by
  refine ⟨admitted, unicast, rst, Or.inr ⟨syn, Or.inr noFin, ?_⟩, reset⟩
  have timestamps : decoded.options.timestamps.isSome = !incoming.segment.tsValues.isEmpty := by
    have present := congrArg Option.isSome options.ts
    simp only [Option.isSome_map] at present
    change decoded.options.timestamps.isSome = incoming.segment.tsValues.head?.isSome at present
    rw [present]
    cases incoming.segment.tsValues <;> rfl
  unfold ListenSynMssUsable at rejected
  rw [offerRead, timestamps] at rejected
  cases mss : decoded.options.mss with
  | none =>
    rw [mss] at rejected
    exact (rejected rfl).elim
  | some m =>
    have firstMss := options.mss
    rw [mss] at firstMss
    have member : m.val ∈ incoming.segment.mssValues :=
      List.mem_of_mem_head? firstMss.symm
    unfold noSendRoom
    apply List.any_eq_true.mpr
    refine ⟨m.val, member, ?_⟩
    change decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty)) = true
    rw [mss] at rejected
    change decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty)) ≠ false at rejected
    cases read : decide (m.val + 20 ≤ synHdrSize (offer && !incoming.segment.tsValues.isEmpty))
    · exact (rejected read).elim
    · rfl

variable {M Bf Rn Rw Ow : Type}

/-- A selected passive listener with queue space rejects a zero-MSS SYN
through the native reset and places the actual response in the owed ring. -/
theorem take_listener_zero_mss_with_room {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (host clocked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now eff : U64) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (wire : Segment) (slot : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wouldReset present : Bool) (echo : U32)
    (take : TcpLayerTopHandshakeTakeRow.TakeOut mem laws host net bytes sy ce now eff decoded sg
      slot clocked row back ends wouldReset present echo)
    (endsRead : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (room : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length)
    (capacity : ((owedLaw laws).view clocked.owed).length ≤ Usize.max / 2)
    (start : clocked.owed_start.val < ((owedLaw laws).view clocked.owed).length)
    (rowTime : row.now.val ≤ eff.val) (wake : row.timers.wake = seq.FAR)
    (listening : row.incarnation.state = .Listen) (passive : row.incarnation.opened = .Passive)
    (_ordinary : row.reopen.from_tw = false)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (stamps : sg.stamps = decoded.options.timestamps.map (fun timestamp => (timestamp.value, timestamp.echo)))
    (flags : wire.header.flags = Flags.ofNat sg.flags.val)
    (sequence : wire.header.seq = UInt32.ofNat sg.seq.val)
    (text : sg.text.val = wire.data.length) (textBound : sg.text.val < 4294967296)
    (noRst : wire.header.flags.rst = false) (noAck : wire.header.flags.ack = false)
    (syn : wire.header.flags.syn = true) (noFin : wire.header.flags.fin = false) :
    ∃ (next : Tcp M Bf Rn Rw Ow) (listener : conn.Conn Bf Rn) (ack : U32) (item : Owed),
      Tcp.take_general mem host net bytes sy ce now = ok (.Row slot, next) ∧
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
        user.Conn.accept_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok accepted ∧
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
    accept_syn_spec bR bM eR eM (bufLaw laws) atClock decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff
  have chosen := accept_syn_with_estimator_spec bR bM eR eM (bufLaw laws) atClock accepted
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening acceptedRun
  obtain ⟨_, _, settings, _⟩ := chosen
  have opened := TcpLayerTopHandshakeConnOps.accept_syn_opened bR bM eR eM (bufLaw laws)
    atClock accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff acceptedRun
  have zero : accepted.agreed.send_mss = 0#u64 := by
    unfold ListenSynMssUsable at rejected
    cases mss : decoded.options.mss with
    | none =>
      rw [mss] at rejected
      exact (rejected rfl).elim
    | some value =>
      rw [mss] at rejected
      change decide (value.val + 20 ≤
        synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome)) ≠ false at rejected
      have small : value.val + 20 ≤
          synHdrSize (row.settings.offer_timestamps && decoded.options.timestamps.isSome) := by
        by_contra notSmall
        exact rejected (decide_eq_false notSmall)
      rw [mss] at acceptedRun
      apply accept_syn_zero_of_header bR bM eR eM (bufLaw laws) atClock accepted value
        decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening _ acceptedRun
      rw [stamps, Option.isSome_map]
      exact small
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
    obtain ⟨c', run', facts⟩ := TcpLayerTopHandshakeConnOps.accept_syn_spec bR bM eR eM (bufLaw laws)
      atClock decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
    rw [acceptedRun] at run'
    rw [TcpLayerArrive.ok_inj run']
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩ := facts
    exact empty
  obtain ⟨listener, returned, state, keepSettings, keepClock, keepGen, keepBound, keepReports,
      keepEnds, _, listenerWake, cold, _, restored, mask, restoreRun, restoredShape, clearDeferred⟩ :=
    listen_zero_mss_readback bR bM eR eM atClock accepted clocked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff offset (.ResetAck ack)
      rstBit ackBit synBit finBit offsetRun acceptedRun acceptedState (opened.trans passive)
      zero acceptedEmpty resetRun
  have step :
      arrive_row_with bR bM eR eM row clocked.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) eff =
          ok (.ResetAck ack, listener) := by
    simp only [TcpEffect.arrive_row_with_eq]
    have current : (if eff > row.now then ok eff else ok row.now) = ok eff := by
      split
      · rfl
      · rename_i notLater
        exact congrArg Result.ok (UScalar.eq_of_val_eq (Nat.le_antisymm rowTime (Nat.le_of_not_gt notLater)))
    have idle : seq.reached row.incarnation.timers.wake eff = ok false := by
      rw [wake]; exact TcpLayerTier1.reached_far _
    simp only [current, bind_ok, idle, Bool.false_eq_true, ↓reduceIte, listening, endsRead]
    exact returned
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
  have done := (take.2 (fun full => notFull full.1) (.ResetAck ack) listener 0#u8 none step
    ⟨fun _ => ⟨rfl, rfl⟩, fun states => (states.2 state).elim⟩).2 next notNone
    (by rw [listenZero]; exact enqueue)
  exact ⟨next, listener, ack, item, done, written, state, keepSettings.trans settings,
    keepClock.trans clock, keepGen.trans generation, keepBound.trans bound, keepReports.trans reports,
    keepEnds.trans endpoints, listenerWake, cold, len, stored, itemEnds, itemSeq, itemAck, itemFlags,
    itemPresent, itemValue, itemEcho, ackValue, resetRun,
    accepted, restored, offset, mask, acceptedRun, restoreRun, restoredShape, clearDeferred, enqueue⟩

/-- With room for a reply, the ordinary selector keeps the listening slot
through its quiet tick and enters the native receive path. -/
theorem take_listen_room {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey host log events)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    [noCookie : NoCookieKey cookieKey] :
    ∃ (eff : U64) (start clocked : Tcp M Bf Rn Rw Ow)
      (back : Option (conn.Conn Bf Rn) → Rw) (sg : arrive.Seg) (ends : conn.Ends)
      (present : Bool) (echo : U32),
      let stepped : conn.Conn Bf Rn := { row with now := eff }
      eff.val = max host.clock.val (callTime now) ∧
      TcpRowsEquiv mem start { host with clock := eff } ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut clocked.rows slot =
        ok (some stepped, back) ∧
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = Tcp.take_general mem start net bytes sy ce eff ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present echo ∧
      clocked.reports_owed = start.reports_owed ∧ clocked.advice_owed = start.advice_owed ∧
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy ce eff eff decoded sg
        slot clocked stepped back ends false present echo := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨wire, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have raw : Received (netOf net) (tcpOcts bytes.val) (.accept wire) := by
    cases net <;> exact received
  have read := selected
  obtain ⟨_, _, _, read⟩ := read
  have notEstablished : ∀ i r, Tcp.find_for mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem host i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, atRow⟩ := atRow
    obtain rfl := Option.some.inj (ok_inj (read.symm.trans atRow))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded wire rel notEstablished raw header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have clockEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have fields := equiv
  obtain ⟨owed, _, len, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows, _⟩ := fields
  have startRead := (startRows slot).trans read
  have startFind := TcpLayerTopDataTake.find_for_congr mem host start net _ _ startCount startRows _ find
  obtain ⟨_, first, readFirst, writeFirst⟩ := laws.rows.1 start.rows slot
  rw [startRead] at readFirst
  obtain rfl := ok_inj readFirst
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let clocked : Tcp M Bf Rn Rw Ow := { start with rows := first (some stepped) }
  obtain ⟨postCount, postRows⟩ := laws.rows.2.1 start.rows slot row first writeFirst stepped
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, postCount, ?_, ?_, rfl⟩
    · intro j different
      exact (postRows j).trans (ite_eq_right different)
    · exact (postRows slot).trans (ite_eq_left rfl)
  obtain ⟨_, second, readSecond, writeSecond⟩ := laws.rows.1 clocked.rows slot
  rw [update.at_row] at readSecond
  obtain rfl := ok_inj readSecond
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
    · simp [rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · simp [rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, clocked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row first writeFirst
      (by rw [wake]; simp) (by rw [twFar]; simp) (by change row.state ≠ .Closed; rw [state]; exact conn.State.noConfusion)]
    simp only [rowNow, reportFlag, adviceFlag, stepped, clocked]
  have startClock : start.clock = eff := startClock
  have sameClock : ({ start with clock := eff } : Tcp M Bf Rn Rw Ow) = start := by
    rw [← startClock]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) :=
    TcpLayerStepClock.step_clock_at_clock mem startClock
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
  have notFull : clocked.owed_len ≠ Slice.len ((owedLaw laws).view clocked.owed) := by
    intro full
    have fullLen := congrArg UScalar.val full
    rw [Slice.len_val, update.owed, update.owed_len, owed, len] at fullLen
    exact (Nat.ne_of_lt room) fullLen
  have startNoKey : start.cookies = none := equiv.cookies.trans (TcpLayerTopInv.ClockInv.cookies_none_of rel.clock_inv rfl :)
  refine ⟨eff, start, clocked, second, sg, ends, present, echo, effVal, equiv, update,
    writeSecond, takeEq, segRead, endsRead, stamps, rfl, rfl, ?_⟩
  exact TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws start net bytes sy ce eff eff
    decoded sg slot clocked stepped second ends false present echo (by rwa [sameClock]) decode
    segRead (by rwa [flags]) stamps (by rwa [sameClock]) (by rwa [sameClock]) writeSecond
    (by change row.state ≠ .TimeWait; rw [state]; exact conn.State.noConfusion) endsRead
    (fun full => (notFull full).elim) (fun full => (notFull full).elim)

/-- The listener restored after a zero-MSS accept keeps the LISTEN row's listener port:
`accept_syn` and `listen_again` keep the row's binding. -/
theorem listener_keeps_port {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row accepted restored listener : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sp : fictionet_proto_tcp.segment.Permitted} {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {offset : U32} {mask : U8}
    (accepts : user.Conn.accept_syn bR bM eR eM { row with now := eff } mss ws sp sg ends eff =
      ok accepted)
    (restore : arrive.Conn.listen_again bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with
          ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    listener.listener_port = row.listener_port := by
  have kept : TcpLayerOuter.Has row.bound row.listener_port accepted := by
    refine (TcpLayerOuter.user_Conn_accept_syn_out _ _ _ _ _ _ _ _ _ _ _ ?_).run _ accepts
    exact ⟨rfl, rfl⟩
  have again : TcpLayerOuter.Has row.bound row.listener_port restored := by
    refine (TcpLayerOuter.arrive_Conn_listen_again_out _ _ _ _ _ ?_).run _ restore
    exact ⟨kept.1, kept.2⟩
  rw [shape]
  exact again.2

/-- A rejected SYN can replace the listener's native row while the
application record, listening address, and settings stay the same. -/
theorem rowMatchesInc_listener_replacement {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {history : List (CallsEv Msg)} {nm : Nat} {old row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE history nm old inc)
    (oldListen : old.state = .Listen) (listening : row.state = .Listen)
    (sameBound : row.bound = old.bound) (samePort : row.ends.local_port = old.ends.local_port)
    (sameListener : row.listener_port = old.listener_port)
    (sameSettings : row.settings = old.settings) (sameOpen : row.opened = old.opened)
    (sameProbe : row.retrans.probe_at = old.retrans.probe_at) :
    RowMatchesInc lwB lwE history nm row inc := by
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
  case release_orphaned =>
    intro h
    rw [TcpLayerLogReleased.releasedIn_false_of_noRelease
      (fun e he t h => by have hok := clean.2.2.2.2.1 e he; subst h; simp [UserCall.isSetting] at hok)] at h
    cases h

/-- The row from rejecting the provisional SYN meets the listener slot
invariant for the original application record. -/
theorem listener_slot_wf_after_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key cookieKey host cs log) (notBefore : NotBeforeInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    TcpLayerTopCloseFrame.SlotWf laws config cs log slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have acceptedFacts := accept_syn_row_wf rows notBefore selected listening accepts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, keepSettings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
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
    (sameListener := listener_keeps_port accepts restore shape) oldMatches listening newState
    (by rw [shape, layout]; exact bound)
    (by rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port)
    (by rw [shape, layout]; exact keepSettings)
    (by rw [shape, layout]; exact opened)
    (by rw [shape, layout]; exact accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far oldMatches.probe_at_sync listening))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Every row-local obligation still holds after the rejected SYN
returns the selected slot to LISTEN. -/
theorem listener_slot_inv_after_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key cookieKey host cs log) (notBefore : NotBeforeInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener)
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey cs log host.clock
      host.reports_owed host.advice_owed slot row)
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey cs log host.clock
      host.reports_owed host.advice_owed slot listener := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
  obtain ⟨actual, actualRun, _, gen, endpoints, bound, now, _, _, _, _, _, _, reports, _,
      acceptedUna, _, acceptedMax, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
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
  have oldActive (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot listener inc) :
      TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot row inc := by
    obtain ⟨_, latest, matched⟩ := this
    rw [owner] at latest matched
    exact ⟨by rw [listening]; exact conn.State.noConfusion, latest,
      rowMatchesInc_listener_replacement
        (sameListener := (listener_keeps_port accepts restore shape).symm) matched state listening
        (by rw [shape, layout]; exact bound.symm) newPort.symm
        (by rw [shape, layout]; exact settings.symm)
        (by rw [shape, layout]; exact opened.symm)
        (by rw [shape, layout]; exact (accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (by obtain ⟨_, _, _, m, _⟩ := (rows.slot_wf slot row selected).listener listening; exact TcpLayerTopFrame.probeAt_listen_far m.probe_at_sync listening)).symm)⟩
  have noProto (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot listener inc) :
      inc.proto = [] := (this.2.2.listen_sync state).2.2.1
  have rtConfig := timers.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rtFloor := timers.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sameNextRtt : listener.next_rtt_config = row.next_rtt_config := by
    rw [shape, layout]
    change accepted.next_rtt_config = ({ row with now := eff }).next_rtt_config
    exact TcpLayerTopHandshakeListenSynTrace.accept_syn_next_rtt_config bR bM eR eM accepts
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
      fin_queued_progress := ?_
      fin_queued_ready := ?_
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
    (rel : TcpTopRel mem laws config key cookieKey host log events)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey next log events := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
    accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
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
      (sameListener := listener_keeps_port accepts restore shape) matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
      (by rw [shape, layout]; exact accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync listening))
  · simpa only [update.clock, reports, advice] using newFacts

end TcpLayerTopHandshakeArriveListenSyn
