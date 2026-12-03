import TcpLayerTopHandshakeListenSynTrace
import TcpLayerStepClock
import TcpLayerCalls
import TcpLayerTopTimersEmitRow
import TcpLayerDispatch
import TcpLayerTopHandshakeTickTrace
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeSynRecvToListen
import TcpLayerTopRecoverableConnLogs
import TcpLayerTopDataRelOnTime
import TcpLayerTopCloseHelpers
import TcpLayerTopDataTake
import TcpLayerTopTimersTickFrame
import TcpLayerTopHandshakeArriveListenSynStep
import TcpLayerTopHandshakeArriveListenSynRowWf

/-! # TcpLayerTopHandshakeArriveListenSyn: a listener's reply to a SYN with a zero MSS, and the listener kept -/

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
open TcpLayerScoreboard (ok_inj bind_ok_inv)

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
    (reset : RstFormOk incoming.segment reply) :
    ListenOk offer incoming (.reply reply) := by
  refine ⟨admitted, unicast, rst, Or.inr ⟨syn, ?_⟩, reset⟩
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

/-- A selected passive listener with queue space rejects a zero-MSS SYN
through the native reset and places the actual response in the owed ring. -/
theorem take_listener_zero_mss_with_room
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (host clocked : Tcp M Bf Rn Rw Ow Ls)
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
    (ordinary : row.reopen.from_tw = false)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (stamps : sg.stamps = decoded.options.timestamps.map (fun timestamp => (timestamp.value, timestamp.echo)))
    (flags : wire.header.flags = Flags.ofNat sg.flags.val)
    (sequence : wire.header.seq = UInt32.ofNat sg.seq.val)
    (text : sg.text.val = wire.data.length) (textBound : sg.text.val < 4294967296)
    (noRst : wire.header.flags.rst = false) (noAck : wire.header.flags.ack = false)
    (syn : wire.header.flags.syn = true) :
    ∃ (next : Tcp M Bf Rn Rw Ow Ls) (listener : conn.Conn Bf Rn) (ack : U32) (item : Owed),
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
          { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored ∧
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
  obtain ⟨initFacts, _, settings, _⟩ := chosen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, reopen, _⟩ := initFacts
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
    have flag := (flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).rst = true at flag
    rw [← flags, noRst] at flag
    cases flag
  have ackBit : (sg.flags &&& arrive.ACK) = 0#u8 := by
    by_contra nonzero
    have flag := (flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by decide)).mp
      (by simp [nonzero])
    change (Flags.ofNat sg.flags.val).ack = true at flag
    rw [← flags, noAck] at flag
    cases flag
  have synBit : (sg.flags &&& arrive.SYN) != 0#u8 := by
    apply (flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by decide)).mpr
    change (Flags.ofNat sg.flags.val).syn = true
    rwa [← flags]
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
      keepEnds, _, listenerWake, cold, _, _, restored, mask, restoreRun, restoredShape, clearDeferred⟩ :=
    listen_zero_mss_readback bR bM eR eM atClock accepted clocked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff offset (.ResetAck ack)
      rstBit ackBit synBit offsetRun acceptedRun acceptedState (opened.trans passive)
      (by rw [reopen]; exact ordinary) zero acceptedEmpty resetRun
  have step :
      arrive_row_with bR bM eR eM row clocked.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce eff = ok (.ResetAck ack, listener) := by
    unfold arrive_row_with
    have current : (if eff > row.now then ok eff else ok row.now) = ok eff := by
      split
      · rfl
      · rename_i notLater
        exact congrArg Result.ok (UScalar.eq_of_val_eq (Nat.le_antisymm rowTime (Nat.le_of_not_gt notLater)))
    have idle : seq.reached row.incarnation.timers.wake eff = ok false := by
      unfold seq.reached
      rw [wake]
      simp
    simp only [current, bind_ok, idle, Bool.false_eq_true, ↓reduceIte, listening, endsRead]
    exact returned
  have notFull : clocked.owed_len ≠ Slice.len ((owedLaw laws).view clocked.owed) := by
    intro full
    have lengthEq := congrArg UScalar.val full
    rw [Slice.len_val] at lengthEq
    exact (Nat.ne_of_lt room) lengthEq
  let writesRow : Tcp M Bf Rn Rw Ow Ls :=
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
theorem take_listen_room
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow Ls} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length) :
    ∃ (eff : U64) (start clocked : Tcp M Bf Rn Rw Ow Ls)
      (back : Option (conn.Conn Bf Rn) → Rw) (sg : arrive.Seg) (ends : conn.Ends)
      (present : Bool) (echo : U32),
      let stepped : conn.Conn Bf Rn := { row with now := eff }
      eff.val = max host.clock.val now.val ∧
      TcpRowsEquiv mem start { host with clock := eff } ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut clocked.rows slot =
        ok (some stepped, back) ∧
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = Tcp.take_general mem start net bytes sy ce eff ∧
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present echo ∧
      clocked.reports_owed = start.reports_owed ∧ clocked.advice_owed = start.advice_owed ∧
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws start net bytes sy ce eff eff decoded sg
        slot clocked stepped back ends false present echo := by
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
  obtain ⟨owed, _, len, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ := fields
  have startRead := (startRows slot).trans read
  have startFind := TcpLayerTopDataTake.find_for_congr mem host start net _ _ startCount startRows _ find
  obtain ⟨_, first, readFirst, writeFirst⟩ := laws.rows.1 start.rows slot
  rw [startRead] at readFirst
  obtain rfl := ok_inj readFirst
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let clocked : Tcp M Bf Rn Rw Ow Ls := { start with rows := first (some stepped) }
  obtain ⟨postCount, postRows⟩ := laws.rows.2.1 start.rows slot row first writeFirst stepped
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem start clocked slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, postCount, ?_, ?_⟩
    · intro j different
      exact (postRows j).trans (ite_eq_right different)
    · exact (postRows slot).trans (ite_eq_left rfl)
  obtain ⟨_, second, readSecond, writeSecond⟩ := laws.rows.1 clocked.rows slot
  rw [update.at_row] at readSecond
  obtain rfl := ok_inj readSecond
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have wake := ((rows.slot_wf slot row selected).listener state).1
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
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
  have sameClock : ({ start with clock := eff } : Tcp M Bf Rn Rw Ow Ls) = start := by
    rw [← startClock]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    rw [TcpLayerStepClock.step_clock_ite]
    simp [startClock]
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
  refine ⟨eff, start, clocked, second, sg, ends, present, echo, effVal, equiv, update,
    writeSecond, takeEq, segRead, endsRead, stamps, rfl, rfl, ?_⟩
  exact TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws start net bytes sy ce eff eff
    decoded sg slot clocked stepped second ends false present echo (by rwa [sameClock]) decode
    segRead (by rwa [flags]) stamps (by rwa [sameClock]) (by rwa [sameClock]) writeSecond state endsRead
    (fun full => (notFull full).elim) (fun full => (notFull full).elim)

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
    (sameSettings : row.settings = old.settings) (sameOpen : row.opened = old.opened)
    (sameProbe : row.retrans.probe_at = old.retrans.probe_at) :
    RowMatchesInc lwB lwE history nm row inc := by
  have clean := matched.listen_sync oldListen
  have empty := clean.2.2.1
  have noTuple : ¬ HasFourTuple row.state := by
    rw [listening]
    exact id
  refine
    { in_names := matched.in_names
      not_ended := matched.not_ended
      not_awaiting_rst := matched.not_awaiting_rst
      not_pending_abort := matched.not_pending_abort
      no_abort_call := matched.no_abort_call
      no_owed_rst := matched.no_owed_rst
      no_pending_obl := matched.no_pending_obl
      sent_le_now := fun _ _ => by rw [empty]; rfl
      phase_eq := by
        rw [matched.phase_eq]
        unfold rowPhase
        rw [oldListen, listening]
      listening_eq := by rw [matched.listening_eq, oldListen, listening]
      listen_sync := fun _ => by rw [sameBound, samePort]; exact clean
      fin_in_closing := by rw [listening]; simp
      our_syns_ws := matched.our_syns_ws
      path_room := matched.path_room
      crossing_offers := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      syn_unacked_syn_acks := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      syn_ack_ts_offer := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      stream_closed := matched.stream_closed
      unacked_rx_le := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      settings_sync := by
        simp only [conn.Conn.nagle, conn.Conn.keep_alive_ms, conn.Conn.user_timeout_ms,
          conn.Conn.tos, conn.Conn.hop_limit, sameSettings, sameOpen]
        exact matched.settings_sync
      pair_eq := ?_
      syn_sent_syns := ?_
      syn_recv_passive := ?_
      syn_recv_reopened := ?_
      syn_recv_not_resumed := ?_
      syn_recv_crossing_offer := ?_
      syn_recv_listen_carried := ?_
      agreed_scaling_sync := ?_
      agreed_sack_sync := ?_
      repair_sack_sync := fun four => (noTuple four).elim
      live_sync := ?_
      state_sync := ?_
      fin_called_iff := ?_
      fin_sent_iff := ?_
      snd_sync := ?_
      unsent_syn_no_syns := ?_
      rcv_sync := ?_
      rx_ack_window_sync := ?_
      rx_urgent_sync := ?_
      agreed_sync := ?_
      ts_sync := ?_
      cong_sync := ?_
      cubic_sync := fun four => (noTuple four).elim
      ecn_sync := ?_
      owed_sync := ?_
      receive_mss_ok := ?_
      early_fin_below_edge := ?_
      syn_sent_edge := fun h => by rw [listening] at h; cases h
      syn_ack_ts_stamps := fun four => by rw [listening] at four; simp [HasFourTuple] at four
      syn_unacked_fin_sent := ?_
      syn_unacked_no_text := ?_
      syn_ack_peer_sync := ?_
      ecn_setup_syn_ack := ?_
      urgent_sync := ?_
      alive_sync := ?_
      ack_owed_read := ?_
      ack_allowance_sync := ?_
      ack_timer_unacked := ?_
      syn_probe_unanswered := ?_
      tw_una_max := ?_
      tw_probe_clear := ?_
      tw_retransmit_clear := ?_
      settings_reads := by
        simp only [sameSettings]
        exact matched.settings_reads
      probe_at_sync := TcpLayerTopFrame.probeAt_far
        (sameProbe.trans (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync oldListen))
      retrans_sync := ?_
      rto_sync := ?_
      retrans_timer_ge_lastSend := ?_
      last_send_rto := ?_
      karn_sync := ?_
      sent_before := ?_
      written_eq := ?_
      send_buf_bytes := ?_
      recv_buf_bytes := ?_
      recv_early_bytes := ?_
      early_above_next := ?_
      kept_fin_backed := ?_
      rx_urgent_floor := ?_ }
  all_goals first
    | exact fun impossible => (noTuple impossible).elim
    | intro state
      rw [listening] at state
      cases state

/-- The row from rejecting the provisional SYN meets the listener slot
invariant for the original application record. -/
theorem listener_slot_wf_after_zero_mss
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key host cs log) (notBefore : NotBeforeInv mem laws host cs log)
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
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true }) :
    TcpLayerTopCloseFrame.SlotWf laws config cs log slot listener := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, recvRing, sendRing, recvCap, sendCap,
      earlyCap, sackCap, sack, _, ackDelay, _, keepBound, timeoutBound, idle, _⟩ :=
    accept_syn_row_wf rows notBefore selected listening accepts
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
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  rw [restore] at restoreRun
  obtain rfl := ok_inj restoreRun
  obtain ⟨_, inc, historical, oldMatches, oldGen⟩ :=
    (rows.slot_wf slot row selected).listener listening
  have newState : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have sameOwner : slotRecordId slot listener = slotRecordId slot row := by simp [slotRecordId, newGen]
  have matched := rowMatchesInc_listener_replacement oldMatches listening newState
    (by rw [shape, layout]; exact bound)
    (by rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port)
    (by rw [shape, layout]; exact keepSettings)
    (by rw [shape, layout]; exact opened)
    (by rw [shape, layout]; exact accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far oldMatches.probe_at_sync listening))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear recvRing
  · rw [shape, layout]; exact TcpLayerTopCloseHelpers.ringWf_clear sendRing
  · rw [shape, layout]; exact recvCap
  · rw [shape, layout]; exact sendCap
  · rw [shape, layout]; exact earlyCap
  · rw [shape, layout]; exact sackCap
  · rw [shape, layout]; exact sack
  · rw [shape, layout]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) accepted.early _ _ _ rfl
  · rw [shape, layout]; exact ackDelay
  · rw [shape, layout]; exact Nat.zero_le _
  · rw [shape, layout]; exact keepBound
  · rw [shape, layout]; exact timeoutBound
  · rw [shape, layout]; exact idle
  · rw [newState]; exact conn.State.noConfusion
  · intro _
    rw [sameOwner]
    exact ⟨by rw [shape]; exact wake, inc, historical, matched, by rwa [newGen]⟩
  · rw [newState]; exact False.elim

/-- Every row-local obligation still holds after the rejected SYN
returns the selected slot to LISTEN. -/
theorem listener_slot_inv_after_zero_mss
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {log : List (CallsEv Msg)}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rows : RowsInv mem laws config key host cs log) (notBefore : NotBeforeInv mem laws host cs log)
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
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener)
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs log host.clock
      host.reports_owed host.advice_owed slot row) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs log host.clock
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
    obtain ⟨_, state, generation, reset, _, _, _, _, advice, shift, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounded,
      timers, r2, _⟩ := accept_syn_row_wf rows notBefore selected listening accepts
    exact ⟨state, generation, reset, advice, shift, bounded.2.2.2.2.2.2.2.2.2.2.2.2.2.1, timers, r2⟩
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
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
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
      rowMatchesInc_listener_replacement matched state listening
        (by rw [shape, layout]; exact bound.symm) newPort.symm
        (by rw [shape, layout]; exact settings.symm)
        (by rw [shape, layout]; exact opened.symm)
        (by rw [shape, layout]; exact (accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (by obtain ⟨_, _, _, m, _⟩ := (rows.slot_wf slot row selected).listener listening; exact TcpLayerTopFrame.probeAt_listen_far m.probe_at_sync listening)).symm)⟩
  have noProto (inc : Inc Msg) (this : TcpLayerTopTimersTickSlot.ActiveAt laws cs log slot listener inc) :
      inc.proto = [] := (this.2.2.listen_sync state).2.2.1
  have rtConfig := timers.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rtFloor := timers.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    { row_now_le := by rw [shape, layout]; rw [clock]; exact (congrArg UScalar.val now).le
      row_ecn_hold_clock := fun h => (noTuple h).elim
      row_fresh_isn := FreshIsnClock.of_no_four noTuple
      reports_owed_sound := fun h => by rw [shape, layout]; rw [reports]; exact old.reports_owed_sound h
      advice_owed_sound := fun _ => by rw [shape, layout]; exact advice
      cold_mask_sound := cold
      live_no_reset := fun _ => by rw [shape, layout]; exact reset
      live_no_close_report := fun h => by
        rw [shape, layout]; rw [reports]
        exact old.live_no_close_report (by rw [listening]; exact conn.State.noConfusion)
      est_fin_none := fun h => by rw [state] at h; cases h
      est_recv_fin := fun h => by rw [state] at h; cases h
      rx_shift_eq := by rw [shape, layout]; exact shift
      retrans_limits_wf := by rw [shape, layout]; exact r2
      syn_una_iss_sync := fun h => (noTuple h).elim
      ts_offset_sync := fun h => (noTuple h).elim
      receive_shift_sync := fun h => (noTuple h).elim
      pre_sync_clean := ?_
      send_max_le_buf := fun h => (noTuple h).elim
      slot_wf := wf
      reopen_saved_sync := fun _ _ h => by rw [shape, layout] at h; rw [noReopen] at h; cases h
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := ?_
      time_wait_exact := fun _ _ h => by rw [state] at h; cases h
      time_wait_only := fun _ => by rw [shape, layout]; simp [conn.Timers.NONE]
      user_timeout_valid := ?_
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := by rw [shape, layout]; exact ⟨rtConfig, rtFloor⟩
      timers_wake_eq := by rw [shape, layout]; simp [conn.Timers.NONE]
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
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [state] at h
      cases h
    · intro _
      rw [shape, layout]
      exact ⟨rfl, rfl, rfl, window⟩
    · intro h
      rw [state] at h
      cases h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro _ _ h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · intro h
    rw [shape, layout] at h
    simp [conn.Timers.NONE] at h
  · have ka : listener.keep_alive_at = seq.FAR := by rw [shape, layout]
    have ut : listener.user_timeout_at = seq.FAR := by rw [shape, layout]
    have idle : listener.timers.idle = seq.FAR := by rw [shape, layout]; simp [conn.Timers.NONE]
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
theorem replace_listener_after_zero_mss
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host next : Tcp M Bf Rn Rw Ow Ls} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8}
    (rel : TcpTopRel mem laws config key host log events)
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
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key next log events := by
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
  obtain ⟨_, actual, _, actualRestore, layout, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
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
  refine (TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_with_records
    (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [state]; intro h0; cases h0))
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc matched => ?_) (fun _ => ?_)).1
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h
    exact (h clear).elim
  · exact rowMatchesInc_listener_replacement matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
      (by rw [shape, layout]; exact accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync listening))
  · simpa only [update.clock, reports, advice] using newFacts

/-- With room in the host's reply queue, a rejected SYN writes the reset
and reuses the same listener record. -/
theorem arrive_transport_listener_zero_mss
    {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow Ls} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      (!dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs →
      RowsInv mem laws config key host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨seg, rawReceive, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact rawReceive
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have acceptedWire : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept seg)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ wire⟩
  have decodedFlags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨actualSyns, synsRun, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg decodedFlags
  have syEq := ok_inj (synsRun.symm.trans synsRead)
  subst actualSyns
  rw [admit] at guard
  have admitted : discardsSyn incoming.arrival = false := by
    have native : discardsSyn
        ({ segment := seg
           broadcastDestination := dg.directed_broadcast ||
             (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := !dg.source_directed_broadcast && !dg.source_anycast && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guard).symm
    rw [netOf_source_of_network network] at native
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using native
  have notGroup : discardsBroadcast incoming.arrival = false := unicast
  obtain ⟨eff, start, clocked, back, sg, ends, present, echo, effVal, equiv, tick,
    rowMut, takeEq, segRead, endsRead, _, clockedReports, clockedAdvice, take⟩ :=
    take_listen_room now net bytes sy ce decoded slot row rel decode admit find selected listen room
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead
  have sequenceWire : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [header, sequence]
  have ackWire : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [header, acknowledgment]
  have flagsWire : seg.header.flags = Flags.ofNat sg.flags.val := by rw [header, flags]
  have textWire : sg.text.val = seg.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : sg.text.val < 4294967296 := by
    have longest := wire.2.1
    have h : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map, Slice.length] at longest
    rw [text, Slice.len_val, Slice.length]
    omega
  obtain ⟨checkedEnds, endsRun, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have endsEq := ok_inj (endsRun.symm.trans endsRead)
  subst checkedEnds
  obtain ⟨initialCs, _, rows, _, _⟩ := rel.witness
  obtain ⟨wake, inc, latest, matched, _⟩ :=
    (rows.slot_wf slot row selected).listener listen
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listen).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively
      rw [logListens.1.1.1]
      rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := rows.reopen_saved_sync slot row inc
        ⟨selected, by rw [listen]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listen] at conflicting
      cases conflicting.1
  obtain ⟨startOwed, startHead, startLen, startKey, startTurn, _, _, startReports, startAdvice,
    startMask, startDeferred, startClock, startCount, startRows⟩ := equiv
  have owed : clocked.owed = host.owed := tick.owed.trans startOwed
  have head : clocked.owed_start = host.owed_start := tick.owed_start.trans startHead
  have len : clocked.owed_len = host.owed_len := tick.owed_len.trans startLen
  have clock : clocked.clock = eff := tick.clock.trans startClock
  have clockedRoom : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by rwa [owed, len]
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  have noRst : seg.header.flags.rst = false := by rw [header]; exact rst
  have noAck : seg.header.flags.ack = false := by rw [header]; exact ack
  have hasSyn : seg.header.flags.syn = true := by rw [header]; exact syn
  obtain ⟨next, listener, answerAck, item, taken, nextRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    accepted, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws start clocked net bytes sy ce eff eff decoded sg seg
      slot stepped back ends false present echo take endsRead clockedRoom
      (by rw [owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [owed, head]; exact rel.clock_inv.owed_start_lt)
      (Nat.le_refl _) wake listen rowOpen ordinary rejected stamps flagsWire sequenceWire textWire textBound
      noRst noAck hasSyn
  let writes : Tcp M Bf Rn Rw Ow Ls :=
    { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨queued, enqueueRun, _, nextKey, nextTurn, _, _, nextReports, nextAdvice, nextMask,
    nextDeferred, nextHead, nextCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_pos)
      (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head];
          exact rel.clock_inv.owed_start_lt)
      clockedRoom ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have enqueue : Tcp.owe_with_ts mem writes ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo = ok next := enqueue
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨nextLen, oldItems, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
    queuedMarks (by intro h; cases h)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = incoming.pair := by
    rw [itemEnds, incomingPair]
    cases src with
    | V4 a =>
      cases dst with
      | V4 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net
        simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
      | V6 _ => simp [network_of] at network
    | V6 a =>
      cases dst with
      | V4 _ => simp [network_of] at network
      | V6 b =>
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net
        simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
  obtain ⟨reply, wireReply, encoded, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg incoming (netSwap (netOf net)) item
      (by rw [incomingPair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk seg reply :=
    rstFormOk_of_reset_for sg seg (.ResetAck answerAck) item reply sequenceWire ackWire flagsWire textWire
      textBound noRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  let form := tcpHostForm config.receive_bytes key
  let t := form.clock log now
  let ev : CallsEv Msg := .listenOwe t (slotRecordId slot row) incoming reply wireReply
  let he : HostEv Msg := .listen t (slotRecordId slot row) incoming (some (reply, wireReply))
  let base : Tcp M Bf Rn Rw Ow Ls := { next with rows := host.rows }
  have nextClock := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans clock
  have reports : next.reports_owed = host.reports_owed := by
    rw [nextReports]
    change (listener.reports.pending || clocked.reports_owed) = host.reports_owed
    rw [sameReports]
    by_cases enabled : host.reports_owed = true
    · have pending : clocked.reports_owed = true := by
        exact clockedReports.trans (startReports.trans enabled)
      simp [enabled, pending]
    · have disabled : host.reports_owed = false := Bool.eq_false_iff.mpr enabled
      have noReport : stepped.reports.pending = false :=
        rel.host_queue.reports_owed_sound disabled slot row selected
      have clockedDisabled : clocked.reports_owed = false := clockedReports.trans (startReports.trans disabled)
      simp [disabled, noReport, clockedDisabled]
  obtain ⟨baseRel, atTime, onTime⟩ := step_host_reply_owe
    (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
    now eff ev he incoming reply wireReply item rel effVal
    rfl (fun _ _ h => by simp [he] at h) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => by simp [ev] at h)
    (fun cs reads rows => by
      obtain ⟨listener, routes, holds⟩ := dispatch cs incoming reads rows incomingPair admitted notGroup
      refine ⟨inputLocal, acceptedWire, encoded, listener, routes, holds, ?_⟩
      exact listen_zero_mss_reply_ok row decoded incoming.arrival reply _
        rejected options (offer cs reads rows) admitted notGroup hasSyn noRst exactReset)
    (fun _ _ _ h => by simp [he] at h)
    (by simp [ev, incoming, CallsEv.below, tookBelow, below])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
    rfl (nextKey.trans (tick.key_eq.trans startKey)) (nextTurn.trans (tick.turn.trans startTurn))
    reports (nextAdvice.trans (clockedAdvice.trans startAdvice))
    (nextMask.trans (tick.deferred_mask.trans startMask))
    (nextDeferred.trans (tick.deferred_at.trans startDeferred)) nextClock
    (nextHead.trans head) (nextCap.trans (congrArg (fun q => ((owedLaw laws).view q).length) owed))
    (by rw [show writes.owed_len = host.owed_len from len] at nextLen; exact nextLen) room
    (fun k hk => by
      have preserved := oldItems k (by rw [show writes.owed_len = host.owed_len from len]; exact hk)
      simpa only [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head] using preserved)
    (by simpa only [owed, head, len] using stored) itemMatches
  obtain ⟨count, rowReads⟩ := laws.rows.2.1 clocked.rows slot stepped back rowMut listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base next slot listener := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [nextRows]; exact count.trans (tick.count.trans startCount)
    · intro j different
      rw [nextRows, rowReads j, ite_eq_right different, tick.other j different]
      exact startRows j
    · rw [nextRows, rowReads slot, ite_eq_left rfl]
  have related := replace_listener_after_zero_mss baseRel
    (show SlotSome mem base slot row from selected) listen (endsLocal.trans localPort) nextClock
    (by simpa only [stepped] using accepts) restore shape cold clear replaced rfl rfl
  exact ⟨.Done, next, finish (.Row slot) next (takeEq.trans taken), trivial,
    .inl ⟨[ev], related, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end TcpLayerTopHandshakeArriveListenSyn
