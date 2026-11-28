import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopHandshakeSynSentZeroMssAbort
import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstArriveRecords

/-! # SYN-SENT arrivals that process a peer SYN (RFC 9293 3.10.7.3, fourth check)

A quiet SYN-SENT row whose SYN was sent takes a segment with SYN set, RST
clear and, when ACK is set, an acceptable ACK (`SynSentProcessGuard`). The
native `arrive.Conn.arrive_syn_sent` then splits on the effective send MSS
(`send_mss_for`, RFC 9293 3.7.1) and on ACK:

* nonzero MSS, ACK: the row becomes ESTABLISHED, bare
  (`arrive_synSent_synAck_bare`) or with URG, text or FIN (the named
  `SynAckTextArriveOk`);
* nonzero MSS, no ACK: the crossing SYN, the row becomes SYN-RECEIVED
  (`arrive_synSent_crossing`);
* zero MSS with room in the reset ring: the reset, with the abort when ACK is
  set (`arrive_synSent_zeroMss_synAck`, `arrive_synSent_zeroMss_bare`);
* zero MSS with a full reset ring: the offer stays untaken
  (`arrive_synSent_zeroMss_full`, through `listen_syn_would_owe_reset`).

`arrive_synSent_process` is that split. `synSentRemainder_of` gives
`SynSentRemainder` from it, the unsent arm and case e (timers due at the
arrival clock: `TcpLayerTopHandshakeSynSentDue.arrive_synSent_due` ticks the
row first, then this split runs on the ticked row).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1)
open TcpLayerTopHandshakeSpecs (step_clock_spec step_noop_event step_noop_event_with)
open TcpLayerTopHandshakeRowSpecs (tcpTopRel_of_rowsEquiv tcpTopRel_of_rowsEquiv_with)
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerTopHandshakeSynSentCrossingArrive (SynSentCrossingGuard CrossingRowOk
  arrive_synSent_crossing)
open TcpLayerTopHandshakeSynSentZeroMss (SynSentZeroBareGuard arrive_synSent_zeroMss_bare)
open TcpLayerTopHandshakeSynSentZeroMssAbort (SynSentZeroSynAckGuard arrive_synSent_zeroMss_synAck)
open TcpLayerTopHandshakeSynSentEstArrive (SynSentSynAckBareGuard SynSentFactsOk SynAckReactOk
  arrive_synSent_synAck_bare)
open TcpLayerTopHandshakeSynSentEstText (Textual)
open TcpLayerTopHandshakeSynSentDue (SynSentDueInputs TakenArriveObl arrive_synSent_due
  synSent_sent_controlOnly)
open TcpLayerTopTimersChosen (effNow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentProcess

open TcpLayerArrive (ok_inj)

/-! ## The effective send MSS is always computed -/

/-- `send_mss_for` returns on every row, MSS option and Timestamps flag. -/
theorem send_mss_for_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (stamps : Bool) :
    ∃ v : U64, arrive.Conn.send_mss_for bR bM eR eM c mss stamps = ok v := by
  have step : ∀ {α β : Type} {x : Result α} {f : α → Result β},
      (∃ a, x = ok a) → (∀ a, ∃ b, f a = ok b) → ∃ b, Aeneas.Std.bind x f = ok b := by
    intro α β x f hx hf
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hf a
    exact ⟨b, by rw [bind_ok]; exact hb⟩
  have least : ∀ a b : U64, ∃ m : U64, seq.min64 a b = ok m := by
    intro a b
    unfold seq.min64
    split <;> exact ⟨_, rfl⟩
  unfold arrive.Conn.send_mss_for
  refine step (by split <;> exact ⟨_, rfl⟩) ?_
  rintro ⟨n, v6⟩
  try dsimp only
  refine step (by split <;> (try split) <;> exact ⟨_, rfl⟩) ?_
  intro peer
  refine step (by unfold conn.Conn.syn_timestamp_offer; split <;> exact ⟨_, rfl⟩) ?_
  intro offered
  refine step (by split <;> exact ⟨_, rfl⟩) ?_
  intro options
  refine step (by
    unfold arrive.Conn.receive_mss
    refine step (by split <;> exact ⟨_, rfl⟩) ?_
    intro six
    split <;> exact ⟨_, rfl⟩) ?_
  intro own
  refine step (least peer own) ?_
  intro first
  refine step (least first _) ?_
  intro second
  exact ⟨_, rfl⟩

/-! ## A SYN that leaves no send room while the reset ring is full -/

/-- A quiet SYN-SENT row whose SYN was sent takes a SYN (with or without an
acceptable ACK, no RST) that leaves an effective send MSS of zero while the
reset ring is full: the reset the SYN owes (RFC 9293 3.7.1, 3.10.7.3) has no
slot, so the offer stays untaken (`listen_syn_would_owe_reset`) and only the
host and row clocks advance. -/
theorem arrive_synSent_zeroMss_full_with {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowBumpAt mem laws config key s cs) s l h
      now (.Upward (.Transport proto dg)) := by
  obtain ⟨synSet, noRst, acceptable⟩ := process
  obtain ⟨ce, ceRead⟩ := TcpLayerTopHandshakeRowSpecs.ce_of_spec net dg
  have finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
        else Tcp.take mem s net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
    intro r after take
    refine takes_arrive_of_take_with_ce mem s after now proto dg (r := r) addresses network datagram
      syns ceRead ?_ unicast
    cases ce <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using take
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem s i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, read⟩ := atRow
    obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj (rowRun.symm.trans read))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem s now
  have effEq := (Prod.mk.inj (TcpLayerArrive.ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ :=
    equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem s start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := TcpLayerArrive.ok_inj read
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  let next : Tcp M Bf Rn Rw Ow := { start with rows := backward (some stepped) }
  obtain ⟨nextCount, nextRows⟩ := laws.rows.2.1 start.rows slot row backward rowMut stepped
  have update : SlotUpdate mem start next slot stepped := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nextCount, ?_, ?_⟩
    · intro j other
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have time : eff.val = (tcpHostForm config.receive_bytes key).clock l now := by
      change eff.val = max now.val ((tcpHostForm config.receive_bytes key).latest l)
      rw [effVal, ← rel.clock_inv.clock_eq, Nat.max_comm]
    have dueValue : row.timers.wake.val ≤ eff.val := due
    exact quiet ⟨time ▸ dueValue, finite⟩
  have twFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only slot row selected (by simp [state])).2
  have rowLe := Nat.le_trans (rel.clock_inv.row_now_le slot row selected) clockLe
  have rowNow : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      rename_i notGt
      change ¬ row.now.val < eff.val at notGt
      omega
  have reportFlag : (row.reports.pending || start.reports_owed) = start.reports_owed := by
    cases h : start.reports_owed
    · have no := rel.host_queue.reports_owed_sound (reports.symm.trans h) slot row selected
      simp [no]
    · simp
  have adviceFlag : (row.retrans.negative_advice_owed || start.advice_owed) = start.advice_owed := by
    cases h : start.advice_owed
    · have no := rel.host_queue.advice_owed_sound (advice.symm.trans h) slot row selected
      simp [no]
    · simp
  have tick : Tcp.tick_row_for_take mem start slot eff = ok (false, next) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem start slot eff row backward
      rowMut wake (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) := by
    unfold Tcp.step_clock
    simp [startClock]
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, wireAck, flags, _, _, _, _, stampsEq⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, _, _, maxLimit, _⟩ :=
    (rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 tuple
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have legacy : Tcp.row_would_owe_reset mem next slot sg = ok false := by
    obtain ⟨ack, lift, resetEq⟩ :=
      TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem next slot stepped sg
        update.at_row state unaLimit
    rw [resetEq, flags, noRst]
    by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · rw [wireAck] at lift
      have good := acceptable ackSet ack lift
      rw [ackSet]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg ok good
    · rw [Bool.eq_false_iff.mpr ackSet]
      simp only [Bool.false_eq_true, ↓reduceIte]
  have frame : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss sg.stamps.isSome := rfl
  have stampsSome : sg.stamps.isSome = core.option.Option.is_some decoded.options.timestamps := by
    rw [stampsEq]
    cases decoded.options.timestamps <;> rfl
  have steppedZero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      ok 0#u64 := by
    rw [frame, stampsSome]
    exact zero
  have synBit : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
    have bit := TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
    rw [bit, flags]
    exact synSet
  have rstBit : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    have bit := TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
    rw [bit, flags]
    exact noRst
  have cold : Tcp.listen_syn_would_owe_reset mem next slot sg decoded.options.mss = ok true := by
    rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem next slot stepped sg decoded.options.mss
      update.at_row state 0#u64 steppedZero, synBit, rstBit]
    simp
  have control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
    synSent_sent_controlOnly rel selected state sent addresses network datagram decode segRead find
      (by rw [flags]; exact noRst)
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have synSentGuard := TcpLayerTier1.syn_sent_unsent_false mem next slot stepped update.at_row
    (Or.inr (fun same => (Nat.ne_of_gt sent) (congrArg UScalar.val same)))
  have taken := TcpLayerTier1.take_general_reset_queue_full mem start start next net bytes sy ce
    eff eff slot decoded sg _ clockStart decode segRead segAdmitted startFind tick
    synSentGuard ((owedLaw laws).as_ref next.owed) fullNext false legacy (fun _ => cold)
  have arrive := finish .Untaken next (takeEq.trans taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  obtain ⟨clockRel, timing, onTime, reads1, rows1, nb1, due1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
    hreads hrows hnb hdue
  obtain ⟨startRel, startRowsInv, startNb, startDue⟩ :=
    tcpTopRel_of_rowsEquiv_with equiv clockRel rows1 nb1 due1
  obtain ⟨nextRel, nextRowsInv, nextNb, nextDue⟩ :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with startRel reads1 startRowsInv startNb
      startDue startSelected update rfl rfl rowLe (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event],
    ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
      selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩


theorem arrive_synSent_zeroMss_full {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
      (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64)
    (full : s.owed_len.val = ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.toArriveObl_of_rowBump
    (arrive_synSent_zeroMss_full_with rel prepare addresses network datagram decode unicast syns admitted find selected state sent quiet process zero full
      hreads hrows hnb hdue)

#print axioms arrive_synSent_zeroMss_full_with

/-! ## The SYN,ACK with URG, text or FIN -/

/-- The native SYN,ACK branch that runs the text stage: ACK set and
acceptable, no RST, a SYN, a nonzero effective send MSS, and URG, text or FIN
(`Textual`). -/
def SynSentSynAckTextGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) :
    Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = true)

/-- Named (CLAUDE-tcp-est-text): the SYN,ACK with URG, text or FIN as an
arrival step, in the shape of `arrive_synSent_synAck_bare`. -/
def SynAckTextArriveOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h →
    TargetsRow mem s b at_ row hasFin →
    row.state = .SynSent → row.send.iss.val < row.send.max.val →
    ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR) →
    (∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckTextGuard mem row decoded bytes) →
    ArriveObl mem laws config key s l h now b

/-- Named: a SYN-SENT row's learned path MSS leaves room past the Timestamps
option (`TcpLayerTopRowPath.RowPathCong.path_floor` under `TcpTopInvPlus`). -/
def PathRoomOk {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn},
    TcpTopRel mem laws config key s l h → SlotSome mem s slot row → row.state = .SynSent →
    12 < row.send_cold.path_mss.val

<<<<<<< HEAD
/-- A quiet SYN-SENT row whose SYN was sent, of a host of the carried relation,
has no Timestamps in use: its `SynSentFacts` against its record's last log, from
the records of the witness, carry `agreed.stamps = Off`. -/
theorem stampsOff_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} (facts : SynSentFactsOk)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val) :
    row.agreed.stamps = .Off := by
  obtain ⟨cs, reads, rows, _, _, records⟩ := H.witness_records
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  exact (facts H.toRel reads rows records slot state sent list matched).1.stamps_off

/-- `SynSentStampsOff` from the records of every witness (`records`): a quiet SYN-SENT
row's `SynSentFacts` against its record's last log carry `agreed.stamps = Off`. -/
theorem synSentStampsOff_of_records {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} (facts : SynSentFactsOk)
    (records : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs) :
    SynSentStampsOff mem laws config key := by
  intro base l h cs at_ row rel reads rows slot state sent
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  exact (facts rel reads rows (records rel reads rows) slot state sent list matched).1.stamps_off
=======
/-- The selected SYN-SENT row still has Timestamps disabled. -/
theorem synSent_stamps_off {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent) :
    row.agreed.stamps = .Off := by
  obtain ⟨cs, _, rows, _, _, records⟩ := H.witness_records
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot four
  exact (((records at_ row slot).last inc last).2.1.syn_sent state).stamps_off
>>>>>>> 09d19984df

/-! ## The split -/

/-- The leaves' `controls` premise from the one decoded segment: every
decoding of the same datagram is this one. -/
private theorem same_decoded {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (P : Slice U8 → fictionet_proto_tcp.segment.Decoded → Prop) (holds : P bytes decoded) :
    ∀ {proto' : U8} {dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
      {src' dst' : fictionet_core.addresses.Address} {net' : fictionet_proto_tcp.segment.Network}
      {bytes' : Slice U8} {decoded' : fictionet_proto_tcp.segment.Decoded},
      ((.Upward (.Transport proto dg) : Bl)) = .Upward (.Transport proto' dg') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
      network_of src' dst' = ok (some net') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
      fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
      P bytes' decoded' := by
  intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
  have sameDatagram : dg' = dg := by cases transport; rfl
  subst dg'
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
  rw [datagram] at datagram'
  obtain rfl := TcpLayerArrive.ok_inj datagram'
  rw [decode] at decode'
  have sameDecode : decoded = decoded' := by
    have equal := TcpLayerArrive.ok_inj decode'
    cases equal
    rfl
  subst decoded'
  exact holds

/-- A quiet SYN-SENT row whose SYN was sent takes a SYN to process
(`SynSentProcessGuard`): the arrival obligation, split on ACK and on the
effective send MSS as `arrive.Conn.arrive_syn_sent` does (RFC 9293 3.7.1,
3.10.7.3). Named inputs: the leaves' own (`CrossingRowOk`, `SynSentFactsOk`,
`SynAckReactOk`), the text SYN,ACK (`SynAckTextArriveOk`) and `PathRoomOk`. -/
theorem arrive_synSent_process {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns}
    {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (process : SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row
      ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have controls := same_decoded (proto := proto) addresses network datagram decode
  obtain ⟨synSet, noRst, acceptable⟩ := process
  obtain ⟨v, mssRead⟩ := send_mss_for_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps)
  by_cases zero : v = 0#u64
  · subst zero
    by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
    · by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
      · exact arrive_synSent_zeroMss_synAck rel target state sent quiet
          (pathRoom rel selected state)
          (controls (fun _ d => SynSentZeroSynAckGuard laws s row d)
            ⟨ackSet, noRst, synSet, acceptable ackSet, mssRead, room⟩)
      · exact arrive_synSent_zeroMss_bare rel target state sent quiet
          (pathRoom rel selected state)
          (controls (fun _ d => SynSentZeroBareGuard laws s row d)
            ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, mssRead, room⟩)
<<<<<<< HEAD
          (stampsOff_of_plus facts H selected state sent)
=======
          (synSent_stamps_off H selected state)
>>>>>>> 09d19984df
    · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
        Nat.le_antisymm rel.clock_inv.owed_len_le (Nat.le_of_not_gt room)
      exact arrive_synSent_zeroMss_full rel prepare addresses network datagram decode unicast syns
        admitted find selected state sent quiet ⟨synSet, noRst, acceptable⟩ mssRead full
  · by_cases ackSet : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · by_cases bare : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = false
      · exact arrive_synSent_synAck_bare H target state sent quiet
          (controls (fun b d => SynSentSynAckBareGuard mem row d b)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩, bare⟩)
          facts react
      · have textual : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → Textual sg = true := by
          intro sg segRead
          cases plain : Textual sg
          · exfalso
            apply bare
            intro sg' segRead'
            obtain rfl := TcpLayerArrive.ok_inj (segRead.symm.trans segRead')
            exact plain
          · rfl
        exact text H target state sent quiet
          (controls (fun b d => SynSentSynAckTextGuard mem row d b)
            ⟨ackSet, noRst, synSet, acceptable ackSet, ⟨v, mssRead, zero⟩, textual⟩)
    · exact arrive_synSent_crossing H target state sent quiet
        (controls (fun _ d => SynSentCrossingGuard mem row d)
          ⟨Bool.eq_false_iff.mpr ackSet, noRst, synSet, v, mssRead, zero⟩)
        crossingOk

/-! ## Case e and the remainder -/

/-- Case e's quiet-row continuation (`SynSentDueInputs.processOwedPos`): after
the due tick, the ticked row is quiet at the arrival clock and the split runs
on it. -/
theorem process_after_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {h : List LayerEv}
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key after l' h)
    (clock : after.clock = effNow s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem after slot current) (state : current.state = .SynSent)
    (sent : current.send.iss.val < current.send.max.val)
    (quiet : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR))
    (process : SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment) :
    ArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg)) := by
  have clockEq : (tcpHostForm config.receive_bytes key).clock l' (effNow s now) =
      (effNow s now).val := by
    change max (effNow s now).val ((tcpHostForm config.receive_bytes key).latest l') = _
    rw [← H.toRel.clock_inv.clock_eq, clock, Nat.max_self]
  exact arrive_synSent_process H (prepareAfter H.toRel) pathRoom crossingOk facts react text
    addresses network datagram decode unicast syns admitted find selected state sent
    (by rw [clockEq]; exact quiet) process

/-- Named: the two post-tick continuations of `SynSentDueInputs`, in its
plain-relation form. The leaves of the split read the row records, so
`process_after_tick` needs `TcpTopInvPlus` of the ticked host; these two hold
once `SynSentDueInputs` carries it (the ticked row's records step):
`processOwedPos` is then `process_after_tick` and `processTakenEmptyQueue`
`TcpLayerTopHandshakeSynSentCompose.takenEmpty_of_process`. -/
structure SynSentAfterTickOk {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (h : List LayerEv) (now : U64) : Prop where
  /-- Open `SynSentProcessGuard` arm on a ticked quiet `SYN-SENT` row when `0 < after.owed_len.val`. -/
  processOwedPos : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    0 < after.owed_len.val →
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    ArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- Open `SynSentProcessGuard` arm (taken) on a ticked quiet `SYN-SENT` row when `after.owed_len.val = 0`
  (the reset ring is empty so no reset reply can block). -/
  processTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    after.owed_len.val = 0 →
    TcpTopRel mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))

/-- `SynSentRemainder` (TcpLayerTopHandshakeSynSentFolded): the unsent arm
(named), case e through `arrive_synSent_due` with its tick inputs and the two
post-tick continuations (`SynSentAfterTickOk`, named) and the ticked row's
Timestamps off (`SynSentStampsOff`, named), and the quiet split
`arrive_synSent_process` on the carried relation. -/
theorem synSentRemainder_of {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs slot row (effNow s now))
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopRel mem laws config key after l' h →
      0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now))
    (afterTick : SynSentAfterTickOk mem laws config key s h now)
    (pathRoom : PathRoomOk mem laws config key) (crossingOk : CrossingRowOk)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (text : SynAckTextArriveOk)
    (stampsOff : SynSentStampsOff mem laws config key) :
    SynSentRemainder mem laws config key s l h now := by
  have inputs : SynSentDueInputs mem laws config key s l h now :=
    { tickInputs := tickInputs
      prepareAfter := prepareAfter
      processOwedPos := afterTick.processOwedPos
      processTakenEmptyQueue := afterTick.processTakenEmptyQueue
<<<<<<< HEAD
      stampsOff := stampsOff }
=======
      stampsOff := synSent_stamps_off H }
>>>>>>> 09d19984df
  have due := arrive_synSent_due H.toRel prepare unsent inputs
  unfold SynSentRemainder
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns admitted find selected state remainder
  rcases remainder with notSent | timers | process
  · exact unsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns admitted find selected state notSent
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns admitted find selected state timers
  · by_cases sent : row.send.iss.val < row.send.max.val
    · by_cases timers : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
          row.timers.wake < seq.FAR
      · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
          unicast syns admitted find selected state timers
      · exact arrive_synSent_process H prepare pathRoom crossingOk facts react text addresses
          network datagram decode unicast syns admitted find selected state sent timers process
    · exact unsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
        unicast syns admitted find selected state (Nat.le_of_not_gt sent)

#print axioms send_mss_for_total
#print axioms stampsOff_of_plus
#print axioms synSentStampsOff_of_records
#print axioms arrive_synSent_zeroMss_full
#print axioms arrive_synSent_process
#print axioms process_after_tick
#print axioms synSentRemainder_of

end TcpLayerTopHandshakeSynSentProcess
