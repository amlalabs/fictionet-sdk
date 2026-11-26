import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeSynRecvFrontNow
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopDataTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeSynRecvTake TcpLayerTopTimersTickFrame

set_option autoImplicit false

namespace TcpLayerTopHandshakeListenBackpressure

open TcpLayerArrive (ok_inj)

/-- The new native reset guard justifies backpressure only for the listener
selected by the RFC dispatch and with the offer read from that record. -/
theorem listener_syn_reset_controlOnly {M Bf Rn Rw Ow Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (CallsEv Message)} {cs : Nat → List (Inc Message)}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (row : conn.Conn Bf Rn) (d : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (incoming : HostForm.Arriving) (nm : Nat)
    (listener : Lookup.Awaits HostForm.Address)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row host.rows slot = ok (some row))
    (state : row.state = .Listen)
    (stamps : sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)))
    (options : TcpSegmentRfc.Rep d.options incoming.seg.options)
    (flags : incoming.seg.header.flags = Flags.ofNat sg.flags.val)
    (guard : Tcp.listen_syn_would_owe_reset mem host slot sg d.options.mss = ok true)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs)
    (hold : Holds cs (toHostLog log) nm (.listen listener))
    (dispatch : Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener))
    (offer : row.offer_timestamps = tsForNewAt cs (toHostLog log) nm)
    (localAddress : incoming.s.ip.localAddress = incoming.destination)
    (accepted : incoming.Accepted) (initial : incoming.seg.isInitialSyn = true) :
    (HostCalls.form Message cfgOf secret tolPpm cfg).controlOnly log
      (.host (.segment incoming.source incoming.destination incoming.s)) := by
  have evaluation := TcpLayerTier1.listen_syn_would_owe_reset_decoded mem host slot row d incoming.seg
    sg _ selected state offer stamps options flags
  rw [guard] at evaluation
  have outcome := congrArg Result.match evaluation
  simp only [Result.match.ok] at outcome
  have enabled := Bool.and_eq_true_iff.mp (MatchResult.ok.inj outcome).symm
  have noRst : incoming.seg.header.flags.rst = false := by
    simpa using (Bool.and_eq_true_iff.mp enabled.1).2
  apply controlOnly_of_listenSynNeedsReset reads
  refine ⟨incoming.seg, nm, listener, localAddress, accepted, initial, noRst, dispatch, hold, ?_⟩
  cases mss : incoming.seg.mssValues.head? with
  | none => simp [mss, Option.any] at enabled
  | some m =>
    exact ⟨m, rfl, by simpa [mss, Option.any] using enabled.2⟩

private theorem listener_would_reset {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row host.rows slot = ok (some row))
    (state : row.state = .Listen) (rst : (Flags.ofNat seg.flags.val).rst = false)
    (ack : (Flags.ofNat seg.flags.val).ack = true) :
    Tcp.row_would_owe_reset mem host slot seg = ok true := by
  unfold Tcp.row_would_owe_reset
  simp only [selected, bind_ok, TcpLayerArrive.has_rst, rst, Bool.false_eq_true,
    ↓reduceIte, state, TcpLayerArrive.has_ack, ack]

/-- A LISTEN row that needs to send a reset and has a full reset ring keeps
the transport offer blocked. The row clock still advances before refusal. -/
theorem arrive_listen_reset_full {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key host log events)
    (prepare : 0 < host.owed_len.val → OwesPrepare (tcpTakes mem) host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem host net bytes sy true now
        else Tcp.take mem host net bytes sy now) = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveObl mem laws config key host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have selectedFields := selected
  obtain ⟨count, countRun, indexBound, rowRun⟩ := selectedFields
  have notEstablished : ∀ i r, Tcp.find_for mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) → SlotSome mem host i r → r.state ≠ .Established := by
    intro i r found atRow
    obtain rfl := Option.some.inj (ok_inj (find.symm.trans found))
    obtain ⟨_, _, _, read⟩ := atRow
    obtain rfl := Option.some.inj (ok_inj (rowRun.symm.trans read))
    simp [state]
  obtain ⟨eff, start, clock, equiv, takeEq⟩ :=
    take_eq_take_general_of_phase1 now net bytes sy ce decoded segment rel notEstablished wire header
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := step_clock_spec mem host now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows⟩ := equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row start.rows slot = ok (some row) :=
    (startRows slot).trans rowRun
  have startSelected : SlotSome mem start slot row :=
    ⟨count, startCount.trans countRun, indexBound, startRead⟩
  have startFind := TcpLayerTopDataTake.find_for_congr mem host start net _ _ startCount startRows _ find
  obtain ⟨_, backward, read, rowMut⟩ := laws.rows.1 start.rows slot
  rw [startRead] at read
  obtain rfl := ok_inj read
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
  obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
  have wake := ((rows.slot_wf slot row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 state).1
  have twFar := (notBefore.time_wait_only slot row selected (by simp [state])).2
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
    rw [tick_row_for_take_quiet_spec mem start slot eff row backward rowMut
      (by rw [wake]; simp) (by rw [twFar]; simp) (by simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have atStart : ({ start with clock := eff } : Tcp M Bf Rn Rw Ow) = start := by
    rw [← startClock]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, { start with clock := eff }) := by
    unfold Tcp.step_clock
    simp [startClock, atStart]
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes
      (TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode).2.2.2.1
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  have originalReset := listener_would_reset mem host slot row sg rowRun state
    (by rw [flags]; exact rst) (by rw [flags]; exact ack)
  have willReset : Tcp.row_would_owe_reset mem next slot sg = ok true :=
    listener_would_reset mem next slot stepped sg update.at_row state
      (by rw [flags]; exact rst) (by rw [flags]; exact ack)
  have control : (tcpHostForm config.receive_bytes key).controlOnly log
      (tcpReading.below (downs events) (.record (.Upward (.Transport proto dg)))) := by
    rw [below]
    exact controlOnly_of_row_would_owe_reset src dst net bytes input decoded segment slot sg rel
      network segRead find originalReset (by
        intro other otherSlot synSent
        obtain ⟨_, _, _, sameRow⟩ := otherSlot
        obtain rfl := Option.some.inj (ok_inj (rowRun.symm.trans sameRow))
        rw [state] at synSent
        cases synSent) wire header inputBytes
  obtain ⟨_, nextBack, nextRead, nextMut⟩ := laws.rows.1 next.rows slot
  rw [update.at_row] at nextRead
  obtain rfl := ok_inj nextRead
  obtain ⟨ends, endsRead, _, _, _⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, echo, marks⟩ := stampMarks_exists sg
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have taken := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws start net bytes
      sy ce eff eff decoded sg slot next stepped nextBack ends true present echo clockStart
      decode segRead segAdmitted marks (atStart ▸ startFind) (atStart ▸ tick) nextMut state
      endsRead (fun _ => willReset)).1 ⟨fullNext, rfl⟩
  have arrive := finish .Untaken next (takeEq.trans taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock log now)
  obtain ⟨clockRel, timing, onTime⟩ := step_noop_event
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff event rel effVal
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ impossible => by simp [event] at impossible)
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs])
  have nextRel := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump
    (tcpTopRel_of_rowsEquiv equiv clockRel) startSelected update rfl rfl rowLe
    (by rw [startClock])
  have owe := prepare (by rw [full]; exact rel.clock_inv.owed_cap_pos)
  exact ⟨.Done, next, arrive, trivial, Or.inr ⟨rfl, owe, control, [event], nextRel, timing, onTime⟩⟩

#print axioms arrive_listen_reset_full

end TcpLayerTopHandshakeListenBackpressure
