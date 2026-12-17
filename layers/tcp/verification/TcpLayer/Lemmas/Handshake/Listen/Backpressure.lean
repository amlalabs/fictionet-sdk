import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSeatedWith
import TcpLayer.Lemmas.Cookie.QuietOfFlags
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Tier1.TakeGeneralResetQueueFull
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeSynRecvTake TcpLayerTopTimersTickFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeListenBackpressure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

variable {settled : Nat → Nat → Prop}

/-- The new native reset guard justifies backpressure only for the listener
selected by the RFC dispatch and with the offer read from that record. -/
theorem listener_syn_reset_controlOnly {cookies : Option TcpProtoSpec.Cookie.Tag} {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (CallsEv Message)} {cs : Nat → List (Inc Message)}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (row : conn.Conn Bf Rn) (d : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (incoming : HostForm.Arriving) (nm : Nat)
    (listener : Lookup.Awaits HostForm.Address)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row))
    (state : row.state = .Listen)
    (stamps : sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)))
    (options : TcpSegmentRfc.Rep d.options incoming.seg.options)
    (flags : incoming.seg.header.flags = Flags.ofNat sg.flags.val)
    (guard : TcpEffect.synResetWithoutDevice mem host slot sg d.options.mss = ok true)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (hold : Holds cs (toHostLog log) nm (.listen listener))
    (dispatch : Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener))
    (offer : row.offer_timestamps = tsForNewAt cs (toHostLog log) nm)
    (localAddress : incoming.s.ip.localAddress = incoming.destination)
    (accepted : incoming.Accepted) (initial : incoming.seg.isInitialSyn = true) :
    (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).controlOnly log
      (.host (.segment incoming.source incoming.destination incoming.s)) := by
  have evaluation := TcpLayerTier1.listen_syn_would_owe_reset_decoded mem host slot row d incoming.seg
    sg _ selected state offer stamps options flags
  rw [guard] at evaluation
  have outcome := congrArg Result.match evaluation
  simp only [Result.match.ok] at outcome
  have enabled := Bool.and_eq_true_iff.mp (MatchResult.ok.inj outcome).symm
  have enabledMss := Bool.and_eq_true_iff.mp enabled.1
  have noRst : incoming.seg.header.flags.rst = false := by
    simpa using (Bool.and_eq_true_iff.mp enabledMss.1).2
  apply controlOnly_of_listenSynNeedsReset reads
  refine ⟨incoming.seg, nm, listener, localAddress, accepted, initial, noRst, dispatch, hold, ?_⟩
  cases mss : incoming.seg.mssValues.head? with
  | none => simp [mss, Option.any] at enabledMss
  | some m =>
    have floored : flooredMss m + 20 ≤
        synHdrSize (tsUsedWith (tsForNewAt cs (toHostLog log) nm) incoming.seg) := by
      simpa [mss, Option.any] using enabledMss.2
    rw [noSendRoom, Bool.or_eq_true]
    exact Or.inl (List.any_eq_true.mpr
      ⟨m, List.mem_of_head? mss, decide_eq_true floored⟩)

private theorem listener_would_reset
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (slot : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row))
    (state : row.state = .Listen) (rst : (Flags.ofNat seg.flags.val).rst = false)
    (ack : (Flags.ofNat seg.flags.val).ack = true) :
    Tcp.row_would_owe_reset mem host slot seg = ok true :=
  TcpLayerRowWouldOweReset.of_run mem (.listen selected (by rw [TcpLayerArrive.has_rst, rst]) state
    (by rw [TcpLayerArrive.has_ack, ack]))

/-- A LISTEN row that needs to send a reset and has a full reset ring keeps
the transport offer blocked. The row clock still advances before refusal. At
any key: the confirm hook runs on the row before the ring is read, so a
confirming <ACK> it seats (RFC 4987 §3.6) is taken
(`listen_seated_taken_of_datagram`, from what the step reads of the datagram,
which the <ACK> case names). -/
theorem arrive_listen_reset_full_of_guard_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (reason :
      ((Flags.ofNat decoded.fields.flags.val).rst = false ∧
        (Flags.ofNat decoded.fields.flags.val).ack = true ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        syns_of dg = ok sy ∧
        ((match dg.delivery with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false) ∨
      (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
        Tcp.syn_would_owe_reset mem host slot sg decoded.options.mss net deviceMtu = ok true ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly log
          (.host (.segment (tcpToAddr src) (tcpToAddr dst) input))))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (hnb : NotBeforeInv deviceMtu mem laws host cs log) (hdue : DueInv deviceMtu mem laws host cs log)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem host now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu host cs s' l')
      host log events now (.Upward (.Transport proto dg)) := by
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
  obtain ⟨eff, start, clock, equiv, route⟩ :=
    TcpLayerCookieStash.take_with_mtu_route now net bytes sy ce decoded segment rel decode notEstablished
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_read find rowRun (by simp [state])) wire header
  have takeEq (r : Arrived) (final : Tcp M Bf Rn Rw Ow)
      (run : Tcp.take_general_with_mtu mem start net bytes sy ce eff deviceMtu = ok (r, final)) :
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, final) :=
    route r final run
  obtain ⟨actual, actualClock, effVal, clockLe, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have effEq := (Prod.mk.inj (ok_inj (actualClock.symm.trans clock))).1
  subst actual
  have equivFields := equiv
  obtain ⟨owed, _, owedLen, _, _, _, _, reports, advice, _, _, startClock, startCount, startRows, _⟩ := equivFields
  change start.clock = eff at startClock
  have startRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row start.rows slot = ok (some row) :=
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
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := nextCount, other := ?_,
             at_row := ?_ }
    · intro j other
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) j = _
      rw [nextRows j, ite_eq_right other]
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backward (some stepped)) slot = _
      rw [nextRows slot, ite_eq_left rfl]
  have rows := hrows
  have notBefore := hnb
  have wake := ((rows.slot_wf slot row selected).listener state).1
  have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only slot row selected (by simp [ClosingTimerInactive, state])).2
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
      (by rw [wake]; simp) (by rw [twFar]; simp) (by change row.state ≠ .Closed; simp [state])]
    simp only [rowNow, reportFlag, adviceFlag, stepped, next]
  have clockStart : Tcp.step_clock mem start eff = ok (eff, start) :=
    TcpLayerStepClock.step_clock_at_clock mem startClock
  have headerFits : 4 * decoded.fields.data_offset.val ≤ (Slice.len bytes).val := by
    have fits := wire.2.2.2.1
    rw [← wire.2.2.2.2.2.1, header] at fits
    simpa [Slice.len_val, Slice.length, tcpOcts] using fits
  have offsetFits : decoded.fields.data_offset.val ≤ 15 := by
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at offset
    have byteFits : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, segRead, _, _, flags, _, _, _, _, _⟩ :=
    seg_of_spec decoded (Slice.len bytes) offsetFits headerFits
  have segAdmitted : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact admitted
  -- The confirm hook on the listener: a confirming <ACK> it seats, or the host as it was.
  obtain quietRun | ⟨seated, addresses, data, synsRead, unicast⟩ :
      fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem next slot net decoded sg sy eff deviceMtu = ok next ∨
        (TcpLayerCookieListenSplit.SeatedRun mem next slot net decoded sg sy eff deviceMtu ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          syns_of dg = ok sy ∧
          ((match dg.delivery with | .Unicast => false | _ => true) ||
            (netSwap (netOf net)).localGroup) = false) := by
    rcases reason with ⟨-, -, addresses, data, synsRead, unicast⟩ | cold
    · exact (TcpLayerCookieListenSplit.confirm_cases_with_mtu laws (net := net) (decoded := decoded) (sg := sg)
        (syns := sy) (eff := eff) update.at_row).imp id
        fun seated => ⟨seated, addresses, data, synsRead, unicast⟩
    · obtain ⟨guard, -⟩ := cold sg segRead
      have synSet : (Flags.ofNat sg.flags.val).syn = true := by
        cases synBit : (Flags.ofNat sg.flags.val).syn
        · have noSyn : Tcp.syn_would_owe_reset mem host slot sg decoded.options.mss net deviceMtu =
              ok false := by
            unfold Tcp.syn_would_owe_reset
            simp only [TcpLayerArrive.has_syn, synBit, bind_ok,
              Bool.false_eq_true, ↓reduceIte]
          rw [noSyn] at guard
          cases ok_inj guard
        · rfl
      exact Or.inl (TcpLayerCookieQuiet.open_cookie_listener_quiet mem update.at_row
        (TcpLayerCookieQuiet.quiet_of_syn synSet))
  rotate_left
  · exact (TcpLayerCookieListenSplit.listen_seated_taken_of_datagram
      (v6ev := v6ev ⟨sy, ce, slot, row, eff, start, next, sg, find, selected, state, clock, equiv,
        tick, segRead, segAdmitted, seated, fun r final run => finish r final (takeEq r final run)⟩) rel addresses network data synsRead
      decode segRead segAdmitted unicast clock equiv find selected state tick seated
      (fun r final run => finish r final (takeEq r final run)) hreads hrows hnb hdue).over
  obtain ⟨legacy, readLegacy, cold, control⟩ :
      ∃ legacy,
        Tcp.row_would_owe_reset mem next slot sg = ok legacy ∧
        (legacy = false →
          Tcp.syn_would_owe_reset mem next slot sg decoded.options.mss net deviceMtu = ok true) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly log
          (tcpReading.below (downs events) (.record (.Upward (.Transport proto dg)))) := by
    rcases reason with ⟨rst, ack, -⟩ | cold
    · have originalReset := listener_would_reset mem host slot row sg rowRun state
        (by rw [flags]; exact rst) (by rw [flags]; exact ack)
      have willReset := listener_would_reset mem next slot stepped sg update.at_row state
        (by rw [flags]; exact rst) (by rw [flags]; exact ack)
      refine ⟨true, willReset, Bool.noConfusion, ?_⟩
      rw [below]
      exact controlOnly_of_row_would_owe_reset src dst net bytes input decoded segment slot sg rel
        network segRead find originalReset (by
          intro other otherSlot synSent
          obtain ⟨_, _, _, sameRow⟩ := otherSlot
          obtain rfl := Option.some.inj (ok_inj (rowRun.symm.trans sameRow))
          rw [state] at synSent
          cases synSent) wire header inputBytes
    · obtain ⟨guard, control⟩ := cold sg segRead
      have willReset : Tcp.syn_would_owe_reset mem next slot sg decoded.options.mss net deviceMtu =
          ok true := by
        rw [← guard]
        unfold Tcp.syn_would_owe_reset
        rw [update.at_row, rowRun]
        have listenStepped : stepped.incarnation.state = .Listen := state
        have listenRow : row.incarnation.state = .Listen := state
        simp only [bind_ok, listenStepped, listenRow]
        rfl
      refine ⟨if (Flags.ofNat sg.flags.val).rst then false else (Flags.ofNat sg.flags.val).ack,
        ?_, fun _ => willReset, ?_⟩
      · have listen : stepped.state = .Listen := state
        have readRst := TcpLayerArrive.has_rst sg.flags
        cases rst : (Flags.ofNat sg.flags.val).rst <;> rw [rst] at readRst
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact TcpLayerRowWouldOweReset.of_run mem (.listen update.at_row readRst listen
            (TcpLayerArrive.has_ack sg.flags))
        · simp only [↓reduceIte]
          exact TcpLayerRowWouldOweReset.of_run mem (.reset update.at_row readRst)
      · rwa [below]
  have fullNext : next.owed_len = Slice.len ((owedLaw laws).view next.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, update.owed, update.owed_len, owed, owedLen]
    exact full
  have notTimeWait : stepped.incarnation.state ≠ .TimeWait := by
    change stepped.state ≠ .TimeWait
    intro same
    rw [state] at same
    cases same
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem next slot net decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss deviceMtu stepped update.at_row notTimeWait
  have taken : Tcp.take_general_with_mtu mem start net bytes sy ce eff deviceMtu = ok (.Untaken, next) := by
    refine TcpLayerTakeGeneral.of_run_with_mtu mem (.kept clockStart decode segRead segAdmitted
      (.row startFind tick quietRun ?_))
    cases legacy with
    | true => exact .refused handoff ((owedLaw laws).as_ref next.owed) fullNext readLegacy
    | false => exact .refusedSyn handoff ((owedLaw laws).as_ref next.owed) fullNext readLegacy (cold rfl)
  have arrive := finish .Untaken next (takeEq .Untaken next taken)
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now)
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
    TcpLayerTopRowsInvPlusArrive.recordsStep_of_rowBump
      ⟨nextRel, reads1, nextRowsInv, nextNb, nextDue, update.count.trans startCount, slot, row, eff,
        selected, rowLe, fun j other => (update.other j other).trans (startRows j), update.at_row⟩,
    timing, onTime⟩⟩


theorem arrive_listen_reset_full_of_guard
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (reason :
      ((Flags.ofNat decoded.fields.flags.val).rst = false ∧
        (Flags.ofNat decoded.fields.flags.val).ack = true ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        syns_of dg = ok sy ∧
        ((match dg.delivery with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false) ∨
      (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
        Tcp.syn_would_owe_reset mem host slot sg decoded.options.mss net deviceMtu = ok true ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly log
          (.host (.segment (tcpToAddr src) (tcpToAddr dst) input))))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := rel.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => related.1)
    (arrive_listen_reset_full_of_guard_with (v6ev := fun _ => v6ev) now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admitted find selected state full inputBytes below reason finish
      hreads hrows hnb hdue)

#print axioms arrive_listen_reset_full_of_guard_with

/-- The ordinary LISTEN ACK leaves the offer blocked when its reset ring is full,
unless the confirm hook seats it (RFC 4987 §3.6): then it is taken. -/
theorem arrive_listen_reset_full
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = true)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (synsRead : syns_of dg = ok sy)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) :=
  arrive_listen_reset_full_of_guard (v6ev := v6ev) now proto dg src dst net bytes sy ce input decoded slot row
    rel prepare network decode admitted find selected state full inputBytes below
    (Or.inl ⟨rst, ack, addresses, data, synsRead, unicast⟩) finish

#print axioms arrive_listen_reset_full_of_guard
#print axioms arrive_listen_reset_full

end TcpLayerTopHandshakeListenBackpressure
