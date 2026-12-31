import TcpLayer.Lemmas.Handshake.Cookie.Probe.Take
import TcpLayer.Lemmas.Handshake.Cookie.Seated.ReplyPaced
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Classify
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Valid
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Fields
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Records
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Host
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Rows
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Front
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Parts
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Admitted
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Groups
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Records
import TcpLayer.Lemmas.Handshake.Cookie.Confirms
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Lemmas.Late.AnsweredKept

/-!
# The seated window probe step, composed

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: one general-path call at the device
MTU on a LISTEN row the lookup named seats the connection a window probe's
cookie stands for (: the rebuilt <SYN> at ISN SEG.SEQ
accepted, ISS at SEG.ACK-1, the <SYN,ACK> marked sent, retransmit armed) and
gives the seated SYN-RECEIVED row the probe in the same call. The probe lies
outside the row's window, so the row stays SYN-RECEIVED and owes the <ACK>.
The record of the LISTEN row logs the rebuilt <SYN> (), the rebuilt
<SYN,ACK> () and the probe (), with no reaction entry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopHandshakeArriveBase TcpLayerTopDataHostBurst TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieCompose TcpLayerCookieListenSplit

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The seated window probe step.** See the module comment. -/
theorem probe_seatOut {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize}
    {after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {start clocked : Tcp M Bf Rn Rw Ow} {startNow clock : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net0 : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {at_ : Usize} {row : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)}
    {codec : cookie.CookieCodec} {row2 listener accepted seatedRow : conn.Conn Bf Rn}
    {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {back : Option (conn.Conn Bf Rn) → Rw}
    {free sent : U64}
    (F : SeatFront mem laws config key cookieKey deviceMtu after l events h start clocked startNow clock proto dg
      srcA dstA net0 bytes syns segIn decoded seg sg at_ row)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (hNB : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (hDue : DueInv deviceMtu mem laws after cs (l ++ events))
    (v6ev : TcpEffect.V6Device net0 deviceMtu)
    (keyc : after.cookies = some codec)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (slot2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some row2))
    (state2 : row2.incarnation.state = .Listen)
    (readEnds : ends_of net0 decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (cookieOk : cookie.Tcp.cookie_of mem after ends sg clock = ok (some (peerMss, peerIsn)))
    (route : TcpEffect.deviceMss ends.network (TcpEffect.confirmMtu after deviceMtu) ≠ 0#u64)
    (admitted : syn_ignored_at syns net0 = ok false ∧ TcpEffect.mappedOf net0 = false)
    (slotMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows at_ =
      ok (some listener, back))
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends clock
        (TcpEffect.confirmMtu after deviceMtu) = ok accepted)
    (room : conn.Conn.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieEdged accepted) = ok free)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (probe : peerIsn = sg.seq) :
    SeatOut mem laws config key cookieKey deviceMtu after cs l events h start startNow clock proto dg
      net0 bytes syns ce := by
  -- The hook's run.
  have confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net0 decoded sg syns clock deviceMtu =
      ok { after with rows := back (some (TcpEffect.cookieSynAckSent seatedRow sent clock)) } :=
    TcpEffect.open_cookie_listener_of_run mem
      (.seated keyc bits slot2 state2 readEnds cookieOk route admitted slotMut acceptSyn room seatIss
        synAckEnd)
  -- Between calls the stash is 0, so the hook seated at the device MTU.
  have mtuEq : TcpEffect.confirmMtu after deviceMtu = deviceMtu := by
    unfold TcpEffect.confirmMtu
    split
    · next zero => rw [zero]; exact F.rel.clock_inv.cookie_ack_mtu_zero
    · rfl
  rw [mtuEq] at route acceptSyn
  -- The listener the hook seated on is the LISTEN row.
  have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ =
      ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := F.slot; exact hr
  have hlistener : listener = row := by
    obtain ⟨o, b', read, write⟩ := laws.rows.1 after.rows at_
    rw [slotMut] at write
    have same := (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
    rw [← same, hrow] at read
    exact (Option.some.inj (TcpLayerScoreboard.ok_inj read)).symm
  rw [hlistener] at slotMut acceptSyn
  set L := l ++ events with hL
  set c := TcpEffect.cookieSynAckSent seatedRow sent clock with hc
  -- The seat.
  have run : Run mem laws config key cookieKey deviceMtu after cs L at_ row clock sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent :=
    ⟨hRows, hNB, F.slot, F.lis, by rw [accept_now]; exact acceptSyn, seatIss, synAckEnd,
      F.rel.clock_inv.device_mtu_range⟩
  -- The seated row.
  obtain ⟨st0, -, -, gen0, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  -- The segment, the ends, the pair and the network.
  obtain ⟨x, hrecv, hxhdr, hrel, hfit, hdata⟩ := ack_segment F.dec F.seg_eq
  obtain ⟨hpair, hnetE, hlp, hrp⟩ := seat_ends F.net_of readEnds
  set net := netSwap (netOf net0) with hnet
  set p : Pair Address := ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
    ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ with hp
  have pairNet : network p = some net := F.net_pair _ _
  have localNet : net.localAddress = tcpToAddr dstA := TcpLayerTopRecoverable.network_localAddress pairNet
  obtain ⟨noOptions, noRoute, unspec⟩ := segIn_meta F.below_eq
  have localGroup : net.localGroup = false := by
    have hb := F.bcast_eq
    rw [F.not_broadcast] at hb
    simp only [Bool.false_eq, Bool.or_eq_false_iff] at hb
    exact hb.2
  -- The take: the row owes the <ACK> and is written back.
  obtain ⟨sack, sackLen, ce', c', back3, hrun, nonProc, owes, ackOwed, rowEq, write3, htake⟩ :=
    probe_take F.advance F.lookup F.dec F.seg_eq F.ign run probe confirm slotMut readEnds bits
      hrel hfit (by rw [← F.clock_after]; exact F.rel.clock_inv.clock_lt_far)
  -- The record in LISTEN.
  obtain ⟨-, inc, hlast, hrm_old, -⟩ := (hRows.slot_wf at_ row F.slot).listener F.lis
  obtain ⟨init, hcs⟩ := List.getLast?_eq_some_iff.mp hlast
  set nm := slotRecordId at_ row with hnm
  have hrec_nm := hR.1 nm hrm_old.in_names
  rw [hcs] at hrec_nm
  have hmem : inc ∈ init ++ [inc] := List.mem_append_right _ (List.mem_singleton_self _)
  have hclean := TcpLayerTopHandshakeArriveListenSyn.listen_clean_of_history hrm_old F.lis hrec_nm
  have hstart := TcpLayerTopHandshakeListenSynTrace.inc_start_fresh_or_listen hrec_nm hclean.1
  have awaiting := (hrm_old.listen_sync F.lis).2.1
  have hhost : ∀ e ∈ toHostLog L, ∀ ta, e.time = some ta → ta ≤ clock.val := by
    intro e he ta hta
    rw [← F.clock_after]
    exact F.rel.clock_inv.host_time_le e he ta hta
  have before : ∀ e ∈ entries inc.log, e.time ≤ clock.val :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hhost hrm_old.in_names inc
      (by rw [hcs]; exact hmem)
  have hRclock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L clock =
      clock.val := by
    unfold Rfc.clock
    rw [← F.rel.clock_inv.clock_eq, F.clock_after]
    exact Nat.max_eq_right (callTime_le clock)
  -- The cookie's tag and the confirmation.
  have htag := seat_tag (keyc.symm.trans F.rel.clock_inv.cookie_key_sync)
  have hconf : Cookie.confirms (TcpLayerCookieTag.tcpCookieTag codec.key) net clock.val x =
      some (peerMss.val, UInt32.ofBitVec peerIsn.bv) := by
    have h0 := TcpLayerCookieConfirms.confirms_of_cookie_of mem x keyc cookieOk
      (by simp only [hxhdr, hrp]) (by simp only [hxhdr, hlp]) hrel.seq hrel.ack hrel.flags
    rwa [hnetE] at h0
  have localPort : ends.local_port = row.ends.local_port :=
    TcpLayerCookieFinal.seated_localPort readEnds F.takes.1.2.1
  -- The record's entries.
  set localMss := c.incarnation.agreed.receive_mss.val with hlocalMss
  set a := seatAgreed peerMss.val with ha
  set r := synRx clock.val net segIn x (UInt32.ofBitVec peerIsn.bv) peerMss.val with hr
  set rm := segIn.ip with hrm
  set s := synAckTx clock.val net x (UInt32.ofBitVec peerIsn.bv) localMss with hs
  set sm := seatSm net (entries inc.log) with hsm
  set y := probeRx c clock.val segIn x [] with hy
  set ym := segIn.ip with hym
  set evs := openEvs nm p r rm s sm y ym with hevs
  have op : ProbeOpening deviceMtu laws (config.places (slotRecordId at_ row)) key L nm row inc clock sg ends peerMss peerIsn net
      (TcpLayerCookieTag.tcpCookieTag codec.key) localMss p a r rm s sm y :=
    { matched := hrm_old
      clean := hclean
      checked := ⟨_, _, hrec_nm.incOk inc hmem⟩
      start := hstart
      before := before
      localBound := localBound_of_takes F.takes
      confirms := hconf
      ackSeg := hrel
      synSeg := rfl
      synAckSeg := rfl
      ackAt := rfl
      synAt := rfl
      synAckAt := rfl
      synTaken := rfl
      synAccepted := rfl
      synQueued := rfl
      synPassive := rfl
      synFresh := rfl
      synCe := rfl
      synAckEct := rfl
      pair := hpair
      network := pairNet
      device := TcpEffect.v6Device_ends_of readEnds v6ev
      agreedMss := rfl
      agreedRcv := rfl
      agreedSnd := rfl
      agreedTs := rfl
      agreedPaws := rfl
      probe := probe
      answered := rfl }
  have clockFar : clock.val < seq.FAR.val := by
    rw [← F.clock_after]; exact F.rel.clock_inv.clock_lt_far
  -- The probe is answered with an <ACK>, not processed, so it paces no reply.
  have notPaced : y.d.throttled = false := by
    rw [hy]
    simp [probeRx, openRx, rxReplyPaced]
  have ack : ProbeAck mem laws c c' sg bytes sack sackLen ce' y :=
    { bits := bits, fit := hfit, run := hrun, nonProc := nonProc, owes := owes, ackOwed := ackOwed,
      rowEq := rowEq, data := hdata, verdict := rfl, inWindow := rfl, rcvNxt := rfl, rcvWnd := rfl,
      queued := rfl, ceHonored := rfl, throttled := notPaced }
  have ctx : ProbeCtx mem laws config key cookieKey deviceMtu after cs L at_ row clock sg ends peerMss peerIsn
      accepted free seatedRow sent nm inc net (TcpLayerCookieTag.tcpCookieTag codec.key) localMss p a r rm s
      sm y bytes sack sackLen ce' c' :=
    ⟨run, op, rfl, localPort, ack, clockFar⟩
  -- The rebuilt <SYN> arrives as the probe did, from a source the seat admitted.
  obtain ⟨srcValid, srcSpec⟩ := admitted_source r.seg (by rw [op.synSeg]; rfl) F.net_of F.syns_eq
    admitted.1 F.srcv_eq unspec
  -- The open's protocol log meets the event rules.
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 a
      [.received r, .sent s, .received y] :=
    probe_valid ctx (by
        rw [F.bytes_eq]
        exact received_swap _ _ _ hrecv)
      (F.loc_eq.trans localNet.symm) noOptions noRoute F.not_broadcast srcValid srcSpec localGroup
  -- The host the take leaves.
  set s3 : Tcp M Bf Rn Rw Ow := { after with rows := back (some c) } with hs3
  set final : Tcp M Bf Rn Rw Ow := { s3 with
    rows := back3 (some c')
    reports_owed := c'.reports.pending || after.reports_owed } with hfinal
  obtain ⟨cnt1, rows1⟩ := laws.rows.2.1 after.rows at_ row back slotMut c
  obtain ⟨cnt3, rows3⟩ := laws.rows.2.1 (back (some c)) at_ c back3 write3 c'
  have hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows :=
    cnt3.trans cnt1
  have hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows at_ =
      ok (some c') := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back3 (some c')) at_ = _
    rw [rows3 at_]; simp
  have hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := by
    intro j hj
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back3 (some c')) j = _
    rw [rows3 j, rows1 j]
    simp [hj]
  -- The final row: the seated row owing the <ACK>.
  obtain ⟨start0, -, -, hseat⟩ := run.closed
  have rowFacts := run.rowFacts
  have hgen : c'.generation = row.generation := by
    rw [nonProc.eq]; exact gen0
  have hreports : c.reports = row.reports := by
    rw [hc, hseat]; exact rowFacts.reports
  have hreports' : c'.reports = row.reports := by
    rw [nonProc.eq]; exact hreports
  have hsr : c'.state = .SynReceived := by
    rw [nonProc.eq]; exact st0
  have hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu final
      (L ++ evs) at_ c' (probeOf inc p a r rm s sm y ym) :=
    congrArg config.places (TcpLayerTopCloseRowEnd.recordId_same hgen) ▸ probe_procRowOk ctx (by show clock.val ≤ after.clock.val; rw [F.clock_after])
  -- The host groups, with no reaction.
  obtain ⟨hclk', hq', hNB', hDue', logged, openFirst⟩ :=
    TcpLayerCookieInv.seated_groups (s' := final) (now := clock) (init := init) (urg := none)
      (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (es := [])
      (rest := [])
      F.rel hRows hNB hDue F.slot F.lis rfl hRclock.symm rfl rfl (fun e he => by cases he)
      (fun _ e he => by cases he) (fun n hn => by cases hn)
      (by show after.clock.val = max (callTime clock) after.clock.val
          rw [F.clock_after]; exact (Nat.max_eq_right (callTime_le clock)).symm)
      rfl rfl rfl rfl rfl
      (by
        show (c'.reports.pending || after.reports_owed) =
          (after.reports_owed || row.reports.pending || c'.reports.pending)
        rw [hreports']
        cases hro : after.reports_owed with
        | false =>
          rw [F.rel.host_queue.reports_owed_sound hro at_ row F.slot]
          simp
        | true => simp)
      rfl rfl rfl rfl rfl rfl hs2_cnt hs2_ne hs2_at hgen
      (Nat.le_of_eq (congrArg UScalar.val (show c'.now = final.clock by
        show c'.now = after.clock
        rw [nonProc.eq]; exact now0.trans F.clock_after.symm)))
      (by rw [hsr]; intro h0; cases h0)
      (by
        rw [rowEq]
        show c.cold_mask.val &&& conn.COLD_DEFERRED.val = 0
        rw [hc, hseat]; exact rowFacts.notDeferred)
      (fun _ => by
        rw [rowEq]
        show c.retrans.negative_advice_owed = false
        rw [hc, hseat]; exact rowFacts.noAdvice)
      (fun _ => by
        refine ⟨by rw [hreports'], ?_⟩
        unfold rowPendingReports
        rw [hreports'])
      (fun n hn => by cases hn)
      (by rw [List.append_nil]; exact hok)
      (fun finite => absurd (by rw [rowEq]; exact run.seatedFacts.timerPersist) finite)
      (by
        rw [TcpLayerCookieHost.openInc_entries, List.append_nil]
        exact TcpLayerLetGo.answered_of_start hclean.1 (by simp))
      (by
        rw [rowEq]
        show c.send_cold.ts_bytes_at = 0#u64
        rw [hc, hseat]; exact rowFacts.stamped)
      (.of_opening (hok.slot_wf.connected (by rw [hsr]; trivial)).matched.1 (.inr (.inr hsr)))
  rw [List.append_nil] at hclk' hq' hNB' hDue' logged openFirst
  -- The host half.
  obtain ⟨hkept, hR', hAt, hOnTime⟩ :=
    probe_seat_host_and_ontime (s2 := final) (row' := c') (now := clock)
      (b := .Upward (.Transport proto dg)) (init := init)
      (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (net := net)
      (peerMss := peerMss.val) (localMss := localMss)
      F.rel hR hRows htag F.slot F.lis hcs hclean F.takes F.net_of rfl awaiting pairNet
      ⟨by rw [probeRx_seg, hxhdr], by rw [probeRx_seg, hxhdr]⟩ before hRclock.symm hconf rfl rfl rfl rfl
      hvalid (localBound_of_takes F.takes) rfl rfl
      ⟨by
          show discardsSyn r.arrival = false
          simp [discardsSyn, hr, synRx, ackArrival, F.not_broadcast, srcValid, srcSpec],
        by show discardsBroadcast r.arrival = false; exact F.not_broadcast,
        by rw [show r.arrival.segment = r.seg from rfl, op.synSeg]; rfl,
        by rw [show r.arrival.segment = r.seg from rfl, op.synSeg]; rfl,
        by rw [show r.arrival.segment = r.seg from rfl, op.synSeg]; rfl, Or.inl rfl⟩
      admitted.2 rfl rfl
      (by
        show (discardsBroadcast y.arrival || discardsSyn y.arrival) = false
        have hnosyn : x.header.flags.syn = false := by
          rw [hrel.flags]; exact (TcpLayerCookieTag.ack_only_flags sg.flags bits).2.1
        simp [discardsBroadcast, discardsSyn, hy, probeRx, openRx, ackArrival, F.not_broadcast, hnosyn])
      rfl rfl noRoute
      (fun h0 => by simp [hy, probeRx, openRx, ackArrival, noRoute] at h0)
      (F.loc_eq.trans localNet.symm) rfl (F.loc_eq.trans localNet.symm) rfl ⟨rfl, rfl⟩ ⟨rfl, notPaced⟩
      F.below_eq hclk' hq' hs2_cnt hs2_at hs2_ne hgen (by rw [hsr]; trivial)
  --  after.
  have hrows' := probe_rowsInv (values := op.firstOf) (s2 := final) (init := init)
    (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym) (net := net)
    (peerMss := peerMss.val) (localMss := localMss) hR hRows F.slot F.lis hcs hclean F.takes F.net_of rfl hconf
    rfl rfl rfl rfl rfl rfl hR' hclk' hs2_cnt hs2_at hs2_ne rfl hgen hsr hok
  -- The final row's records, and the records step.
  obtain ⟨hrecs, hretry⟩ := probe_records ctx
  have hstep := TcpLayerCookieRows.seated_recordsStep (s2 := final) (init := init) (es := []) (rest := [])
    (inc := inc) (p := p) (a := a) (r := r) (rm := rm) (sx := s) (sm := sm) (y := y) (ym := ym)
    hRows F.slot F.lis rfl rfl (fun e he => by cases he) hs2_cnt hs2_at hs2_ne hgen
    (by rw [hsr]; trivial) (by rw [hsr]; nofun)
    (by rw [List.append_nil]; exact hR') (by rw [List.append_nil]; exact hrows')
    (by rw [List.append_nil]; exact hNB') (by rw [List.append_nil]; exact hDue')
    hrecs hretry
  rw [List.append_nil] at hstep
  obtain ⟨cs', reads', rows', nb', due', -⟩ := id hstep
  refine ⟨.Row at_, final, evs, htake, ?_, ?_, ?_, hstep, ?_⟩
  · exact ⟨hkept, hclk', hq', ⟨cs', reads', rows', nb', due'⟩, logged, openFirst⟩
  · rw [← hRclock]; exact hAt
  · have h0 := hOnTime hrows'
    rw [hRclock] at h0
    exact h0
  · refine TcpLayerTopJoin.RetiresWaits.of_listener_action F.slot hs2_ne (.inr ?_)
    refine ⟨⟨some p, none, .rebuilt (.received r rm)⟩, r, rm, ?_, rfl⟩
    change rebuiltRxEv nm p r rm ∈ evs
    exact List.mem_cons_self

#print axioms probe_seatOut

end TcpLayerCookieProbe
