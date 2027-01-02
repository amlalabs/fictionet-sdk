import TcpLayer.Lemmas.Data.General.Go.SameAck.React.TakeGeneralGoSliceReact.SameAckProcRowOk
import TcpLayer.Lemmas.Close.Spec.SlotEnds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-! ## The processed row with the reaction -/

variable {M Bf Rn Rw Ow : Type}


open TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoLog (procInc)

/-- The same-ACK slice of `GoStep` from the host's take call, with quiet reaction
entries `rs` after the arrival. The host `s` meets `TcpTopRel`;
`TcpEffect.takeGeneral` runs on octets that decode to `sg` and select the
ESTABLISHED row `c` in slot `at_`, `arrive_open_with` reaches
`arrive_open_general_with` (`hroute`), and the segment carries <ACK> but no
RST, SYN, FIN or URG, is accepted, acknowledges SND.UNA, and
`arrive_ack_with` answered `Go`. Then the call answers `.Row at_`, and the
host with the processed row `c'` written back meets `TcpTopRel` against the
log with the step's events, on time: the record's new last log is
`procInc inc (.received x m :: rs)` and the host's events are `procEv` and
one `reactCall` per entry of `rs`. `hrs`, `hrt`: each entry is a congestion
record, `cwndReduced` or a loss detection at the call's clock; `hstep`: the
reaction is justified after the receive (`TcpLayerTopDataGeneralGoReact.ReactionStep`).
The fields of the processed row's match that follow from the run and the old
row are proved here against this log (`go_slice_match_fields` for the arrival
alone, carried over the reaction by `react_frame` and `react_kept`);
`no_pending_obl` comes from `hstep`; the eight it names are named here in
`hfields` against this log. -/
theorem take_general_go_slice_react
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max (callTime now) s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ offers, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes (TcpEffect.ceOf traffic) offers =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the reaction after the receive: quiet reaction entries at the call's clock, justified
    -- after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, QuietReact e) (hrt : ∀ e ∈ rs, e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: rs))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync → f ≠ .edge_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .window_offered → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .device_mss_sync → f ≠ .v6_device → f ≠ .smss_le_send_mss → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .early_fin_below_edge → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer → f ≠ .unacked_rx_le → f ≠ .window_probe_sync →
      f ≠ .early_last_newest → f ≠ .orphan_release → f ≠ .passive_binding_sync → f ≠ .release_orphaned →
      f ≠ .ka_owed_rxs_due →
      f ≠ .invalid_ack_sync →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      TcpEffect.takeGeneral mem s netR bytes sy traffic now deviceMtu = ok (.Row at_, s') ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ =
        ok (some (TcpEffect.waitedRow c')) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate)  := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨rows', htake, hcnt, hat, hother⟩ :=
    take_general_go_row mem laws s netR bytes sy traffic now hdec hsg hign hfind hslot hest hnow hquiet
      hfar hroute hrun
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  -- the processed row's cold mask is sound (`go_slice_cold_mask_sound`)
  have h_cold_mask_sound : ColdMaskSound c' := by
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    exact go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env hwf.recv_wf
      hwf.early_runs hle (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hverd) hbytes
  obtain ⟨hready, t_st, t_agr, t_reset, -, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, -, -, -, -, t_iss, t_una, -, -, t_rtt, -, -, -, -, -, t_est'⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) hnoKept) hfin (Or.inl hverd) hnoadv
    (fun h _ => hce_back h) hbytes hdata samp hsamp
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hclk_t : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hnow_t : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [hclk_t]; exact hnow
  let s' : Tcp M Bf Rn Rw Ow := { s with
    clock := c.now
    rows := rows'
    reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
    advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
  -- the receive and its reaction (`goStep_slice_react`); no URG, so no urgent report
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hactive : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive (by rw [hest]; trivial) arv hingress
  obtain ⟨c5, c6, -, -, hearly, hkept, hout⟩ := TcpLayerTopDataGeneralGoReact.goStep_slice_react (s' := s')
    (hcompat := TcpLayerTopDataGeneralGo.crossingAckCompatible_of_textIss hRows hslot env hmatch0 (Or.inl hest) hkiss)
    (Secret := Unit) (cfgOf := fun _ => tcpNamedConfigOf config.receive_bytes deviceMtu key) (secret := ())
    (traceNet := TcpSegmentRfc.netOf netR) (tolPpm := 0)
    hrel hR hRows hslot hcs_nm hmatch0 env hnow_t hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin (Or.inl hverd) hurgp hnoadv (fun h _ => hce_back h) hbytes
    hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch hfresh rs (fun e he => ⟨quietReact_reaction (hrs e he), hrt e he⟩) hstep
    hsettle hloss
  have noFinKept : keptPeerFin c6 = none := by
    rw [← hkept]
    exact TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin hfin0 (Or.inl hverd) hbytes hnoKept
  simp only [noFinKept, Option.toList, List.append_nil] at hout
  have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (by rw [← hseg.flags]; exact hurg)
  have hnone : TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport TcpLayerTopDataGeneralGoTextUrg.urgentNotify
    simp [mask]
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp := by
    rw [hx, hearly]
  have hx6' : x = openRx c c.now.val (List.map (fun b => UInt8.ofNat b.val) bytes.val) arv
      .process (ce' && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp := hx6
  rw [← hx6'] at hout
  simp only [hnone, TcpLayerTopDataProcBurst.optEntry, List.nil_append] at hout
  obtain ⟨-, hnp2, himp⟩ := hout
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) := by
    rw [hinc']; exact hnp2
  -- the old log and the log with the arrival alone are established
  have hsyn_acked : c'.send.una ≠ c'.send.iss := by
    intro he
    rw [t_una, t_iss] at he
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
      rw [hest] at hs <;> cases hs
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)
  have hest_old : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss.2.2.2.1, decide_eq_true oldSynAcked]
    rfl
  have hact : x.d.action = .process := by rw [hx]; rfl
  have haccept : x.d.verdict = .accept := by rw [hx]; exact hverd
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hest1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    rw [hx]; exact t_est
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hest]
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hmatch0.not_ended
  have hreact : ∀ e ∈ rs, TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
    fun e he => quietReact_react (hrs e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj rs := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
      RowReadyOrDeferred c' := by
    intro hne
    apply hready
    -- an established row holds no SYN,ACK retry
    refine (hDue.owed_conn_replies at_ c inc hactive ?_).resolve_right (fun held => ?_)
    · rwa [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hne
    · exact conn.State.noConfusion (hest.symm.trans held.2.1)
  -- the fields of the match: those `go_slice_match_fields` proves for the arrival alone,
  -- carried over the reaction (`react_frame`, `react_kept`), and the named ones
  have hfields1 := go_slice_match_fields (hkiss := Or.inl hkiss) (inc' := procInc inc [Entry.received x m])
    (l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]) hRows hdec hsg hslot (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hgo hrun
    hmatch0 env harv hdisc hce hrst hsyn hack hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) hnoKept)
    hfin (Or.inl hverd) hnoadv (fun h _ => hce_back h) m samp hsamp
    (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]; exact hx)
    rfl rfl
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    (rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (hrs e he))
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ rs
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hmatch_fields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync → f ≠ .edge_sync →
      f ≠ .orphan_release → f ≠ .window_probe_sync →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f hts hack_timer hsnd hedge_f _ probes
    by_cases ho : f = .no_pending_obl
    · subst f
      exact hnp'
    by_cases hka_rxs : f = .ka_owed_rxs_due
    · subst f
      rw [hinc']
      exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact hreact
        (by rw [← hinc']; apply hfields <;> intro hcontra <;> cases hcontra)
    by_cases hopen : f = .cong_sync ∨ f = .ecn_sync ∨ f = .owed_sync ∨ f = .alive_sync ∨
        f = .ack_allowance_sync ∨ f = .retrans_sync ∨ f = .karn_sync ∨
        f = .retrans_timer_ge_lastSend
    · rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hfields <;> intro hcontra <;> cases hcontra)
    by_cases hls : f = .listen_sync
    · subst f
      intro state
      rw [t_st] at state
      rw [hest] at state; cases state
    by_cases hlc : f = .syn_recv_listen_carried
    · subst f
      intro state
      rw [t_st] at state
      rw [hest] at state; cases state
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    by_cases hcubic : f = .cubic_sync
    · subst f
      apply hfields <;> intro impossible <;> cases impossible
    by_cases hsc : f = .stream_closed
    · subst f
      apply hfields <;> intro impossible <;> cases impossible
    by_cases hpbs : f = .passive_binding_sync
    · subst f
      rw [hsplit, hl1]
      exact passive_binding_sync_quiet (by apply hfields1 <;> intro impossible <;> cases impossible)
        (fun e he => Or.inl (hrs e he))
        (nonOpen_urgent_react (slotRecordId at_ c) 0 none rs (fun e he => Or.inl (hrs e he)))
    rw [hsplit, hl1]
    exact react_frame f h6 (fun o hor => hkept o (reads_kept f h1 h2 h7 h6 hls hlc ho hcubic hsc hpbs o hor))
      (hfields1 f hts hack_timer hsnd hedge_f ho h1 h2 h3 h4 h5 h6 h7 h8 hcubic hsc hka_rxs probes)
  -- the row clauses the run and the old row give
  have sameName : slotRecordId at_ c' = slotRecordId at_ c := TcpLayerTopCloseRowEnd.recordId_same t_gen
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor (config.places (slotRecordId at_ c')).receive_bytes.val ∧
        c'.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by rw [hest] at hh; cases hh),
      (fun hh => by rw [hest] at hh; cases hh),
      (fun hh => by rw [hest] at hh; cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor (config.places (slotRecordId at_ c')).receive_bytes.val
         | _, .On => tcpShiftFor (config.places (slotRecordId at_ c')).receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr, sameName]
    exact h0
  have hncl0 : c.state ≠ .Closed := by rw [hest]; intro hh; cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r2_syn_ms = conn.r2SynMs ∧
      c'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT :=
    ⟨by rw [t_r2s.1]; exact hRows.retrans_limits_wf at_ c hslot,
     by rw [t_r2s.2]; exact hRows.next_rtt_default at_ c hslot⟩
  have h_ts_offset_sync : TsOffsetSync key c' :=
    (hRows.ts_offset_sync at_ c hslot).of_stamps (fun _ => hft)
      (by rw [t_st]; intro hss; rw [hest] at hss; cases hss) t_ends t_tso (by rw [t_agr])
  have h_live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None :=
    fun _ => by rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor c'.recv_buffer.size.val =
      tcpShiftFor (config.places (slotRecordId at_ c')).receive_bytes.val := by
    rw [t_slen, sameName]; exact hRows.rx_shift_eq at_ c hslot
  obtain ⟨-, -, -, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) hnoKept) hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes hdata
    samp hsamp l' inc'
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have oldRtoFloor := (timerWf.connected hft).rto_min
  have oldRtoCap := (timerWf.connected hft).rto_max
  have recvRoom := (timerWf.connected hft).window_storage
  have rtoRange := go_slice_rto_range (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_wf
    timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes oldSynAcked (hNB.rtt_min_floor at_ c hslot).2 oldRtoFloor oldRtoCap
  obtain ⟨persist, -, state, nowEq, configEq⟩ :=
    go_slice_persist (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_wf
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    exact persist.floor (le_of_eq (by rw [nowEq])) (by have := rtoRange.1; omega)
      env.probe_late (hNB.persist_floor at_ c inc hactive) finite
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have hok : ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' := by
    rw [← congrArg config.places sameName]
    exact same_ack_procRowOk_react (s' := s') (sameName := sameName)
      (cfgOf := fun _ : Unit => tcpNamedConfigOf config.receive_bytes deviceMtu key) hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
      (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) hnoKept)
      hfin (Or.inl hverd) hnoadv (fun h _ => hce_back h) samp hsamp m
      (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]; exact hx) (fun e he => Or.inl (hrs e he)) hinc' hl' hmatch_fields
      (fun hui => by
        rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui with h | h | h | h <;>
          rw [hest] at h <;> cases h)
      (TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest) (by rw [hcs_nm]; simp)
        hmatch0
        (by
          have order := env.iss_le_una
          have past : c.send.una.val ≠ c.send.iss.val := fun same => by
            rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 (UScalar.eq_of_val_eq same)
              with h | h | h | h <;> rw [hest] at h <;> cases h
          omega)
        env.una_le_max)
      h_cold_mask_sound
      h_live_no_reset
      h_live_no_close_report
      h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync h_receive_shift_sync h_pre_sync_clean
      rtoRange ⟨persistFloor, (fun tw => by
        rw [state, (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          (Or.inl hest) hgo).eq_of_ne (by rw [hest]; intro e; cases e), hest] at tw
        cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies (by show s.clock.val ≤ c.now.val; omega)
      (by show c.now.val ≤ c.now.val; exact Nat.le_refl _)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) keepHold hready
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
      (fun _ _ he hlen _ _ _ => .inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      (fun back buffered => .inl (t_len (by rw [back]; omega))) (fun waits => .inl (t_fin waits))
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      h_pending_reset_tracked (fun h => False.elim (h hnp'))
  -- the RTO estimate: the arrival and its reaction leave it as it was
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    have hsplit2 : entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs := by simp
    have hestp : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
      rw [TcpLayerTopDataRfc.proj_append]; exact hest1
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    show rtoAfter _ inc.agreed _ = _
    rw [hsplit2, (rto_append_quiet _ _ _ _ hestp (fun e he => Or.inl (hrs e he))).1,
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest_old trivial]
  have hrtt : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    rw [t_rtt, rtoEq]; exact id
  subst hx6 hinc' hl'
  have hout := himp hok (fun _ => hrtt (contained hft))
  -- The row produced no new negative advice.
  have hadv : s'.advice_owed = s.advice_owed := by
    show (s.advice_owed || c.retrans.negative_advice_owed) = s.advice_owed
    cases hs : s.advice_owed
    · rw [hrel.host_queue.advice_owed_sound hs at_ c hslot]; rfl
    · rfl
  obtain ⟨related, stamped, onTime⟩ :=
    arrive_process_step_rel_of_out (s' := s') hrel hR hRows hNB hDue hslot
      (by rw [hest]; trivial) hcs_nm hmatch0 hb hout (by show c.now.val = _; exact hnow)
      rfl rfl rfl rfl rfl rfl hadv rfl rfl hcnt hother hat
  exact ⟨rows', htake, hat, related, stamped, onTime, hrtt⟩

#print axioms take_general_go_slice_react

end TcpLayerTopDataGeneralGoSameAckReact
