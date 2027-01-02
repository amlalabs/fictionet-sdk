import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Reopen.RetainedOffer
import TcpLayer.Lemmas.Close.Arrive.TimeWait.DiscardObservation
import TcpLayer.Lemmas.Close.Arrive.TimeWait.DonorRun
import TcpLayer.Lemmas.Close.Arrive.TimeWait.FinishReset
import TcpLayer.Lemmas.Close.Arrive.TimeWait.FinishStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwBranchClassify
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.WaitedStill

/-! # The retained TIME-WAIT donor processes the arrival itself

A TIME-WAIT arrival that the host did not hand to a listener (`RetainedTimeWait`:
no SYN, no listener on the port, a SYN the listener's offer judges stale, or a
listener that cannot take it) is processed by the TIME-WAIT row.

* The row discards a bare SYN that is stale under the offer the host read, or that
  lacks Timestamps on a connection that negotiated them: the row stays as its wake
  check left it and the host log gains one silently dropped `.received`
  (`time_wait_discard_observation`, `finish_tw_stay`).
* Any other segment takes the ordinary TIME-WAIT receive (`tw_branch_classify`):
  the row stays (`finish_tw_stay`) or an exact RST closes it (`finish_tw_reset`).

A silently dropped bare SYN is recorded with the offer the host read, the first
matching listener's or the row's own (`retained_offer_read`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveHandoff

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The donor row answers a retained arrival itself: a discarded SYN leaves the
row as its wake check left it, any other segment takes the ordinary TIME-WAIT
receive. -/
theorem retained_time_wait_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue row (effNow s now) = false)
    (hnot_ut : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ (effNow s now).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (offerRead : row.settings.offer_timestamps =
      tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (hchal : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (hopen : ∀ (c' : conn.Conn Bf Rn) (x : Rx) (now1 : U64),
      TwStayRel deviceMtu row c' now1 inc x → TwStayOpen row c' inc x)
    (frame : RetainedTimeWait mem laws config key cookieKey deviceMtu s cs l h now b i row inc) :
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  let now1 : U64 := effNow s now
  obtain ⟨row2, c', rows_final, hst02, haow, quiet, harr0, hcnt_f, hget_fi, hget_fne, keepsMarker⟩ :=
    frame.donor_run hrel hR hRows hNb hact htw hnot_tw hnot_ut farRto
  obtain ⟨start, stepped, ticked, proto, dg, src, dst, net, bytes, sy, traffic, decoded, seg, offers,
    events, hb_eq, haddr, hnet, hbytes, hsy, hce0, startHost, sameRows, startSlot, quietEvents,
    hdec, hseg, hign_seg, clockRead, hfind, tick, atClock, preserved, liveActive, related, reads1,
    rows1, timing1, due1, records, clockTime, atEvents, onTime, notDue1, retained, publicRun⟩ := frame
  dsimp only at haow quiet
  subst hce0
  have hnot_tw1 : isTimeWaitDue row now1 = false := hnot_tw
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    unfold Machines.Rfc.clock; rw [← hrel.clock_inv.clock_eq]; omega
  obtain ⟨_, hmax_len, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg', hseg', -, -, -, -, -, -, htxt0, -⟩ := seg_of_spec decoded bytes h4do
  obtain rfl : seg = seg' := Result.ok_injective (hseg.symm.trans hseg')
  obtain ⟨segSpec, hrec_net, hrep, htxt_s, hstmp_s, hfl_s, hseq_s, hack_s, hwin_s, hsrcp_s,
    hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have htext_le : seg.text.val ≤ 65535 := by omega
  obtain ⟨hdis_f, hloc_f⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hinc_last := hact.2.2.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hshift_wnd := (hwf0.connected h4t).window_fits_shift
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  obtain ⟨huna_max, nextUna, noText, hka_far, hidle_eq, hrecv_fin, -, hiss_lt_una, finAt, finSent, -, finAcked⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨receive, hreceive, receiveNext, hreceiveDone, _, _, _, hsent, _⟩ := hrmi.rcv_sync h4t hnss
  have hinc_mem := List.mem_of_getLast? hinc_last
  obtain ⟨recordNet, recordNetwork, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hreceive] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have sending := hrmi.snd_sync h4t hiss_lt
  have hack := sending.2.2.2.1
  have sent : ourSyns inc.proto ≠ [] := fun none_ => by
    have unset := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto none_
    rw [sending.1] at unset; cases unset
  have hest : established inc.agreed inc.proto = true := by
    simp [established, hpeer, hack, hiss_lt_una]
  have hagreed := hrmi.agreed_sync h4t hnss
  have settled := hagreed.2.2.2.2.2 hest
  have offered := (hrmi.window_offered h4t hnss).once_sent sent hreceive
  rw [receiveNext] at offered
  have h2g : TwPre2GHyp row inc seg segSpec :=
    ⟨hsent, settled, offered, hagreed.2.2.2.2.1,
      fun on => (hrmi.ts_sync h4t on).1 hnss, fun h0 => (hrmi.ecn_sync h4t).2.2.1 h0 hpeer⟩
  -- the offer the host read, as the host log reads it
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem _ net decoded.fields.source_port
    decoded.fields.destination_port i row hfind startSlot h4t
  have donorPair := (hrmi.pair_eq h4t).symm.trans
    ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair row src dst net
      decoded.fields.source_port decoded.fields.destination_port hnet).mp
        ⟨h4t, hdp_eq, hsp_eq, hnet_m⟩).2
  have hostOffer : segSpec.header.flags.syn = true →
      offers = ((firstMatchingListener cs (toHostLog l) inc.pair).map (tsForNewAt cs (toHostLog l))).getD
        (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) := by
    intro synSet
    have read := retained_offer_read rows1 reads1 hnet liveActive.slot preserved.state
      (by rw [← (seg_flags_eq hfl_s).2.1]; exact synSet) retained
    rw [quietEvents, ← donorPair, preserved.settings, offerRead] at read
    exact read
  -- addresses, ports, `network inc.pair`, `cs nmId = pre ++ [inc]`
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  have hrep_sound_i : row.reports.pending = true → s.reports_owed = true := fun hp => by
    cases hro : s.reports_owed
    · have := hQ.reports_owed_sound hro i row hslot; rw [hp] at this; cases this
    · rfl
  have ingressUnicast := unicast _ _ _ _ _ hb_eq haddr hnet
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] :=
    List.getLast?_eq_some_iff.mp hinc_last
  have hnow1_lt_far : now1.val < seq.FAR.val := by
    have := TcpLayerStepClock.callTime_lt_far now
    have := hClk.clock_lt_far
    omega
  have nativeTime : row.now.val ≤ now1.val := Nat.le_trans (hClk.row_now_le i row hslot) hclk_le
  have state : timeWait inc.agreed inc.proto = true := by
    have sp := hrmi.state_sync h4t
    rw [htw] at sp
    exact sp.1
  have hports : ∀ (x : Rx), x.seg = segSpec →
      ∀ y ∈ inc.proto.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort) := by
    intro x hxs y hy
    obtain ⟨ev, hev, hmap⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hends := TcpLayerTopCloseReopen.hostReads_entries_ends_match_pair hR hrmi.in_names inc hinc_mem en hen
    rw [hxs, hloc_port, hrem_port]
    cases en with
    | sent sx sm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.1 sx sm rfl
      exact Prod.ext this.1 this.2.1
    | received rx rm =>
      simp [Entry.event?] at hpr; subst hpr; simp at hmap; subst hmap
      have := hends.2 rx rm rfl
      exact Prod.ext this.1 this.2.1
    | wire w =>
      simp [Entry.event?] at hpr; subst hpr
      cases w with
      | sent sx => exfalso; exact het_inc.1 (.wire (.sent sx)) hen
      | received rx => exfalso; exact het_inc.1 (.wire (.received rx)) hen
      | _ => simp at hmap
    | user t c =>
      cases c <;> simp [Entry.event?] at hpr
      subst hpr; simp at hmap
    | _ => simp [Entry.event?] at hpr
  have htw_lt : now1.val < twAnchor inc.agreed inc.proto + 2 * mslMs := by
    obtain ⟨htw_ex, hfar_ex⟩ := hNb.time_wait_exact i row inc hact htw
    have hntw := hnot_tw1; unfold isTimeWaitDue at hntw; rw [htw] at hntw
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hntw
    have hnow_le : now1.val ≤ seq.FAR.val := by
      have hfar_v : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have hb := now1.hBounds; change now1.val < 2 ^ 64 at hb; omega
    by_cases hlt : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
    · have h1 : row.timers.time_wait.val = twAnchor inc.agreed inc.proto + 2 * mslMs := by
        rw [htw_ex, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rcases hntw.1 with hge | hgt
      · rw [h1] at hge; exact absurd hlt hge
      · rw [h1] at hgt; exact Nat.lt_of_not_ge hgt
    · by_cases heq : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val
      · have htf : row.tw_at_far = true := by rw [hfar_ex, heq]; simp
        rcases hntw.2 with hne | hff
        · exact heq ▸ Nat.lt_of_le_of_ne hnow_le (fun e => hne (UScalar.eq_of_val_eq e))
        · rw [htf] at hff; cases hff
      · exact Nat.lt_of_le_of_lt hnow_le (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
  have ingress : ∀ (x : Rx), x.arrival = dgArrival dg net segSpec →
      Lookup.discardsIngress x.arrival = false := by
    intro x hxarr
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨ingressUnicast, hdis_f⟩
  have stayRun : c'.reports = row.reports →
      Tcp.arrive_ready mem s now b = ok (.Done, { s with clock := now1, rows := rows_final }) := by
    intro reports
    have hrep_stay : (if c'.reports.pending = true then true else s.reports_owed) = s.reports_owed := by
      rw [reports]
      cases hp : row.reports.pending
      · rfl
      · exact (hrep_sound_i hp).symm
    rw [hrep_stay] at harr0
    exact harr0
  -- Nothing is left to send, so no wait starts.
  have staySlot : ∀ {x : Rx}, TwStayRel deviceMtu row c' now1 inc x →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c') := fun stays => by
    rw [hget_fi, waitedRow_sent (by rw [stays.send_buf]; exact noText) (stays.send_fin.trans finSent)
      (by rw [stays.send_next, nextUna]; exact finAcked)]
  cases discarded : TcpLayerTier1.timeWaitDonorDiscards row2 seg offers
  · -- The ordinary TIME-WAIT receive.
    obtain ⟨x, hxt, hxb, hxarr, hnsyn, hrecv_ok, hag_ok, ⟨rs, hrs, hq, hdone⟩,
      ⟨observedOffer, hostThrottle, localThrottle⟩, hstay_or_rst⟩ :=
      tw_branch_classify mem laws config key hR hRows hNb hact htw huna_max hrecv_fin
        nativeTime hnow1_lt_far hst02 discarded
        hrec_net hrep hfl_s hseq_s hack_s hwin_s htxt_s hstmp_s htext_le hdis_f hloc_f hnet_pair haow h2g
    have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
    have dropRead : isTwSynDrop inc.agreed inc.proto x =
        (segSpec.isInitialSyn && !segSpec.header.flags.rst && decide (x.d.action = .dropSilent)) := by
      unfold isTwSynDrop
      rw [state, hxs, Bool.true_and]
    have offerDropped : isTwSynDrop inc.agreed inc.proto x = true →
        x.d.timestampOffer =
          ((firstMatchingListener cs (toHostLog l) inc.pair).map (tsForNewAt cs (toHostLog l))).getD
            (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened) := by
      intro dropped
      have initial : segSpec.isInitialSyn = true := by
        rw [dropRead] at dropped
        simp only [Bool.and_eq_true] at dropped
        exact dropped.1.1
      have synSet : segSpec.header.flags.syn = true := by
        unfold Segment.isInitialSyn at initial
        simp only [Bool.and_eq_true] at initial
        exact initial.1
      rw [observedOffer]
      unfold twOffer
      rw [← dropRead, dropped]
      simp only [↓reduceIte]
      exact hostOffer synSet
    have offerOwn : isTwSynDrop inc.agreed inc.proto x = false →
        x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
      intro kept
      rw [observedOffer]
      unfold twOffer
      rw [← dropRead, kept]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact offerRead
    obtain ⟨limit, interval, priorCount⟩ := hchal
    have history : row2.incarnation.challenge = row.incarnation.challenge := hst02.pres.challenge
    have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) tcpEndpointConfig
        inc.agreed (entries inc.log) x := by
      apply TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok (c := row2)
      · exact hxt.trans (congrArg UScalar.val hst02.pres.now).symm
      · rw [hst02.pres.settings]; exact limit
      · rw [hst02.pres.settings]; exact interval
      · rw [history]; exact priorCount
      · intro hpaced
        have hsync2 : HasFourTuple row2.state → ∀ (rb : Usize) (k : Std.Array U8 32#usize),
            match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto with
            | none => row2.incarnation.recv_cold.invalid_ack_at = seq.FAR
            | some t => row2.incarnation.recv_cold.invalid_ack_at.val = t := fun _ rb k => by
          rw [congrArg (·.invalid_ack_at) hst02.pres.recv_cold]
          exact hrmi.invalid_ack_sync h4t rb k
        have heq := TcpLayerTopInv.invalidAckWithinPace_eq_paced hsync2
          (by rw [hst02.pres.state]; trivial) (by rw [hst02.pres.now]; exact hnow1_lt_far)
          (config.receive_bytes (slotRecordId i row)) key (hxt.trans (congrArg UScalar.val hst02.pres.now).symm)
        change TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed
          inc.proto x.t = true
        rw [← heq]; exact hpaced
      · exact hostThrottle
      · exact localThrottle
    rcases hstay_or_rst with ⟨hact_stay, hstay⟩ | ⟨hact_rst, hrst⟩
    · exact finish_tw_stay mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
        huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
        hnet_pair (stayRun hstay.reports) hcnt_f (staySlot hstay) hget_fne hxt hxb hxarr hnsyn hact_stay hrecv_ok
        offerDropped offerOwn challenge hag_ok hrs hq hdone hstay
        (keepsMarker fun ended => conn.State.noConfusion (hstay.state.symm.trans ended)) (hports x hxs)
        (by rw [hxt]; exact htw_lt) h2g.crossing_settled (hopen c' x now1 hstay) (ingress x hxarr)
    · have hrep_rst : (if c'.reports.pending = true then true else s.reports_owed) = true := by
        rw [hrst.reports]; rfl
      have harr : Tcp.arrive_ready mem s now b =
          ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
        rw [hrep_rst] at harr0
        exact harr0
      have resetSlot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c') := by
        rw [hget_fi, TcpEffect.waitedRow_idle (by rw [hrst.send_buf]) (TcpEffect.finUnsent_none c' hrst.send_fin)]
      have ownOffer : x.d.timestampOffer =
          tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened :=
        offerOwn (by rw [dropRead, hact_rst]; simp)
      exact finish_tw_reset mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
        huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port hrem_port
        hnet_pair harr hcnt_f resetSlot hget_fne hxt hxb hxarr hact_rst hrecv_ok ownOffer challenge hag_ok hrs hdone hrst
        (hports x hxs) (by rw [hxt]; exact htw_lt) (ingress x hxarr)
  · -- The donor discards the SYN and the row stays as its wake check left it.
    obtain rfl : c' = row2 := quiet discarded
    have discardsRow : TcpLayerTier1.timeWaitDonorDiscards row seg offers = true :=
      (TcpLayerTier1.timeWaitDonorDiscards_congr seg offers (hst02.pres.reopen_scope_eq htw seg)
        (hst02.pres.reopen_freshness_eq seg offers) hst02.pres.agreed).symm.trans discarded
    obtain ⟨x, hxt, hxb, hxs, hxarr, silent, offered, challenge, quietRead,
      ⟨xSynSet, xNoAckSpec, xRstSpec, xInitSpec⟩, hinelig, hrecv_ok⟩ :=
      time_wait_discard_observation (now := now1) hR hRows hNb hact htw hrec_net hrep hseq_s hfl_s
        hstmp_s hdis_f hloc_f discardsRow
    have hdone : receive.finDone = true := hreceiveDone.trans hrecv_fin
    have dropped : isTwSynDrop inc.agreed inc.proto x = true := by
      unfold isTwSynDrop
      rw [state, hxs, xInitSpec, xRstSpec, silent]
      simp
    have notProcess : x.d.action ≠ .process := by rw [silent]; decide
    have xNoAck : x.seg.header.flags.ack = false := by rw [hxs]; exact xNoAckSpec
    have noCross : crossingSynAck inc.proto x = false := by
      apply crossingSynAck_false_of_tests
      unfold crossingSynAckTests
      have noSynAck : x.seg.isSynAck = false := by simp [Segment.isSynAck, xNoAck]
      split <;> simp [noSynAck]
    rw [hnet_pair] at recordNetwork
    obtain rfl := Option.some.inj recordNetwork
    have valid := het_inc.2.2.2.2.1
    have nonempty : inc.proto ≠ [] := by
      intro empty
      have same := hpeer
      rw [empty] at same
      cases same
    have prior := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid valid nonempty
    have hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed := by
      apply TcpLayerTopDataArriveRfcCore.agreedOk_snoc_nonProcess _ _ _ _ _ notProcess noCross
      exact prior
    have hq : x.d.queued = receive.queued :=
      quietRead.1.trans (receiveState_queued_empty_of_finDone valid.2.2.2.2.2.2.2.2.2.2 hreceive hdone).symm
    have phase' : phase inc.agreed inc.proto = .synchronized := by
      have read := hrmi.phase_eq
      unfold rowPhase at read
      rwa [htw] at read
    have configuredUt : row.user_timeout_at = seq.FAR := by
      have witness := hNb.idle_deadlines_exact i row hslot
      cases idle : row.idle
      · exact (witness.2.2.1 idle).2.1
      · apply UScalar.eq_of_val_eq
        refine (witness.2.2.2.1 idle).2.trans ?_
        unfold userTimeoutDeadline
        simp [htw]
    obtain ⟨issued, una, next, _, window, _⟩ := hrmi.snd_sync h4t hiss_lt
    obtain ⟨waitEq, farEq⟩ := hNb.time_wait_exact i row inc hact htw
    have ece := (hrmi.ecn_sync h4t).2.2.2.1
    have headTs : row.agreed.stamps = .On →
        ∃ c, tsState inc.agreed inc.proto = some c ∧ c.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          c.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧ c.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (c.st.tsRecentValid = false → tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) := by
      intro enabled
      obtain ⟨someState, _, _, _, _, _, read⟩ := hrmi.ts_sync h4t enabled
      cases old : tsState inc.agreed inc.proto with
      | none => have observed := someState hnss; rw [old] at observed; cases observed
      | some c =>
        obtain ⟨recent, lastAck, lastRecord, age, _, _⟩ := read c old
        exact ⟨c, rfl, recent, lastAck, lastRecord, age⟩
    have invSync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
        | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t := by
      intro rb k
      rw [congrArg (·.invalid_ack_at) hst02.pres.recv_cold,
        TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
      simp only [TcpProtoSpec.invalidAckAtStep, hinelig rb k, Bool.false_eq_true, ↓reduceIte]
      exact hrmi.invalid_ack_sync h4t rb k
    have stays : TwStayRel deviceMtu row c' now1 inc x :=
      timeWait_silent_stay hst02 silent quietRead.2.1 hxt (hRows.live_no_reset i row hslot hact.2.1)
        (hRows.cold_mask_sound i row hslot) (hidle_eq.trans configuredUt) hka_far configuredUt
        (hwf0.connected h4t).keep_alive_from (hwf0.connected h4t).retry_since
        (hwf0.connected h4t).last_heard nativeTime window.symm (hwf0.connected h4t).max_window_limit
        hwf0.challenge_le
        (by rw [issued]; rfl) (by rw [una, next, huna_max]) phase' state waitEq farEq (fun on => (ece (.inl on)).mp)
        hrecv_ok.2.2.2.2.1 headTs invSync
    have openFacts : TwStayOpen row c' inc x := hopen c' x now1 stays
    exact finish_tw_stay mem laws config key now b hrel hR hRows hNb hDue hact hcs_eq htw
      huna_max hiss_lt hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm
      hloc_port hrem_port hnet_pair (stayRun stays.reports) hcnt_f (staySlot stays) hget_fne hxt hxb hxarr
      (.inr notProcess) (.inl silent) hrecv_ok
      (fun _ => offered.trans (hostOffer xSynSet))
      (fun kept => by rw [dropped] at kept; cases kept)
      challenge hag_ok hreceive hq hdone stays hst02.pres.marker (hports x hxs) (by rw [hxt]; exact htw_lt) settled
      openFacts (ingress x hxarr)

#print axioms retained_time_wait_taken

end TcpLayerTopCloseArriveTimeWait
