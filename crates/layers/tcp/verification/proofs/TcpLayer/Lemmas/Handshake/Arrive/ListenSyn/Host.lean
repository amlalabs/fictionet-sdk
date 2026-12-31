import RfcFormTcpCalls.LastRules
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.MappedSource
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.OnTime.HostReadsClean
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.HostReadsSnocListenSyn
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.TimersKept

/-! # TcpLayerTopHandshakeArriveListenSyn: Kept, ClockInv, HostQueueInv, HostReads, At and OnTime -/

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Part 4: `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`, `At`, and `OnTime` -/

private theorem recordAt_empty_of_nil (cs : Nat → List (Inc Msg)) (P : List (HostEv Msg))
    (n : Nat) (h : cs n = []) :
    recordAt cs P n = ⟨[], []⟩ := by
  unfold recordAt stateOf
  rw [h]; simp [current]

variable {M Bf Rn Rw Ow : Type}

theorem arrive_listen_syn_host_and_ontime {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (_bytes : Slice U8) (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (rx : Rx) (more : RecvMore) (agreed' : Agreed)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : ListenClean l (slotRecordId at_ row) row.bound inc)
    (htakes : ListenerTakes mem s row net decoded.fields.source_port decoded.fields.destination_port)
    (hnet_of : network_of srcA dstA = ok (some net))
    (unmapped : TcpEffect.mappedOf net = false)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrx_t : rx.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrx_arr : rx.arrival =
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival))
    (hrx_bytes : rx.bytes = segIn.bytes)
    (hrx_act : rx.d.action = .process) (hrx_ver : rx.d.verdict = .accept)
    (hmore_loc : more.localAddress = tcpToAddr dstA)
    (hmore_opts : more.ipOptions = [])
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsegIn_opts : segIn.ip.ipOptions = [])
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hdisc_false : TcpProtoSpec.discardsSyn rx.arrival = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hrst : seg.header.flags.rst = false) (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true) (hfin : seg.header.flags.fin = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hinc'_ok : ({ inc with
      pair := ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
               ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
      agreed := agreed'
      own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).Ok
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig)
    (hs2_o : s2.owed = s.owed) (hs2_os : s2.owed_start = s.owed_start) (hs2_ol : s2.owed_len = s.owed_len)
    (hs2_k : s2.key = s.key) (hs2_t : s2.turn = s.turn) (hs2_rep : s2.reports_owed = s.reports_owed)
    (hs2_adv : s2.advice_owed = s.advice_owed)
    (hs2_dm : s2.deferred_mask = s.deferred_mask) (hs2_da : s2.deferred_at = s.deferred_at)
    (hs2_clk : s2.clock = eff)
    (hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hr'_st : row'.state = .SynReceived)
    (hr'_gen : row'.generation = row.generation) (hr'_now : row'.now = eff)
    (hr'_rst : row'.reset = .None) (hr'_rep : row'.reports = row.reports)
    (hr'_cm_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hr'_nega : row'.retrans.negative_advice_owed = false)
    (hr'_hold : row'.ecn.timer_hold = false) (hr'_isn : row'.incarnation.isn = .Due)
    (hs2_ck : s2.cookies = s.cookies := by first | rfl | assumption)
    (hs2_am : s2.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs2_dev : s2.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let pair' : Lookup.Pair AddressesRoutes.Address :=
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
    let nm := slotRecordId at_ row
    let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
    let cs' : Nat → List (Inc Msg) :=
      fun n => if n = nm then init ++ [{ inc with
        pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }]
        else if n ∈ names (toHostLog l) then cs n else []
    let xs : List LayerEv := .below (.Upward (.Transport proto dg)) :: answer .Done
    Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [.host he]) (h ++ xs) ∧
    ClockInv mem laws config key cookieKey deviceMtu s2 (l ++ [.host he]) ∧
    HostQueueInv mem laws s2 (l ++ [.host he]) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [.host he])) cs' (tcpCookieTags cookieKey) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.host he] ∧
    (RowsInv mem laws config key cookieKey deviceMtu s2 cs' (l ++ [.host he]) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.host he]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) := by
  intro pair' nm he cs' xs
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let cs0 : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs n else []
  have hreads0 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs0 (tcpCookieTags cookieKey) :=
    TcpLayerTopHandshakeOnTime.hostReads_clean hreads
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have htime_ev : (CallsEv.host he).time = some t := by
    simp [CallsEv.time, HostEv.time, he, Ev.time, Entry.time, Event.time, hrx_t, t, r]
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime_ev hle_lat
  have hlat_eq : r.latest (l ++ [.host he]) = t := latest_append_eq_clock l (.host he) now htime_ev
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l); exact Nat.max_comm _ _
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs_nm, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast0
    subst hlast0; exact hrm0
  have hcs0_nm : cs0 nm = init ++ [inc] := by
    simp only [cs0, hrm_old.in_names, ↓reduceIte]; exact hcs_nm
  have ⟨n_s, hn_s, hlt_s, hrow_at⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj →
      (j = at_ ∧ rj = row' ∧ SlotSome mem s at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hs2_at] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hs2_cnt.symm.trans hn1, hlt1, hrow_at⟩
    · rw [hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.symm.trans hn1, hlt1, hr1⟩
  have hslot_to_s2 : ∀ j rj, SlotSome mem s j rj →
      (j = at_ ∧ rj = row ∧ SlotSome mem s2 at_ row') ∨ (j ≠ at_ ∧ SlotSome mem s2 j rj) := by
    intro j rj ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [hrow_at] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hs2_cnt.trans hn1, hlt1, hs2_at⟩
    · rw [← hs2_ne j hja] at hr1
      exact Or.inr ⟨hja, n1, hs2_cnt.trans hn1, hlt1, hr1⟩
  have hrid : slotRecordId at_ row' = nm := by simp [slotRecordId, nm, hr'_gen]
  -- `Dispatch` and `Holds` for `EvOk` on `cs0`
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hml := htakes
  have hwtk : w.takes pair' := ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
  have hnt : pair' ∉ (held cs (toHostLog l)).tcbs := by
    intro hmem
    obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows pair').mp hmem
    exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
  have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
    (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
  have hheld0 : held cs0 (toHostLog l) = held cs (toHostLog l) := by
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs0, hn]
    · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs0, hn]
  have hrec0_nm : recordAt cs0 (toHostLog l) nm = recordAt cs (toHostLog l) nm := by
    unfold recordAt; simp [cs0, hrm_old.in_names]
  have hholds0 : Holds cs0 (toHostLog l) nm (.listen w) := by
    show (recordAt cs0 (toHostLog l) nm).listening = [w]
    rw [hrec0_nm]
    exact congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)
  have hpairOf_eq : pairOf pair' rx = pair' := by
    simp [pairOf, pair', Rx.seg, hrx_arr, hseg_hdr]
  have hevok0 : EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs0 (toHostLog l) he true := by
    simp only [EvOk, he]
    refine ⟨.listen w, ?_, hholds0, fun l0 _ => ?_⟩
    · rw [hpairOf_eq, hheld0]
      refine ⟨?_, hnt, hw_mem, hwtk⟩
      simp only [Lookup.discardsIngress, discardsBroadcast, hdisc_false]
      rw [hrx_arr]
      exact Bool.or_eq_false_iff.mpr ⟨hnotGroup, rfl⟩
    · refine ⟨?_, (mappedSource_of_network hnet_of).trans unmapped⟩
      exact ⟨hrx_act, hdisc_false, by simp only [discardsBroadcast, hrx_arr]; exact hnotGroup,
        by rw [hrx_arr]; exact hrst,
        by rw [hrx_arr]; exact hack, by rw [hrx_arr]; exact hsyn,
        Or.inr (by rw [hrx_arr]; exact hfin)⟩
  have htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg) := by
    apply TagOk.received
    · simp only [Rx.seg, hrx_arr, hseg_hdr, pair']
    · simp only [Rx.seg, hrx_arr, hseg_hdr, pair']
    · simp only [pair', hmore_loc]
  have huniq_tcb0 : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs0 (toHostLog l) nm').tcbs := by
    intro nm' _ hmem
    by_cases hnm' : nm' ∈ names (toHostLog l)
    · rw [← hheld0] at hnt
      exact hnt (List.mem_flatMap.mpr ⟨nm', hnm', hmem⟩)
    · rw [recordAt_empty_of_nil cs0 _ nm' (by simp [cs0, hnm'])] at hmem; cases hmem
  have hproto_inc' := proto_accept_listen_syn inc pair' agreed' rx more hclean.1
  have hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact hostReads_snoc_listen_syn hreads0 nm row.bound pair' agreed' rx more init inc
      hrm_old.in_names hcs0_nm hclean.1 hclean.2.1 hclean.2.2.1 hclean.2.2.2
      (by rw [hproto_inc']; simp [ended, withPrefix, withPrefixAux, hrx_act]) htag hinc'_ok
      (fun before => TcpLayerTopFrameToListen.handOffsOk_append_same before hrows.handOffs_complete
        (by
          intro n x t member closes
          obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
          cases closes)
        (fun _ _ => rfl) (fun _ _ => rfl)) hevok0
      (fun a ha ta hta => by rw [hrx_t]; exact hhost_le a ha ta hta)
      huniq_tcb0
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  -- `Kept`
  have hrx_input : rx.input more = segIn := by
    cases hsi : segIn with
    | mk b f ip =>
      cases hip : ip with
      | mk la io =>
        cases hmo : more with
        | mk mla mio =>
          simp only [hsi, hip, hmo] at hrx_bytes hrx_arr hsegIn_loc hsegIn_opts hmore_loc hmore_opts hsourceMatch
          subst hsegIn_loc; subst hsegIn_opts; subst hmore_loc; subst hmore_opts
          unfold Rx.input
          simp only [hrx_bytes, hrx_arr]
          cases f with
          | mk payload group source more ce route unspecified =>
            cases payload
            change unspecified = unspecifiedSource (tcpToAddr srcA) at hsourceMatch
            subst unspecified
            rfl
  have hkept' : Kept r tcpReading (l ++ [.host he]) (h ++ xs) := by
    obtain ⟨_, h2, h3, _, unmatched, _, pathOk⟩ := hRel.kept.allowed
    have timers : TimerRunsWhileKept cs' (l ++ [.host he]) :=
      (hrows.timers_kept.of_listen hcs_nm
        (inc' := { inc with
          pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }) (ite_eq_left rfl)
        (TcpLayerTopRecoverable.subLog_length_last hreads hrm_old.in_names hcs_nm) hclean.1 rfl rfl
        fun n ne member => (ite_eq_right ne).trans (ite_eq_left member)).append
    refine ⟨⟨⟨cs', hreads', timers⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd',
      unmatchedIcmpOk_append unmatched (by simp [he]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append pathOk (by simp [he, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hRel.kept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, xs, answer, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, he, pair', hrx_input, hbelow_eq]
    · rw [List.flatMap_append, hRel.kept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, xs, answer, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove, he]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by
        simp [xs, answer, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen, he])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by
        simp [xs, answer, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down, he])
  -- `ClockInv`
  have hclk_inv' : ClockInv mem laws config key cookieKey deviceMtu s2 (l ++ [.host he]) := by
    refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hs2_clk]; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hs2_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs2_clk]; exact hclk_eq
      case host_time_le =>
        intro e he_m ta hta
        rw [hthl, List.mem_append, List.mem_singleton] at he_m
        rcases he_m with h1 | rfl
        · rw [hs2_clk, heff]
          have := hRel.clock_inv.host_time_le e h1 ta hta; omega
        · have hta_eq : ta = t := by
            simp only [HostEv.time, he, Ev.time, Entry.time, Event.time, hrx_t] at hta
            exact (Option.some.inj hta).symm
          rw [hs2_clk, hclk_eq, hlat_eq, hta_eq]
      case row_now_le =>
        intro j rj hs
        rw [hs2_clk]
        rcases hslot2_cases j rj hs with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq, hr'_now]
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hs_old) hclk_le
      case row_ecn_hold_clock =>
        intro j rj hs
        rw [hs2_clk]
        rcases hslot2_cases j rj hs with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq]
          intro _ _ hh
          rw [hr'_hold] at hh
          cases hh
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hs_old).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hs
        rw [hs2_clk]
        rcases hslot2_cases j rj hs with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq]
          exact FreshIsnClock.of_due hr'_isn
        · exact (hRel.clock_inv.row_fresh_isn j rj hs_old).clock_mono hclk_le
  -- `HostQueueInv`
  have hqueue' : HostQueueInv mem laws s2 (l ++ [.host he]) :=
    { owed_match := by
        obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
        refine ⟨ost, by rw [howed_eq]; exact host, by rw [hs2_ol]; exact hl,
          fun k hk => by rw [hs2_o, hs2_os]; exact hg k (by rwa [← hs2_ol]), hnd, ?_, ?_⟩
        · intro nm0 e hm
          obtain ⟨j, rj, en, sq, ts, hp, tp, tv, te, hsj, hid, hrstj, hm'⟩ := hab1 nm0 e hm
          rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, hs2j⟩ | ⟨-, hs2j⟩
          · have hr0 : row.reset = .None := hrows.live_no_reset at_ row hslot (by rw [hlis]; intro hc; cases hc)
            rw [hrjeq, hr0] at hrstj; cases hrstj
          · exact ⟨j, rj, en, sq, ts, hp, tp, tv, te, hs2j, hid, hrstj, hm'⟩
        · intro j rj en sq ts hp tp tv te hsj hrstj
          rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
          · rw [hrjeq, hr'_rst] at hrstj; cases hrstj
          · exact hab2 j rj en sq ts hp tp tv te hs_old hrstj
      deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
        rw [hs2_dm]
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq] at hcd; exact absurd hr'_cm_def hcd
        · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hs_old, hne, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hs2_da]
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq] at hcd; exact absurd hr'_cm_def hcd
        · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hs_old hne hcd)
      deferred_timers := fun j rj hsj hne hcd => by
        rw [hs2_da]
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq] at hcd; exact absurd hr'_cm_def hcd
        · deferred_tw (hRel.host_queue.deferred_timers j rj hs_old hne hcd)
      deferred_owed_imp := by rw [hs2_dm, hs2_ol, hs2_da]; exact hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := by rw [hs2_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := by rw [hs2_dm, hs2_da]; exact hRel.host_queue.deferred_at_far
      reports_owed_sound := fun hf j rj hsj => by
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
        · rw [hrjeq, hr'_rep]; exact hRel.host_queue.reports_owed_sound (by rwa [← hs2_rep]) at_ row hs_old
        · exact hRel.host_queue.reports_owed_sound (by rwa [← hs2_rep]) j rj hs_old
      advice_owed_sound := fun hf j rj hsj => by
        rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨-, hs_old⟩
        · rw [hrjeq]; exact hr'_nega
        · exact hRel.host_queue.advice_owed_sound (by rwa [← hs2_adv]) j rj hs_old
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, by rw [hrep_eq]; exact hprs, hnd, fun j rj hsj => ?_,
          fun nm0 rep => (hi2 nm0 rep).trans ⟨?_, ?_⟩⟩
        · rcases hslot2_cases j rj hsj with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
          · have hpr : rowPendingReports row' = rowPendingReports row := by simp [rowPendingReports, hr'_rep]
            rw [hrjeq, hr'_rep, hpr]; exact hi1 at_ row hs_old
          · exact hi1 j rj hs_old
        · rintro ⟨j, rj, hsj, hid, hmem⟩
          rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, hs2j⟩ | ⟨-, hs2j⟩
          · exact ⟨at_, row', hs2j, by rw [hrid]; rw [hja, hrjeq] at hid; exact hid,
              by rw [hrjeq] at hmem; simpa [rowPendingReports, hr'_rep] using hmem⟩
          · exact ⟨j, rj, hs2j, hid, hmem⟩
        · rintro ⟨j, rj, hs2j, hid, hmem⟩
          rcases hslot2_cases j rj hs2j with ⟨hja, hrjeq, hs_old⟩ | ⟨-, hs_old⟩
          · exact ⟨at_, row, hs_old, by rw [hja, hrjeq, hrid] at hid; exact hid,
              by rw [hrjeq] at hmem; simpa [rowPendingReports, hr'_rep] using hmem⟩
          · exact ⟨j, rj, hs_old, hid, hmem⟩ }
  have hAt : r.At t [.host he] := by
    intro e hm t' ht'
    rw [List.mem_singleton] at hm; subst hm
    change (CallsEv.host he).time = some t' at ht'
    rw [htime_ev] at ht'
    exact (Option.some.inj ht').symm
  refine ⟨hkept', hclk_inv', hqueue', hreads', hAt, ?_⟩
  -- `OnTime` given `RowsInv` on `s2, cs', l ++ [.host he]`
  intro hrows' hrec_t
  have hclk_le_t : s.clock.val ≤ t := by rw [← hlat_eq, ← hclk_eq]; exact hclk_le
  obtain ⟨hack_all, hfin_closed, hlive_t⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hRel.clock_inv hreads hrows hclk_le_t hrec_t
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [.host he])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hthl, TcpLayerTopHandshakeHostSpecs.names_append]
    simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim id (fun h2 => by rw [h2]; exact hrm_old.in_names), Or.inl⟩
  have hcs'_sub : ∀ n c, n ∈ names (toHostLog l) → c ∈ cs' n →
      (n = nm ∧ c = { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }) ∨
      c ∈ cs n := by
    intro n c hn hc
    by_cases hnn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · right; rw [hcs_nm]; exact List.mem_append_left _ h1
      · left; exact ⟨rfl, rfl⟩
    · simp only [cs', hnn, hn, ↓reduceIte] at hc; exact Or.inr hc
  apply TcpLayerTopRecoverable.recoverable_of_rel_at hclk_inv' hqueue' hreads' hrows'
    (by rw [hs2_clk, hclk_eq, hlat_eq])
  · -- `AckDeadlinesOkCalls` for every `c ∈ cs' n`
    intro n hn c hc
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · intro idx j r0 _ hi hna _
      rw [hproto_inc'] at hi
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
        subst hi
        have hnf := needsAck_listen_syn agreed' rx hrx_act hrx_ver
        simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
      | succ k => simp at hi
    · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_all n hn_l c hc_old)
  · -- `FinishedAckOkCalls` for every closed `c ∈ cs' n`
    intro n hn c hc hna
    have hn_l := (hnames' n).mp hn
    rcases hcs'_sub n c hn_l hc with ⟨rfl, rfl⟩ | hc_old
    · exfalso
      have hslot2_at : SlotSome mem s2 at_ row' := ⟨n_s, hs2_cnt.trans hn_s, hlt_s, hs2_at⟩
      have hwf' := (hrows'.slot_wf at_ row' hslot2_at).connected
        (by simp [HasFourTuple, hr'_st])
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          inc1, hlast1, hrm1, -⟩ := hwf'
      rw [hrid] at hlast1 hrm1
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlast1
      subst hlast1
      exact hna ⟨at_, row', hslot2_at, (by rw [hr'_st]; intro hc0; cases hc0), hrid, hrm1⟩
    · have hna_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
        rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
        rcases hslot_to_s2 j rj hsj with ⟨hja, hrjeq, -⟩ | ⟨hja, hs2j⟩
        · have hn_eq : n = nm := by rw [← hid, hja, hrjeq]
          have hinc_eq : c = inc := by
            have hrec_nm := hreads.1 nm hrm_old.in_names
            rw [hn_eq, hcs_nm] at hc_old
            rcases List.mem_append.mp hc_old with hin_init | hin_last
            · exfalso
              have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
              have := Uniq.ended_of_mem_init_linked init inc hlk c hin_init
              rw [hrmj.not_ended] at this; cases this
            · exact List.mem_singleton.mp hin_last
          subst hinc_eq
          rw [hn_eq] at hc
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc
          rcases hc with hin_init | heq_inc
          · have hrec_nm := hreads.1 nm hrm_old.in_names
            have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have := Uniq.ended_of_mem_init_linked init c hlk c hin_init
            rw [hrmj.not_ended] at this; cases this
          · have hlen := congrArg (fun x : Inc Msg => x.own.length) heq_inc
            simp at hlen
        · -- `j ≠ at_`: `rj` is still active in `s2` at `j`!
          have hwf2 := hrows'.slot_wf j rj hs2j
          cases hstj : rj.state with
          | Closed => exact absurd hstj hne_cl
          | Listen =>
            obtain ⟨-, inc2, hlast2, hrm2, -⟩ := hwf2.listener hstj
            have hnm_ne : slotRecordId j rj ≠ nm := by
              intro heq_id
              have h2 := tcpNameId_inj heq_id
              exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row h2)
            rw [hid] at hnm_ne
            have hcs'_eq : cs' n = cs n := by simp [cs', hnm_ne, hn_l]
            have hrec_n := hreads.1 n hn_l
            have hc_last : (cs n).getLast? = some c := by
              have hne_cs : cs n ≠ [] := by intro h0; rw [h0] at hc_old; cases hc_old
              have hsp : cs n = (cs n).dropLast ++ [(cs n).getLast hne_cs] := (List.dropLast_append_getLast hne_cs).symm
              rw [hsp, List.mem_append, List.mem_singleton] at hc_old
              rcases hc_old with hdl | rfl
              · exfalso
                have hlk := hrec_n.2.1; rw [hsp] at hlk
                have := Uniq.ended_of_mem_init_linked (cs n).dropLast ((cs n).getLast hne_cs) hlk c hdl
                rw [hrmj.not_ended] at this; cases this
              · exact List.getLast?_eq_some_getLast hne_cs
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
          | _ =>
            have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
            obtain ⟨_, hlast2, hrm2, -⟩ := (hwf2.connected hftj).matched
            have hnm_ne : slotRecordId j rj ≠ nm := by
              intro heq_id
              have h2 := tcpNameId_inj heq_id
              exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row h2)
            rw [hid] at hnm_ne
            have hcs'_eq : cs' n = cs n := by simp [cs', hnm_ne, hn_l]
            have hrec_n := hreads.1 n hn_l
            have hc_last : (cs n).getLast? = some c := by
              have hne_cs : cs n ≠ [] := by intro h0; rw [h0] at hc_old; cases hc_old
              have hsp : cs n = (cs n).dropLast ++ [(cs n).getLast hne_cs] := (List.dropLast_append_getLast hne_cs).symm
              rw [hsp, List.mem_append, List.mem_singleton] at hc_old
              rcases hc_old with hdl | rfl
              · exfalso
                have hlk := hrec_n.2.1; rw [hsp] at hlk
                have := Uniq.ended_of_mem_init_linked (cs n).dropLast ((cs n).getLast hne_cs) hlk c hdl
                rw [hrmj.not_ended] at this; cases this
              · exact List.getLast?_eq_some_getLast hne_cs
            rw [hid, hcs'_eq, hc_last] at hlast2
            obtain rfl := Option.some.inj hlast2
            exact hna ⟨j, rj, hs2j, hne_cl, hid, by rwa [hid] at hrm2⟩
      exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_closed n hn_l c hc_old hna_old)
  · -- `hno_missed` for every active row in `s2`
    intro j rj incj ⟨hs2j, hne_cl, hlastj, hrmj⟩ idx r0 hi hna
    rcases hslot2_cases j rj hs2j with ⟨hja, hrjeq, -⟩ | ⟨hja, hs_old⟩
    · rw [hja, hrjeq, hrid] at hlastj
      simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hlastj
      subst hlastj
      rw [hproto_inc'] at hi
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hi
        subst hi
        have hnf := needsAck_listen_syn agreed' rx hrx_act hrx_ver
        simp only [List.take_zero] at hna; rw [hnf] at hna; cases hna
      | succ k => simp at hi
    · have hnm_ne : slotRecordId j rj ≠ nm := by
        intro heq_id; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq_id))
      have hnm_l : slotRecordId j rj ∈ names (toHostLog l) := (hnames' _).mp hrmj.in_names
      have hcs'_eq : cs' (slotRecordId j rj) = cs (slotRecordId j rj) := by simp [cs', hnm_ne, hnm_l]
      rw [hcs'_eq] at hlastj
      have hwf_old := hrows.slot_wf j rj hs_old
      have hrm_old_j : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j rj) rj incj := by
        cases hstj : rj.state with
        | Closed => exact absurd hstj hne_cl
        | Listen =>
          obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf_old.listener hstj
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
        | _ =>
          have hftj : HasFourTuple rj.state := by simp [HasFourTuple, hstj]
          obtain ⟨_, hlast0, hrm0, -⟩ := (hwf_old.connected hftj).matched
          rw [hlastj] at hlast0; obtain rfl := Option.some.inj hlast0; exact hrm0
      rcases hlive_t j rj incj ⟨hs_old, hne_cl, hlastj, hrm_old_j⟩ idx r0 hi hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb))
  · exact hkept'.allowed.2.2.2.2.1
  · exact hkept'.allowed.2.2.2.2.2.2

end TcpLayerTopHandshakeArriveListenSyn
