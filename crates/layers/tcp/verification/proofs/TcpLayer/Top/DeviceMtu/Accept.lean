import TcpLayer.Lemmas.DeviceMtu.AcceptNative
import TcpLayer.Lemmas.DeviceMtu.AcceptHistory
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatRow

/-! Passive OPEN / SYN accept after a `Tcp.set_device_mtu` change under
`TcpEventMtuOpenRel`:
`TcpEventMtuOpenRel.step_listen_syn_accept` executes native `Tcp.arrive_ready mem`
(through `Tcp.take`) on an initial `<SYN>` matching a `Listen` row opened
either BEFORE or AFTER any `Tcp.set_device_mtu` write, at any real nonzero live
device MTU `curMtu = effectiveMtu initMtu dynLog ≠ 0#u32`:
1. Copies `receive_mss = TcpEffect.deviceMss (swapNet net) curMtu` into the accepted
   `SynReceived` row at the actual accepted SYN timestamp `t = eff.val`.
2. Transfers the listener's prior history (`RowMatchesInc`, `Inc.Ok`) from its
   opening MTU to `curMtu`, records the accepted incarnation under `curMtu` in
   `MtuHostReads` / `MtuRowsInv` / `MtuRecordsInv`, and advances `TcpEventMtuOpenRel`.
3. Preserves every unaffected slot `j ≠ at_` and its opening MTU verbatim. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpDeviceMtu

section ListenSynAcceptStep

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

/-- Passive SYN accept after any `Tcp.set_device_mtu` write (for a listener opened
before or after the MTU write) at any real nonzero live device MTU `curMtu ≠ 0#u32`:
runs native `Tcp.arrive_ready mem`, transitions slot `at_` from `Listen` to
`SynReceived` with `receive_mss = TcpEffect.deviceMss (swapNet net) curMtu` tied to
the accepted SYN timestamp `t = eff.val`, advances `TcpEventMtuOpenRel`, and preserves
every unaffected slot `j ≠ at_` and its effective open MTU verbatim. -/
theorem TcpEventMtuOpenRel.step_listen_syn_accept
    {initMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (free : FreeToAnswer mem s (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hcur_nz : effectiveMtu initMtu dynLog ≠ 0#u32)
    (hv6 : TcpEffect.V6Device net (effectiveMtu initMtu dynLog))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unmapped : mapped_source net = ok false)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
    (hrec_raw : TcpProtoSpec.Received (TcpLayerTopHandshakeArriveBase.netOf net) (tcpOcts bytes.val) (.accept seg))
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
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup = false)
    (hbelow_eq : tcpReadingWithSettle.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (usableMss : ListenSynMssUsable
      (effectiveMtu initMtu dynLog) net row decoded)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    let curMtu := effectiveMtu initMtu dynLog
    ∃ (eff : U64) (finalRow : conn.Conn Bf Rn) (s2 : Tcp M Bf Rn Rw Ow) (ev : CallsEv Msg) (rx : Rx),
      eff.val = max s.clock.val (callTime now) ∧
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s2) ∧
      s2.device_mtu = curMtu ∧
      SlotSome mem s2 at_ finalRow ∧
      slotRecordId at_ finalRow = slotRecordId at_ row ∧
      finalRow.incarnation.state = .SynReceived ∧
      finalRow.now = eff ∧
      rx.t = eff.val ∧
      finalRow.incarnation.ends.network = swapNet net ∧
      finalRow.incarnation.ends.local_port = decoded.fields.destination_port ∧
      finalRow.incarnation.ends.remote_port = decoded.fields.source_port ∧
      finalRow.incarnation.agreed.receive_mss = TcpEffect.deviceMss (swapNet net) curMtu ∧
      (∀ j rj, j ≠ at_ → (SlotSome mem s2 j rj ↔ SlotSome mem s j rj)) ∧
      TcpEventMtuOpenRel mem laws config key cookieKey initMtu s2
        (dynLog ++ [.settle (.base ev)])
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      (∀ cs0 incMtu0,
        MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog)
          (toHostLog (project (projectDynamicMtu dynLog))) cs0 →
        MtuRowsInv mem laws (config.along dynLog) key incMtu0 s cs0 (project (projectDynamicMtu dynLog)) →
        MtuRecordsInv incMtu0 laws s cs0 →
        MtuNotBeforeInv incMtu0 mem laws s cs0 (project (projectDynamicMtu dynLog)) →
        MtuDueInv incMtu0 mem laws s cs0 (project (projectDynamicMtu dynLog)) →
        ∃ init inc inc',
          let nm := slotRecordId at_ row
          let l' := project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))
          let cs' : Nat → List (Inc Msg) := fun n =>
            if n = nm then init ++ [inc']
            else if n ∈ names (toHostLog (project (projectDynamicMtu dynLog))) then cs0 n else []
          let incMtu' : Nat → Nat → U32 := fun n k =>
            if n = nm ∧ k = init.length then curMtu else incMtu0 n k
          cs0 nm = init ++ [inc] ∧
          inc'.proto = [.received rx] ∧
          MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
            (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog l') cs' ∧
          MtuRowsInv mem laws (config.along dynLog) key incMtu' s2 cs' l' ∧
          MtuRecordsInv incMtu' laws s2 cs' ∧
          MtuNotBeforeInv incMtu' mem laws s2 cs' l' ∧
          MtuDueInv incMtu' mem laws s2 cs' l' ∧
          rowMtuOf incMtu' cs' nm = curMtu ∧
          RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) l' nm finalRow inc' ∧
          LastRecords curMtu (runsLaw laws) finalRow (init ++ [inc'])) := by
  let curMtu := effectiveMtu initMtu dynLog
  let l := project (projectDynamicMtu dynLog)
  let r := tcpHostForm (config.along dynLog).receive_bytes 0#u32 key (tcpCookieTags cookieKey)
  let t := r.clock l now
  obtain ⟨eff, ts_off, s2, row', sg, ends, finalRow, heff, harr, -, hsg_seq, hsg_flags, hsg_window, hsg_stamps,
      -, hhel, hher, hhen, htsOffset, hacc, finalOwed, finalOwedStart, finalOwedLen, finalKey, finalTurn,
      finalReports, finalAdvice, finalDeferred, finalDeferredAt, finalClock, finalCount, finalSelected,
      finalOther, finalGeneration, finalCookies, finalDeviceMtu, positive, hrmss, chosen⟩ :=
    mtu_arrive_listen_syn_native now proto dg net bytes syns traffic decoded seg at_ row rel hcur_nz hdec
      unmapped hign hfind hslot hlis hrst hack hsyn hfin hrec_raw hseg_hdr usableMss htake_arr
  rw [rel.clock_inv.key_eq] at chosen
  let taken : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  have htakes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net
      decoded.fields.source_port decoded.fields.destination_port :=
    TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows hslot hlis hfind
  have hloc_bound : ∀ a, boundToAddr row.bound = some a →
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localAddress = a := by
    intro a ha; have hbd := htakes.1.2.2
    cases hrb : row.bound with
    | Any => rw [hrb] at ha; cases ha
    | V4 b4 =>
      rw [hrb] at ha hbd; cases hnn : net with
      | V4 s4 d4 => rw [hnn] at hbd; simp [boundToAddr] at ha; subst a; simp only [hbd, TcpLayerTopHandshakeArriveBase.netSwap, TcpLayerTopHandshakeArriveBase.netOf, TcpProtoSpec.Network.localAddress]
      | V6 _ _ => rw [hnn] at hbd; cases hbd
    | V6 b6 =>
      rw [hrb] at ha hbd; cases hnn : net with
      | V4 _ _ => rw [hnn] at hbd; cases hbd
      | V6 s6 d6 => rw [hnn] at hbd; simp [boundToAddr] at ha; subst a; simp only [hbd, TcpLayerTopHandshakeArriveBase.netSwap, TcpLayerTopHandshakeArriveBase.netOf, TcpProtoSpec.Network.localAddress]
  have ht_eff : t = eff.val := by
    rw [heff, rel.clock_inv.clock_eq]
    show max (callTime now) (r.latest l) = max (r.latest l) (callTime now); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := by
    intro entry member time recorded
    have before := rel.clock_inv.host_time_le entry member time recorded
    rw [rel.clock_inv.clock_eq] at before; exact Nat.le_trans before (Nat.le_max_right _ _)
  let nm : Nat := slotRecordId at_ row
  let pair' : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
     ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  let rx := listenSynRx t arr.arrival bytes decoded false
  let more : RecvMore := segIn.ip
  let net' : TcpProtoSpec.Network := TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)
  let agreed' := listenSynAgreed row' net' decoded
  let he : HostEv Msg := .conn nm ⟨some pair', none, .entry (.received rx more)⟩
  let ev : CallsEv Msg := .host he
  have hdyn_proj : project (projectDynamicMtu (dynLog ++ [.settle (.base ev)])) = l ++ [ev] := by
    simp [projectDynamicMtu, TcpDynamicMtuEv.toSettle, project, TcpSettleEv.toBase, l]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have pairEq : arr.pair = pair' := by simp [arr, pair', HostForm.Arriving.pair, hseg_hdr]
  have ⟨n_s, hn_s, hlt_s, hrow_at⟩ := hslot
  have hslot2_cases : ∀ j rj, SlotSome mem s2 j rj ↔ (at_ = j ∧ finalRow = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n1, hn1, hlt1, hr1⟩
      by_cases hja : j = at_
      · subst hja; rw [finalSelected] at hr1; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr1)⟩
      · rw [finalOther j hja] at hr1; exact Or.inr ⟨hja, n1, finalCount.symm.trans hn1, hlt1, hr1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n1, hn1, hlt1, hr1⟩)
      · exact ⟨n_s, finalCount.trans hn_s, hlt_s, finalSelected⟩
      · exact ⟨n1, finalCount.trans hn1, hlt1, by rw [finalOther j hne]; exact hr1⟩
  have hrowFacts_ex : AcceptedSynRowFacts laws ((config.along dynLog).places (slotRecordId at_ row)) row row' ends eff := by
    obtain ⟨_, _, _, hrows_ex, _, hnb_ex, _⟩ := rel.witness
    exact mtu_accept_syn_row_wf hrows_ex hnb_ex hslot hlis hacc
  have finalFacts := numbered_syn_row hrowFacts_ex chosen
  have hrid : slotRecordId at_ finalRow = nm := by simp [slotRecordId, nm, finalFacts.generation]
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hrow_rst0 : row.reset = conn.Reset.None := by
    obtain ⟨_, _, _, hrows_ex, _, _, _⟩ := rel.witness
    exact (hrows_ex.rows at_ row hslot).live_no_reset (by rw [hlis]; simp)
  have ⟨hclk', hhq'⟩ : DynamicClockInv mem laws (config.along dynLog) key cookieKey
      (effectiveMtu initMtu (dynLog ++ [.settle (.base ev)])) s2
      (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) ∧
      HostQueueInv mem laws s2 (project (projectDynamicMtu (dynLog ++ [.settle (.base ev)]))) := by
    rw [effectiveMtu_append, hdyn_proj]
    exact mtu_listen_syn_clock_and_queue rel.clock_inv rel.host_queue hslot hrow_rst0 hslot2_cases hrid
      finalFacts heff rfl
      (free.syn_apart rel.host_queue.owed_match addresses hnet_of data hdec (by rw [hseg_hdr]) hrst hack hsyn) rfl finalOwed finalOwedStart finalOwedLen finalKey finalTurn
      finalReports finalAdvice finalDeferred finalDeferredAt finalClock finalCount finalCookies finalDeviceMtu
  have hstepWitness : ∀ cs0 incMtu0,
      MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0 (eventMtuAt initMtu dynLog) (toHostLog l) cs0 →
      MtuRowsInv mem laws (config.along dynLog) key incMtu0 s cs0 l →
      MtuRecordsInv incMtu0 laws s cs0 →
      MtuNotBeforeInv incMtu0 mem laws s cs0 l →
      MtuDueInv incMtu0 mem laws s cs0 l →
      ∃ init inc inc',
        let cs' : Nat → List (Inc Msg) := fun n =>
          if n = nm then init ++ [inc'] else if n ∈ names (toHostLog l) then cs0 n else []
        let incMtu' : Nat → Nat → U32 := fun n k => if n = nm ∧ k = init.length then curMtu else incMtu0 n k
        cs0 nm = init ++ [inc] ∧
        inc'.proto = [.received rx] ∧
        MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
          (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog (l ++ [ev])) cs' ∧
        MtuRowsInv mem laws (config.along dynLog) key incMtu' s2 cs' (l ++ [ev]) ∧
        MtuRecordsInv incMtu' laws s2 cs' ∧
        MtuNotBeforeInv incMtu' mem laws s2 cs' (l ++ [ev]) ∧
        MtuDueInv incMtu' mem laws s2 cs' (l ++ [ev]) ∧
        rowMtuOf incMtu' cs' nm = curMtu ∧
        RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm finalRow inc' ∧
        LastRecords curMtu (runsLaw laws) finalRow (init ++ [inc']) := by
    intro cs0 incMtu0 hreads0 hrows0 hrecs0 hnb0 hdue0
    have hwf_at := hrows0.slot_wf at_ row hslot
    obtain ⟨-, inc, hlast_inc, hrm_old_mtu, hgen_pos⟩ := hwf_at.listener hlis
    obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
    have hrec_nm := hreads0.1 nm hrm_old_mtu.in_names
    rw [hcs_nm] at hrec_nm
    have hclean := mtu_listen_clean_of_history hrm_old_mtu hlis hrec_nm
    have hrm_old : RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) l nm row inc :=
      rowMatchesInc_listen_change_mtu hlis hrm_old_mtu
    have hfl : inc.start = .fresh ∨ inc.start = .listen :=
      mtu_inc_start_fresh_or_listen hrec_nm hclean.1
    have hnot_reop : inc.start ≠ .reopened := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
    have hinc_ok_old := hrec_nm.2.2.2.2.2.2.2.2 init.length inc
      (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    have hnotReop_bool : inc.start.isReopened = false := by
      rcases hfl with h1 | h1 <;> rw [h1] <;> rfl
    have hinc_ok : inc.Ok (tcpLocalConfigOf ((config.along dynLog).receive_bytes (slotRecordId at_ row)) curMtu) key 0 tcpEndpointConfig :=
      inc_ok_listen_change_mtu hinc_ok_old hnotReop_bool hclean.1 hclean.2.2.1
        (mtu_listen_inc_local_bound hinc_ok_old hnotReop_bool (hrm_old_mtu.listen_sync hlis).1 hclean.2.2.1)
    have ht_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
      mtu_inc_entries_time_le_of_host_le hreads0 hhost_le hrm_old.in_names (by rw [hcs_nm]; simp)
    let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }
    have matched :=
      accept_syn_rowMatchesInc_core (deviceMtu := curMtu) (v6ev := hv6) (mem := mem) (laws := laws)
        (config := (config.along dynLog).places (slotRecordId at_ row)) (key := key) (arr := arr) hrm_old hclean hlis hnet_of
        hhel (hhel.trans htakes.1.2.1.symm) hher hhen hsg_seq hsg_flags hsg_stamps hsg_window hacc
        hinc_ok hnot_reop hfl ht_le hloc_bound ⟨rfl, hsegIn_ret⟩ hsegIn_loc
        pairEq hrec_raw hseg_hdr hmss_oc hws_oc hts_oc hsp_oc
        hdisc_false hloc_grp_false hrst hack hsyn ht_eff (hrows0.rows at_ row hslot).next_rtt_default positive
    dsimp only at matched; rw [pairEq] at matched
    obtain ⟨hproto', hinc'_ok, hrm_new⟩ := matched
    have takenMatches : RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm taken inc' :=
      { hrm_new with
        window_probe_sync := hrm_new.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl
          (TcpEffect.probing_frame rfl rfl) }
    have lastNew : (init ++ [inc']).getLast? = some inc' := by simp
    have takenFrame := mtu_accepted_syn_row_frame hrows0 hnb0 hslot hlis hacc
      (by rw [← rel.clock_inv.key_eq]; exact htsOffset) lastNew takenMatches
    have takenRecords : LastRecords curMtu (runsLaw laws) taken (init ++ [inc']) := by
      have hlog_new : entries inc'.log = entries inc.log ++ [.received rx more] := by
        show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) = _
        rw [← List.append_assoc, TcpLayerTopHandshakeListenSynTrace.entries_append_ev]; rfl
      have hopened : ({ row with now := eff } : conn.Conn Bf Rn).opened = conn.Opened.Passive := by
        show row.opened = conn.Opened.Passive
        exact TcpLayerTopRowReads.opened_passive_of_listen hrm_old hlis
      exact TcpLayerTopRowsInvPlusArrive.lastRecords_accept_syn_of_run (laws := laws)
        hlis hacc positive hclean.2.2.1 hclean.1 hlog_new
        (TcpLayerTopRowReads.created_of_syn rfl hsyn hack) ht_eff.le hproto'
        takenMatches.ecn_setup_syn_ack hopened
    obtain ⟨finalClauses, finalWf, hlast_new⟩ := TcpLayerTopRowsInvPlusPrepare.seated_row takenFrame.1 takenFrame.2
      takenRecords (stale := fun _ _ => []) (handed := fun _ => false)
      (fun _ last => by obtain rfl := Option.some.inj (lastNew.symm.trans last); exact hinc'_ok)
      ((TcpEffect.synUnsent_true _).mpr ⟨hrowFacts_ex.issued, .inr hrowFacts_ex.state, hrowFacts_ex.max_iss⟩)
      (fun reopened => nomatch hrowFacts_ex.timers.fromTimeWait.symm.trans reopened)
      ((congrArg (seat_syn_iss _ _ _ _ taken key s.micros) hrowFacts_ex.now_eq).trans chosen)
    have matchedFinalRow : RowMatchesInc curMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm finalRow inc' := by
      obtain ⟨_, last, seats, _⟩ := (finalWf.connected (by rw [finalFacts.state]; trivial)).matched
      exact Option.some.inj (last.symm.trans lastNew) ▸ seats
    let cs_clean : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs0 n else []
    have hreads_clean : MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu0
        (eventMtuAt initMtu dynLog) (toHostLog l) cs_clean := mtuHostReads_clean hreads0
    let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs_clean n
    let incMtu' : Nat → Nat → U32 := fun n k => if n = nm ∧ k = init.length then curMtu else incMtu0 n k
    have hcs_clean_nm : cs_clean nm = init ++ [inc] :=
      (ite_eq_left hrm_old.in_names).trans hcs_nm
    let w : Lookup.Awaits AddressesRoutes.Address := ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
    have hwtk : w.takes pair' :=
      ((TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp htakes.1).2
    have hnt : pair' ∉ (held cs0 (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mtu_mem_held_tcbs_iff hreads0 hrows0 pair').mp hmem
      exact htakes.2 j rj hsj
        ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs0 (toHostLog l)).listening :=
      (mtu_mem_held_listening_iff hreads0 hrows0 w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    have hheld_clean : held cs_clean (toHostLog l) = held cs0 (toHostLog l) := by
      unfold held; congr 1
      · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs_clean, hn]
      · apply List.flatMap_congr; intro n hn; unfold recordAt; simp [cs_clean, hn]
    have hholds_clean : Holds cs_clean (toHostLog l) nm (.listen w) := by
      show (recordAt cs_clean (toHostLog l) nm).listening = [w]
      rw [show recordAt cs_clean (toHostLog l) nm = recordAt cs0 (toHostLog l) nm by
        unfold recordAt; simp [cs_clean, hrm_old.in_names]]
      exact congrArg Lookup.Records.listening (mtu_recordAt_listen hreads0 hrows0 hslot hlis)
    have hevSame : ∀ i < (toHostLog l).length,
        eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) i = eventMtuAt initMtu dynLog i := fun _ hi =>
      eventMtuAt_append_left initMtu dynLog [.settle (.base ev)] (by simpa [hostEvsOfSettle, l] using hi)
    have hevok_clean : EvOk (tcpNamedConfigOf (config.along dynLog).receive_bytes
        (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) (toHostLog l).length) key).host.mmsSAtOpen
        cs_clean (toHostLog l) he
        (tcpNamedConfigOf (config.along dynLog).receive_bytes
          (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) (toHostLog l).length) key).host.dropListenSynFin
        ((tcpCookieTags cookieKey).map fun tag =>
          ⟨tag, (tcpNamedConfigOf (config.along dynLog).receive_bytes
            (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)]) (toHostLog l).length) key).host.mmsR,
                tcpEndpointConfig.diffserv⟩) := by
      have hrx_arr : rx.arrival = arr.arrival := rfl
      have hrx_seg : rx.seg = seg := rfl
      simp only [EvOk, he]
      refine ⟨.listen w, ?_, hholds_clean, fun _ _ => ?_⟩
      · rw [show pairOf pair' rx = pair' by simp only [pairOf, pair', hrx_seg, hseg_hdr], hheld_clean]
        refine ⟨?_, hnt, hw_mem, hwtk⟩
        show (discardsBroadcast rx.arrival || discardsSyn rx.arrival) = false
        rw [hrx_arr]; exact Bool.or_eq_false_iff.mpr ⟨hnotGroup, hdisc_false⟩
      · refine ⟨?_, (TcpLayerTopHandshakeArriveBase.mappedSource_of_network hnet_of).trans
          (ok_inj ((TcpEffect.mapped_source_eq net).symm.trans unmapped))⟩
        exact ⟨rfl, hdisc_false, by simp only [discardsBroadcast, hrx_arr]; exact hnotGroup,
          by rw [hrx_arr]; exact hrst, by rw [hrx_arr]; exact hack,
          by rw [hrx_arr]; exact hsyn, Or.inr (by rw [hrx_arr]; exact hfin)⟩
    have htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg) := by
      have hrx_seg : rx.seg = seg := rfl
      exact TagOk.received (by simp only [hrx_seg, hseg_hdr, pair'])
        (by simp only [hrx_seg, hseg_hdr, pair']) (by simp only [pair', more, hsegIn_loc])
    have huniq_tcb0 : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs_clean (toHostLog l) nm').tcbs := by
      intro nm' _ hmem
      by_cases hnm' : nm' ∈ names (toHostLog l)
      · rw [← hheld_clean] at hnt; exact hnt (List.mem_flatMap.mpr ⟨nm', hnm', hmem⟩)
      · unfold recordAt stateOf at hmem; simp [cs_clean, hnm', current] at hmem
    have hphase_ne : phase agreed' [.received rx] ≠ .start := by
      have hp := matchedFinalRow.phase_eq; rw [hproto'] at hp; rw [hp]
      simp [rowPhase, show finalRow.state = .SynReceived from finalFacts.state]
    have hreads' : MtuHostReads (config.along dynLog).receive_bytes key cookieKey incMtu'
        (eventMtuAt initMtu (dynLog ++ [.settle (.base ev)])) (toHostLog (l ++ [ev])) cs' := by
      rw [hthl]
      exact mtuHostReads_snoc_listen_syn hreads_clean nm row.bound pair' agreed' rx more init inc curMtu hevSame
        hrm_old.in_names hcs_clean_nm hfl hclean.1 hclean.2.1 hclean.2.2.1 hclean.2.2.2
        (by rw [hproto']; simp [ended, withPrefix, withPrefixAux]) hphase_ne htag hinc'_ok
        (fun before => TcpLayerTopFrameToListen.handOffsOk_append_same before hrows0.handOffs_complete
          (fun _ _ _ hm hcl0 => by obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp hm); cases hcl0)
          (fun _ _ => rfl) (fun _ _ => rfl))
        hevok_clean (fun a ha ta hta => hhost_le a ha ta hta) huniq_tcb0
    have hrmtu_nm : rowMtuOf incMtu' cs' nm = curMtu := by simp [rowMtuOf, incMtu', cs']
    have hrmtu_other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → rowMtuOf incMtu' cs' n = rowMtuOf incMtu0 cs0 n := by
      intro n hne hn; simp [rowMtuOf, incMtu', cs', cs_clean, hne, hn]
    have hnames' : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
      intro n; rw [hthl, TcpLayerTopHandshakeHostLog.names_append]
      simp only [names, he, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h1 => h1.elim id (fun h2 => h2 ▸ hrm_old.in_names), Or.inl⟩
    have hostSuffix : toHostLog (l ++ [ev]) = toHostLog l ++
        ([⟨some pair', none, .entry (.received rx more)⟩] : List (Tagged Msg)).map (HostEv.conn nm) := hthl
    have hrm_other : ∀ m n r0 c0, n ≠ nm → RowMatchesInc m (bufLaw laws) (runsLaw laws) l n r0 c0 →
        RowMatchesInc m (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 :=
      fun _ _ _ _ diff hm => TcpLayerTopCloseHelpers.rmi_other_slot (laws := laws) diff hostSuffix hm
    have hrm_other_back : ∀ m n r0 c0, n ≠ nm → RowMatchesInc m (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
        RowMatchesInc m (bufLaw laws) (runsLaw laws) l n r0 c0 :=
      fun _ _ _ _ diff hm => TcpLayerTopCloseHelpers.rmi_other_slot_back (laws := laws) diff hostSuffix hm
    have hact_cases : ∀ j rj c0, MtuActiveRowInc incMtu' mem laws s2 cs' (l ++ [ev]) j rj c0 →
        (at_ = j ∧ finalRow = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ MtuActiveRowInc incMtu0 mem laws s cs0 l j rj c0) := by
      rintro j rj c0 ⟨hsj, hne, hgl, hm⟩
      rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
      · rw [hrid] at hgl; simp only [cs', ↓reduceIte, List.getLast?_append_of_ne_nil init (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hgl
        exact Or.inl ⟨rfl, rfl, hgl⟩
      · have hnm_ne := hslot_ne_nm j rj hja hs_old
        have hnm_l := (hnames' _).mp hm.in_names
        rw [hrmtu_other _ hnm_ne hnm_l] at hm
        simp only [cs', hnm_ne, cs_clean, hnm_l, ↓reduceIte] at hgl
        exact Or.inr ⟨hja, hs_old, hne, hgl, hrm_other_back _ _ _ _ hnm_ne hm⟩
    have acceptedFacts : TcpLayerTopTimersTickFrameRe.IncFacts inc' :=
      TcpLayerTopTimersTickFrameRe.IncFacts.of_listener_receive hproto'
        rfl
        (fun y m quiet => hrows0.reopen_no_syn_data nm hrm_old.in_names inc (by rw [hcs_nm]; simp) y m quiet)
    have noHandoff : ∀ n tag t0, HostEv.conn n tag ∈ [he] → tag.ev ≠ .entry (.wire (.closed t0 .handOff)) := by
      intro n tag t0 hm hcl0; obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp hm); cases hcl0
    have priorRecord (n : Nat) (diff : n ≠ nm) (named : n ∈ names (toHostLog l)) : cs' n = cs0 n := by
      simp only [cs', diff, cs_clean, named, ↓reduceIte]
    have currentFrame (i n : Nat) (tag : Tagged Msg) (time : Nat)
        (atClose : (toHostLog l)[i]? = some (.conn n tag))
        (closes : tag.ev = .entry (.wire (.closed time .handOff))) :
        (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
          (current (cs0 n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
      by_cases same : n = nm
      · subst n
        have before := TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen
          hrec_nm.2.2.2.2.2.1 hclean.2.2.1 atClose closes id
        rw [show cs' nm = init ++ [inc'] from ite_eq_left rfl, hcs_nm,
          TcpLayerTopHandshakeHostLog.current_append_left init [inc'] before,
          TcpLayerTopHandshakeHostLog.current_append_left init [inc] before]
      · rw [priorRecord n same (mem_names_of_conn_mem (List.mem_of_getElem? atClose))]
    have recordFrame (i n : Nat) (named : n ∈ names ((toHostLog l).take i)) :
        recordAt cs' ((toHostLog l).take i) n = recordAt cs0 ((toHostLog l).take i) n := by
      rw [recordAt_eq, recordAt_eq]
      by_cases same : n = nm
      · subst n
        have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) := by
          simpa [TcpLayerTopHandshakeHostLog.totalOwn] using congrArg List.length hrec_nm.2.2.2.2.2.1
        have limit : (subLog nm ((toHostLog l).take i)).length ≤ TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) := by
          rw [← htot]; exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog l) i
        rw [show cs' nm = init ++ [inc'] from ite_eq_left rfl, hcs_nm]
        exact TcpLayerTopHandshakeListenSynTrace.stateOf_snoc_listen_le init inc pair' agreed'
          (.entry (.received rx more)) hclean.1 hclean.2.2.1 limit _
      · rw [priorRecord n same (TcpLayerTopHandshakeHostLog.mem_names_take named)]
    have hrows' : MtuRowsInv mem laws (config.along dynLog) key incMtu' s2 cs' (l ++ [ev]) :=
      { count_ok := by obtain ⟨n0, h1, h2⟩ := hrows0.count_ok; exact ⟨n0, finalCount.trans h1, h2⟩
        rows := fun j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hs_old⟩
          · rw [hrid]; exact finalClauses
          · exact hrows0.rows j rj hs_old
        reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
          have hn_l := (hnames' n).mp hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · exact hrows0.reopen_no_syn_data nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) y m hcar
            · exact acceptedFacts.1 y m hcar
          · rw [priorRecord n hnn hn_l] at hc0; exact hrows0.reopen_no_syn_data n hn_l c0 hc0 y m hcar
        listen_start_clean := fun n hn c0 hc0 next => by
          have hn_l := (hnames' n).mp hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · exact hrows0.listen_start_clean nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) next
            · exact acceptedFacts.2.1 next
          · rw [priorRecord n hnn hn_l] at hc0; exact hrows0.listen_start_clean n hn_l c0 hc0 next
        all_syns_ws := fun n hn c0 hc0 hnc => by
          have hn_l := (hnames' n).mp hn
          by_cases hnn : n = nm
          · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with h1 | rfl
            · exact hrows0.all_syns_ws nm hn_l c0 (by rw [hcs_nm]; exact List.mem_append_left _ h1) hnc
            · exact acceptedFacts.2.2 hnc
          · rw [priorRecord n hnn hn_l] at hc0; exact hrows0.all_syns_ws n hn_l c0 hc0 hnc
        slot_wf := fun j rj hsj => by
          rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
          · rw [hrid, hrmtu_nm]; simpa only [cs', ↓reduceIte] using finalWf
          · have hw := hrows0.slot_wf j rj hs_old
            have hnm_ne := hslot_ne_nm j rj hja hs_old
            refine
              { hw with
                listener := fun hl => by
                  obtain ⟨hwk, c0, hgl, hm, hg⟩ := hw.listener hl
                  rw [hrmtu_other _ hnm_ne hm.in_names, priorRecord _ hnm_ne hm.in_names]
                  exact ⟨hwk, c0, hgl, hrm_other _ _ _ _ hnm_ne hm, hg⟩
                connected := fun hft => by
                  obtain ⟨c0, hgl, hm, hg⟩ := (hw.connected hft).matched
                  rw [hrmtu_other _ hnm_ne hm.in_names, priorRecord _ hnm_ne hm.in_names]
                  exact { (hw.connected hft) with matched := ⟨c0, hgl, hrm_other _ _ _ _ hnm_ne hm, hg⟩ } }
        closed_inc_ended := fun n hn c0 hc0 hnot => by
          have hn_l := (hnames' n).mp hn
          have hc_old : c0 ∈ cs0 n := by
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with h1 | rfl
              · rw [hcs_nm]; exact List.mem_append_left _ h1
              · exfalso; exact hnot ⟨at_, finalRow, (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [finalFacts.state]; simp, hrid, by rw [hrmtu_nm]; exact matchedFinalRow⟩
            · rw [priorRecord n hnn hn_l] at hc0; exact hc0
          have hnot_old : ¬ MtuActiveRowOwns incMtu0 mem laws s cs0 l n c0 := by
            rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
            by_cases hja : j = at_
            · subst hja; obtain ⟨_, _, _, h1⟩ := hsj; obtain rfl := Option.some.inj (ok_inj (h1.symm.trans hrow_at))
              have : n = nm := hid.symm; subst this
              simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with h1 | rfl
              · have := HostCalls.Uniq.ended_of_mem_init_linked init inc hrec_nm.2.1 c0 h1
                rw [hrmj.not_ended] at this; cases this
              · have hlen_ne : inc'.own.length ≠ inc.own.length := by simp [inc']
                have heq : inc' = inc := by
                  rw [hcs_nm] at hc_old; rcases List.mem_append.mp hc_old with hprev | hlast
                  · have := HostCalls.Uniq.ended_of_mem_init_linked init inc hrec_nm.2.1 inc' hprev
                    rw [hrmj.not_ended] at this; cases this
                  · exact List.mem_singleton.mp hlast
                exact hlen_ne (congrArg (fun z : Inc Msg => z.own.length) heq)
            · have hnm_ne := hslot_ne_nm j rj hja hsj; rw [hid] at hnm_ne
              exact hnot ⟨j, rj, (hslot2_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne_cl, hid,
                by rw [hrmtu_other n hnm_ne hrmj.in_names]; exact hrm_other _ _ _ _ hnm_ne hrmj⟩
          exact hrows0.closed_inc_ended n hn_l c0 hc_old hnot_old
        ungiven_places := hrows0.ungiven_places.of_slot (new := finalRow) hslot
          ((finalWf.stored.held (LetGo.not_of_state finalFacts.state)).trans
            ((hrows0.slot_wf at_ row hslot).stored.held (LetGo.not_of_state hlis)).symm)
          (fun j r => (hslot2_cases j r).mp)
        unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
          have hno_match_ends : ∀ k rk, SlotSome mem s k rk → HasFourTuple rk.state → rk.ends ≠ ends := by
            intro k rk hsk hftk heq; apply htakes.2 k rk hsk
            refine ⟨hftk, by rw [heq, hhel], by rw [heq, hher], ?_⟩
            rw [heq, hhen]; cases net <;> simp [swapNet]
          rcases (hslot2_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
          rcases (hslot2_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
          · exact False.elim (hij rfl)
          · rw [finalFacts.ends_eq]; exact (hno_match_ends j r2 hs2' hft2).symm
          · rw [finalFacts.ends_eq]; exact hno_match_ends i r1 hs1' hft1
          · exact hrows0.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
        reopen_saved_sync := fun j rj c0 ha hftw => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
          · rw [finalFacts.timers.fromTimeWait] at hftw; cases hftw
          · exact hrows0.reopen_saved_sync j rj c0 ha0 hftw
        gen_mono := fun j g hmem => by rw [finalGeneration]; exact hrows0.gen_mono j g ((hnames' _).mp hmem)
        handOffs_complete := hthl.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows0.handOffs_complete noHandoff
        handoff_recipient := fun j r0 c0 active inherited => by
          rcases hact_cases j r0 c0 active with ⟨rfl, rfl, rfl⟩ | ⟨diff, old⟩
          · rw [finalFacts.timers.fromTimeWait] at inherited; cases inherited
          · have same := priorRecord (slotRecordId j r0) (hslot_ne_nm j r0 diff old.1) old.2.2.2.in_names
            rw [hthl, hostHandedOff_append_same same
              (fun i donor close t0 _ atClose closes _ => TcpLayerTopFrameToListen.handOffRecipient_in_prefix
                hrows0.handOffs_complete noHandoff i donor close t0 atClose closes)
              (fun i n tag time _ atClose closes =>
                TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n tag time atClose closes))
              (fun i _ n named => congrArg (·.listening) (recordFrame i n named))
              c0 (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
            exact hrows0.handoff_recipient j r0 c0 old inherited
        handoff_isn_floor := fun k twNm x t0 j r0 c0 y active atClose closes hlt paired chosen unsent => by
          rw [hthl] at atClose paired chosen ⊢
          have nextBefore := TcpLayerTopFrameToListen.handOffRecipient_in_prefix
            hrows0.handOffs_complete noHandoff k twNm x t0 atClose closes
          have before : k < (toHostLog l).length := by omega
          rw [List.getElem?_append_left before] at atClose
          rw [List.getElem?_append_left nextBefore] at paired
          rw [List.take_append_of_le_length (Nat.le_of_lt nextBefore)] at chosen
          rcases hact_cases j r0 c0 active with ⟨rfl, rfl, rfl⟩ | ⟨diff, old⟩
          · rw [hrid] at paired chosen
            have earlier : (subLog nm ((toHostLog l).take (k + 1))).length <
                TcpLayerTopHandshakeHostLog.totalOwn init := by
              obtain ⟨_, _, _, _, hsucc⟩ := hreads0.2.2.2.2.2.2.2.1 k twNm x t0 atClose closes
              obtain ⟨_, _, r_rx, m_rx, _, atRecv, hrecv, _, _, _, _⟩ :=
                hsucc (by rw [List.getElem?_eq_some_iff] at paired; exact paired.1)
              rw [paired] at atRecv
              obtain ⟨_, rfl⟩ := HostEv.conn.inj (Option.some.inj atRecv)
              exact TcpLayerTopHandshakeListenSynTrace.entry_before_last_listen
                hrec_nm.2.2.2.2.2.1 hclean.2.2.1 paired hrecv id
            rw [show cs' nm = init ++ [inc'] from ite_eq_left rfl,
              TcpLayerTopHandshakeHostLog.incAt_append_left init [inc'] earlier] at chosen
            exact (Bool.false_ne_true (matchedFinalRow.not_ended.symm.trans
              (HostCalls.Uniq.ended_of_mem_init_linked init inc hrec_nm.2.1 inc'
                (incAt_mem _ _ _ chosen)))).elim
          · have same := priorRecord (slotRecordId j r0) (hslot_ne_nm j r0 diff old.1) old.2.2.2.in_names
            rw [same] at chosen
            obtain ⟨twC, twEvs, hcur_old, hftw_old, hfloor_old⟩ :=
              hrows0.handoff_isn_floor k twNm x t0 j r0 c0 y old atClose closes nextBefore paired chosen unsent
            have hcf := currentFrame k twNm x t0 atClose closes
            rw [hcur_old] at hcf
            cases hcur_new : current (cs' twNm) (subLog twNm ((toHostLog l).take k)).length with
            | none => rw [hcur_new] at hcf; simp at hcf
            | some p =>
              rw [hcur_new] at hcf; simp only [Option.map_some, Option.some.injEq] at hcf
              have hcf2 := Prod.mk.inj hcf
              obtain ⟨_, hent⟩ := Prod.mk.inj hcf2.2
              refine ⟨p.1, p.2, by rw [List.take_append_of_le_length (Nat.le_of_lt before)]; exact hcur_new, hftw_old, ?_⟩
              rwa [hcf2.1, hent] }
    have hrecs' : MtuRecordsInv incMtu' laws s2 cs' := fun j rj hsj => by
      rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hs_old⟩
      · rw [hrid, hrmtu_nm]; simp only [cs', ↓reduceIte]; exact hlast_new
      · have hnm_ne := hslot_ne_nm j rj hja hs_old
        by_cases hft : HasFourTuple rj.state
        · obtain ⟨_, _, hm, _⟩ := ((hrows0.slot_wf j rj hs_old).connected hft).matched
          rw [hrmtu_other _ hnm_ne hm.in_names, priorRecord _ hnm_ne hm.in_names]; exact hrecs0 j rj hs_old
        · exact LastRecords.of_not_four hft
    obtain ⟨hnb', hdue'⟩ := mtu_listen_syn_notBefore_due hnb0 hdue0 hact_cases hslot2_cases
      finalFacts.state finalFacts.timers finalFacts.owes finalFacts.reset
      matchedFinalRow.no_pending_obl hproto'
      (TcpLayerTopHandshakeListenSynTrace.needsAck_listen_syn agreed' rx rfl rfl)
      (by rw [finalClock]; exact hclk_le) finalReports finalFacts.una_max
    exact ⟨init, inc, inc', hcs_nm, hproto', hreads', hrows', hrecs', hnb', hdue', hrmtu_nm, matchedFinalRow, hlast_new⟩
  obtain ⟨cs_w, incMtu_w, hr_w, hro_w, hre_w, hnb_w, hdu_w⟩ := rel.witness
  obtain ⟨init_w, inc_w, inc'_w, -, -, hr_w', hro_w', hre_w', hnb_w', hdu_w', -, -, -⟩ :=
    hstepWitness cs_w incMtu_w hr_w hro_w hre_w hnb_w hdu_w
  obtain ⟨hBase, waits, trace, agrees, accounted⟩ := rel.resolution
  have hwaiter : WaitersAccounted (mem := mem) s2 waits := by
    apply accounted.of_waiterKept
    intro j rj hsj hmarked
    rcases (hslot2_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
    · have took : TcpEffect.Keeps taken row (· = ends) := { TcpEffect.accept_syn_with_mtu_waiter hacc hlis with }
      obtain ⟨-, opening, -, -, due⟩ := TcpEffect.accept_syn_with_mtu_named hacc
      have kept := SameHolder.of_waiter (((TcpEffect.seat_syn_iss_waiter chosen due (.inr opening)).mono fun _ =>
          False.elim).trans took)
      exact ⟨row, hslot, kept.generation, kept.same_wait hmarked⟩
    · exact ⟨rj, hs_old, rfl, rfl⟩
  have hres_eq : resolutions (l ++ [ev]) = resolutions l := by simp [resolutions, ev]
  have hrx_input : rx.input more = segIn :=
    TcpLayerTopHandshakeArriveListenSyn.listenSynRx_input hsegIn_bytes hsourceMatch
  have hkept' : Kept (dynamicMtuForm config key cookieKey initMtu) tcpReadingWithSettle
      (dynLog ++ [.settle (.base ev)])
      (h ++ [.below (.Upward (.Transport proto dg))]) := by
    have hall : (dynamicMtuForm config key cookieKey initMtu).Allowed (dynLog ++ [.settle (.base ev)]) := by
      refine ⟨rel.kept.allowed.1, fun mtu hm => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hm with hm0 | hm1
        · exact rel.kept.allowed.2.1 mtu hm0
        · simp at hm1
      · rw [along_settle_base, hdyn_proj]; exact ⟨_, _, hr_w'⟩
      · rw [hdyn_proj, howed_eq]; exact rel.kept.allowed.2.2.2.1
      · rw [hdyn_proj, hrep_eq]; exact rel.kept.allowed.2.2.2.2.1
      · exact hclk'.non_decreasing
      · have hproj_settle : projectDynamicMtu (dynLog ++ [.settle (.base ev)]) =
            projectDynamicMtu dynLog ++ ([ev].map TcpSettleEv.base) := by
          simp [projectDynamicMtu, TcpDynamicMtuEv.toSettle]
        rw [hproj_settle]
        exact (settleFlushTimeOk_append_map_base _ [ev]).mpr rel.kept.allowed.2.2.2.2.2.2.1
      · rw [hdyn_proj, hres_eq]; exact ⟨waits, trace⟩
    refine ⟨hall, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, rel.kept.below, tookBelow_append, List.nil_append]
      simp [dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution,
        HostCalls.form, ev, he, pair', CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below,
        hostBelowToCalls, tookBelow, hrx_input, hbelow_eq]
    · rw [List.flatMap_append, rel.kept.above, tookAbove_append, List.nil_append]
      simp [dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution,
        HostCalls.form, ev, he, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReadingWithSettle.up (ups _) ((dynLog ++ _).flatMap _)
      rw [ups_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append rel.kept.up (by
        simp [ups, Calls.Ev.asUp, dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm,
          formWithResolution, HostCalls.form, ev, he, CallsEv.up, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReadingWithSettle.down (downs _) ((dynLog ++ _).flatMap _)
      rw [downs_append, List.flatMap_append]
      exact TcpLayerTopHandshakeSpecs.forall₂_append rel.kept.down (by
        simp [downs, Calls.Ev.asDown, dynamicMtuForm, openResolutionFormWithSettle, formWithSettle, openResolutionForm,
          formWithResolution, HostCalls.form, ev, he, CallsEv.down, HostEv.down, Tagged.down, TcpProtoSpec.Ev.down])
  have hrel' : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s2
      (dynLog ++ [.settle (.base ev)]) (h ++ [.below (.Upward (.Transport proto dg))]) :=
    { kept := hkept', clock_inv := by rw [along_settle_base]; exact hclk', host_queue := hhq',
      witness := by rw [along_settle_base, hdyn_proj]; exact ⟨_, _, hr_w', hro_w', hre_w', hnb_w', hdu_w'⟩,
      opened := by rw [hdyn_proj, hthl]; exact rel.opened.append (NoOpenOrTimer.conn (fun _ _ _ _ heq => by cases heq)),
      resolution := by rw [hdyn_proj, hres_eq]; exact ⟨hBase, waits, trace, agrees, hwaiter⟩ }
  refine ⟨eff, finalRow, s2, ev, rx, heff, harr, finalDeviceMtu.trans rel.clock_inv.device_mtu_eq,
    (hslot2_cases at_ finalRow).mpr (Or.inl ⟨rfl, rfl⟩), hrid, finalFacts.state, finalFacts.now_eq,
    ht_eff, by change finalRow.ends.network = swapNet net; rw [finalFacts.ends_eq, hhen],
    by change finalRow.ends.local_port = _; rw [finalFacts.ends_eq, hhel],
    by change finalRow.ends.remote_port = _; rw [finalFacts.ends_eq, hher],
    (congrArg (·.receive_mss) finalFacts.agreed).trans hrmss, fun j rj hne => by rw [hslot2_cases]; simp [Ne.symm hne, hne], hrel',
    fun cs0 incMtu0 h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨init, inc, inc', hcs0_nm, hpr', h1', h2', h3', h4', h5', hrmtu', hrm', hlast'⟩ :=
    hstepWitness cs0 incMtu0 h1 h2 h3 h4 h5
  refine ⟨init, inc, inc', hcs0_nm, hpr', ?_, ?_, h3', ?_, ?_, hrmtu', ?_, hlast'⟩
  · rw [hdyn_proj]; exact h1'
  · rw [hdyn_proj]; exact h2'
  · rw [hdyn_proj]; exact h4'
  · rw [hdyn_proj]; exact h5'
  · rw [hdyn_proj]; exact hrm'

end ListenSynAcceptStep

end TcpDeviceMtu
