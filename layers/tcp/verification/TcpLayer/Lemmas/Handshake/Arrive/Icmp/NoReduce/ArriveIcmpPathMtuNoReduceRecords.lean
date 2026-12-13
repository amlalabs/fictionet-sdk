import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Timers.Tick.Close.Row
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Kept
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.QuietTrace
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.HostReads
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuCmssPos
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuNoReducePmtuOk
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Errored
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopArriveOver
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowPathNative
open TcpLayerTopRowsInvPlus
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpNoReduce

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj)

/-! ## Selected PMTU no-reduction return (`ArriveOblRecords`, `ArriveObl`, `ArriveOblPlus`) -/

variable {M Bf Rn Rw Ow : Type}

/-- Named-witness `ArriveOblRecords` for a matched in-flight ICMP `TooBig` arrival
on the PMTU no-reduction branch (`noCut`: explicit PMTU report at/above the current
path limit or below the 68/1280 floor, or legacy IPv4 zero-MTU quiet floor / non-reducing
plateau), carrying the selected row's `RowPathCong` and preserving `RecordsInv`. -/
theorem arrive_icmp_path_mtu_no_reduce_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced : conn.Conn Bf Rn)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hKept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (hClk : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hQ : HostQueueInv mem laws s l)
    (hNWC : NoWireClose (toHostLog l))
    (hNWC_nrc : NoRttClearLog (toHostLog l))
    (hOF : OpenFirstLog (toHostLog l))
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hpath : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc → RowPathCong deviceMtu row inc)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 row.ends.network)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hbounds : 2 ≤ (tcpErroredOf e).messageLength)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una ≤ pos)
    (hpos_lt : pos < row.send.max)
    (htotal_read : v6 = false → total.val = (tcpErroredOf e).quotedTotalLength)
    (hihl_read : v6 = false → ihl.val = (tcpErroredOf e).quotedHeaderLength ∧
      (tcpErroredOf e).quotedHeaderLength ≤ 60)
    (hpmtu_run : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val
        (cfgPath deviceMtu config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (cfgPath deviceMtu config.receive_bytes key (rowIpVersion row) [] - fixedHeaderLen)))
    (noRetry : ¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
      reduced.incarnation.send.iss < reduced.incarnation.send.una))
    (hrow' :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      (s'.reports_owed = true ∨ s'.reports_owed = s.reports_owed) ∧
      s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        if j = at_ then ok (some reduced)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_ro, hf_ao, hf_dm, hf_da, hf_clk, hcnt_eq, hrow_eq⟩ := hrow'
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let ie : IcmpError Msg := tcpErroredOf e
  let nm : Nat := slotRecordId at_ row
  let xs : List LayerEv := [.below (.Upward (.Error p e))]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, hClk.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
  have hrep_owed_imp : s'.reports_owed = false → s.reports_owed = false := fun hf => by
    rcases hf_ro with ht | heq
    · rw [ht] at hf; cases hf
    · rwa [← heq]
  have hrep_owed_true : s.reports_owed = true → s'.reports_owed = true := fun ht => by
    rcases hf_ro with h | heq
    · exact h
    · rw [heq]; exact ht
  have hwf_i := hrows.slot_wf at_ row hslot
  have hf_i := hwf_i.connected hft
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ :=
    (hrows.connected hslot hft).matched
  have hne_cl : row.state ≠ .Closed := by intro hcl; rw [hcl] at hft; exact hft
  have huna_lt_max : row.send.una.val < row.send.max.val := by
    have h1 : row.send.una.val ≤ pos.val := huna_le
    have h2 : pos.val < row.send.max.val := hpos_lt
    omega
  have hlive_tw : row.state ≠ .TimeWait := fun htw => by
    have heq := congrArg UScalar.val (hrm.tw_una_max htw)
    omega
  have hpath_row : RowPathCong deviceMtu row inc := hpath inc hinc_last
  obtain ⟨hpath_next, hest_cmss, _, pmss, smss, cmss, ow, hsm, hcm, hsm_cm, hsm_eq, how, hcm_est,
    hwindow, hshape⟩ :=
    pmtu_no_reduce_row_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key hrm hpath_row hft hlive_tw mtu total ihl hpmtu_run noCut
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := ow,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := reduced.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }
  have hred_eq : reduced = row' := hshape
  have hcm_pos : cmss.val < row.congestion.mss.val → 0 < cmss.val := by
    have pos := pmtu_cmss_pos
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      hpath_row hft mtu total ihl hpmtu_run
    rw [hshape] at pos
    exact pos
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hgl : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last; exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hgl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let ev1 : CallsEv Msg := .host (.conn nm x1)
  let es : List (CallsEv Msg) := [ev1]
  let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hthl : toHostLog (l ++ es) = toHostLog l ++ [.conn nm x1] := by
    rw [toHostLog_append]; rfl
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie)])) = _
    rw [← List.append_assoc, entries_snoc_icmp]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_snoc_icmp]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hClk.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    inc_entries_time_le hreads hrm.in_names hinc_mem hht_le
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    have := hf_i.iss_le_una; omega
  obtain ⟨hiss_eq, huna_eq, hnxt_eq, -, -⟩ := hrm.snd_sync hft hiss_lt_max
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hinf : ie.seqInFlight inc.agreed inc.proto = true :=
    seqInFlight_of_lift_seq (by rw [hiss_eq]; rfl) huna_eq hnxt_eq hqseq
      (by have := hf_i.iss_min; have := hf_i.iss_le_una; omega)
      (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
      (span_of_room hf_i.send_room) hlift huna_le hpos_lt
  have hsoft_false : ie.soft = false := by
    obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
    have checkedEq : checked = msg := ok_inj (checkedRun.symm.trans hmsg)
    subst checked
    obtain ⟨nativeType, nativeCode⟩ := checkedTags
    obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
    have kind := isMtu mtu (ok_inj (native.symm.trans reading))
    unfold IcmpError.soft
    dsimp only [ie]
    rw [← hv6_eq, ← nativeType, ← nativeCode]
    rcases kind with ⟨rfl, hk⟩ | ⟨rfl, hk, hc⟩
    · simp [hk]
    · simp [hk, hc]
  have hquiet : ie.soft = true → ie.seqInFlight inc.agreed (proj (entries inc.log)) = true →
      reportsOn tcpEndpointConfig (entries inc.log) = false := by
    intro hs _; rw [hsoft_false] at hs; cases hs
  have oldPmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log) :=
    htrace.icmp_path_mtu
  have pmtu : IcmpPathMtuOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      (entries inc.log ++ [.icmp t ie]) :=
    pmtu_no_reduce_pmtu_ok
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key hrm hpath_row hft oldPmtu t e msg v6 mtu total ihl
      hpmtu_run noCut hmsg hbounds reading hv6_eq hv6_net hproto6 hinf htotal_read hihl_read
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_icmp_quiet
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t ie htrace hrm.no_pending_obl hent_le hquiet pmtu
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun z hz => ?_, by rw [hinc'_ent]; exact htrace'.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩
    rw [List.mem_append, List.mem_singleton] at hz
    rcases hz with h0 | rfl
    · exact hev_ok z h0
    · trivial
  have hpair_eq : endsToPair row.ends = inc.pair := hrm.pair_eq hft
  have hrec_tcb : recordAt cs (toHostLog l) nm = ⟨[inc.pair], []⟩ := by
    rw [← hpair_eq]; exact recordAt_tcb hreads hrows hslot hft
  have hev1 : EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs (toHostLog l) (.conn nm x1) := by
    refine ⟨inc.pair, hproto6, by rw [← hpair_eq]; exact hqpair, ?_, fun _ hq => Option.some.inj hq.symm⟩
    unfold Holds; rw [hrec_tcb]
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl; simpa [totalOwn] using hfl
  have hstate_same :
      stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1) (awaitsAt nm (toHostLog l)) =
        recordAt cs (toHostLog l) nm := by
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub_d : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub, hsub_d, inc', List.take_length]
    have htk : (inc.own ++ [x1.ev]).take (inc.own.length + 1) = inc.own ++ [x1.ev] := by
      rw [List.take_append]; simp
    rw [htk]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [x1.ev]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, proj, x1, Entry.event?]
    have hl1 : HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.listens (inc.carried ++ inc.own) := by
      unfold HostForm.listens
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    have ha1 : HostForm.activeOpen (inc.carried ++ (inc.own ++ [x1.ev])) = HostForm.activeOpen (inc.carried ++ inc.own) := by
      unfold HostForm.activeOpen
      rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
      simp [entries, x1, lastCall]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact TcpLayerTopHandshakeArriveIcmp.hostReads_snoc_icmp hreads hrm.in_names hcs_nm
      hrows.handOffs_complete hrm.not_ended hht_le hev1 hinc'_ok
      (fun nm' p' hne hp => by
        change p' ∈ (stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
          (awaitsAt nm (toHostLog l))).tcbs at hp
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p' (Ne.symm hne)
        simpa using hu (by simpa using hp))
  have hlat_eq : r.latest (l ++ es) = t := latest_append_const l es now (by simp [es]) (by
    intro e0 he0; simp only [es, List.mem_singleton] at he0
    subst he0; rfl)
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_snoc_ev hClk.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ es) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ es) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  obtain ⟨prs, hprs_eq, hprs_nd, hprs_pend, hprs_mem⟩ := hQ.pending_reports_match
  have hKept' : Kept r tcpReading (l ++ es) (h ++ xs) := by
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hKept.allowed.2.1,
      by rw [hrep_eq]; exact hKept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1 (by simp [es, ev1]),
      hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hKept.allowed.2.2.2.2.2.2 (by simp [es, ev1, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hKept.below, tookBelow_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, ie, CallsEv.below, HostEv.below,
        Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls, tookBelow, tcpReading]
    · rw [List.flatMap_append, hKept.above, tookAbove_append, List.nil_append]
      simp [r, tcpHostForm, HostCalls.form, es, ev1, x1, xs, CallsEv.above, HostEv.above,
        Tagged.above, TcpProtoSpec.Ev.above, tookAbove]
    · change List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ es).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hKept.up (by
        simp [es, ev1, x1, xs, ups, Calls.Ev.asUp, CallsEv.up, HostEv.up, Tagged.up,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen])
    · change List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ es).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hKept.down (by
        simp [es, ev1, x1, xs, downs, Calls.Ev.asDown, CallsEv.down, HostEv.down, Tagged.down,
          TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte, hred_eq] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, ha, _⟩ := hslot; exact ⟨n, hcnt_eq.trans hn, ha, by rw [hrow_eq at_]; simp [hred_eq]⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ es)) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := fun n => by
    rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (· ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hnn : n = nm
    · subst n; rw [awaitsAt_snoc_non_open _ _ x1 rfl]
    · rw [awaitsAt_snoc_ne (Ne.symm hnn)]
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' := by
    refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrm
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) [.agreed, .congestion]
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | repeat' constructor)
      TcpLayerTopHandshakeArriveIcmp.icmpKept (TcpLayerTopHandshakeArriveIcmp.icmp_log_kept nm l inc t ie hno') ?_
    frame_rest
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .listen_sync
      exact fun hlis => by rw [hlis] at hft; exact False.elim hft
    case syn_sent_syns =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .syn_sent_syns
      exact fun hss => by rw [hinc'_proto]; exact hrm.syn_sent_syns hss
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .syn_recv_listen_carried
      exact fun hsr hop => by
        have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
          show phase inc.agreed inc.proto ≠ .start
          have hsr0 : row.state = .SynReceived := hsr
          rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
        have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
          show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev])) = _
          rw [← List.append_assoc]
          exact listenCarried_snoc_icmp_of_ne_start inc.agreed inc.log t ie hph_ne
        dsimp only; rw [hlc_eq, haw_eq]
        exact hrm.syn_recv_listen_carried hsr hop
    case agreed_scaling_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .agreed_scaling_sync
      exact fun hft0 hns => by rw [hinc'_proto]; exact hrm.agreed_scaling_sync hft0 hns
    case agreed_sack_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .agreed_sack_sync
      exact fun hft0 hns htw => by rw [hinc'_proto]; exact hrm.agreed_sack_sync hft0 hns htw
    case repair_sack_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .repair_sack_sync
      exact hrm.repair_sack_sync
    case agreed_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .agreed_sync
      exact fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.agreed_sync hft0 hns
        exact ⟨Nat.le_trans hsm a1, a2, a3, a4, a5, a6⟩
    case ts_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .ts_sync
      exact fun hft0 hon => by rw [hinc'_proto]; exact hrm.ts_sync hft0 hon
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .cong_sync
      exact fun hft0 hest => by
        rw [hinc'_proto] at hest
        obtain ⟨hcm_eq, hcwnd_eq⟩ := hcm_est hest
        have previous := hrm.cong_sync hft0 hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
        have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie]
          c14 hinc'_ent rfl (Nat.le_refl _) (by rw [hcwnd_eq]) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
          (fun j x m hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
          (fun j t' cv' pc' hj => by
            match j with
            | 0 => simp at hj
            | _ + 1 => simp at hj)
        refine ⟨by dsimp only [row']; rw [hcm_eq, hcwnd_eq, hinc'_ent, congestionNow_snoc_icmp]; exact c1,
          hsm_cm c2,
          Nat.le_trans hcm c3,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c4,
          by rw [hinc'_ent, dupAcks_snoc_icmp]; exact c5,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c6,
          by rw [hinc'_ent, inRecovery_snoc_icmp, lossEpisode_snoc_icmp]; exact c7,
          fun ep hep => by
            rw [hinc'_ent, lossEpisode_snoc_icmp] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hinc'_ent]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie])
              (fun e he s n h => by subst h; simp at he)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
          by rw [hinc'_ent, rtoRecoveryPoint_snoc_icmp]; exact c9,
          by rw [hinc'_proto]; exact c10,
          by rw [hinc'_proto]; exact c11,
          by rw [hinc'_ent, lossEpisode_snoc_icmp]; exact c12,
          fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        rw [hinc'_ent] at hi0 hget hss hstay ⊢
        have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
        rw [getElem?_snoc_lt hi0_lt] at hget
        rw [take_snoc_le _ _ (by omega)] at hss
        have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
        dsimp only [inc', row'] at hres ⊢
        refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
        · apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
        · rw [maxSmss_snoc_icmp (entries inc.log) t ie i0 hi0_lt]
          refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
          apply sum_range_snoc (entries inc.log) (.icmp t ie) i0 hi0_lt
          · simp [List.getElem?_append_right (Nat.le_refl _)]
          · intro k hk; rw [getElem?_snoc_lt hk, take_snoc_le _ _ (by omega)]
    case cubic_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .cubic_sync
      exact fun four notTimeWait active => by
        have prior := hrm.cubic_sync four notTimeWait active
        have cwnd : row'.congestion.cwnd = row.congestion.cwnd := (hcm_est prior.1).2
        rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent, cwnd, cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
          (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
        exact prior
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .ecn_sync
      exact fun hft0 => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, window, bound⟩ := hrm.ecn_sync hft0
        refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
          by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
          by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
          by rw [hinc'_ent, reducedThisWindow_snoc_icmp]; exact e7,
          ?_, reductionWindow_keep ⟨window, bound⟩ ?_ ?_ ?_ rfl rfl rfl rfl id rfl⟩
        · intro hntw
          dsimp only
          intro i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt
          rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
          have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hi0 (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hi0
          rw [take_snoc_le _ _ (by omega)] at hmay hnr hc0
          rw [rtoAtReaction_snoc_icmp _ _ _ _ _ hi0_lt]
          exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
            (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_snoc_lt hj]))
        · rw [hinc'_ent]; exact lastReductionOffset_snoc_icmp _ _ _ _
        · rw [hinc'_ent]; exact sentNew_snoc_icmp _ _ _ _
        · rw [hinc'_proto]
    case receive_mss_ok =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .receive_mss_ok
      exact hrm.receive_mss_ok
    case device_mss_sync =>
      exact TcpLayerTopFrame.device_mss_sync_frame hrm.device_mss_sync id hsm rfl rfl
    case smss_le_send_mss =>
      intro _
      rw [← hred_eq]
      exact TcpLayerTopHandshakeIcmpSpecs.path_mtu_smss_le_send_mss _ _ _ _ hpmtu_run
        (hrm.smss_le_send_mss hft)
    case ecn_setup_syn_ack =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .ecn_setup_syn_ack
      exact fun hft0 hecn huna => by rw [hinc'_proto]; exact hrm.ecn_setup_syn_ack hft0 hecn huna
    case ack_allowance_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .ack_allowance_sync
      exact fun hft0 hns => by
        rw [hinc'_proto]
        obtain ⟨h1, h2, h3⟩ := hrm.ack_allowance_sync hft0 hns
        refine ⟨h1, h2, fun ho => ?_⟩
        rcases h3 ho with h | h | hopen
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ?_)
          unfold OfferOpens at hopen ⊢
          exact wndOf_scaled_step_mono (min_le_min (le_refl _) hsm) hopen
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .karn_sync
      exact fun hft0 => by
        obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
        rw [hinc'_ent]
        refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hss honce y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
          exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_snoc_lt hi0], hs_at,
            by rwa [take_snoc_le _ _ (by omega)],
            (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0 s0).mpr honce, hocc⟩
        · have hi0_lt : i0 < (entries inc.log).length :=
            lt_of_getElem?_snoc_ne hget (by intro h0; cases h0)
          rw [getElem?_snoc_lt hi0_lt] at hget
          rw [take_snoc_le _ _ (by omega)] at hss
          have honce' := (sentOnce_snoc_icmp inc.agreed (entries inc.log) t ie hi0_lt s0).mp honce
          rcases k2 hoff hnf i0 s0 n0 hi0_lt hget hss honce' y hy1 hy2 hocc with
            ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
          · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt]⟩
          · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_snoc_lt hklt], ?_⟩
            cases ek with
            | lossDetected _ _ | timerExpired _ => exact hm
            | sent z m =>
              rw [take_snoc_le _ _ (by omega)]; exact hm
            | _ => exact hm
    case crossing_offers =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .crossing_offers
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.crossing_offers
    case syn_unacked_syn_acks =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .syn_unacked_syn_acks
      exact fun hft0 hu0 hns0 => by rw [hinc'_proto]; exact hrm.syn_unacked_syn_acks hft0 hu0 hns0
    case syn_ack_ts_stamps =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .syn_ack_ts_stamps
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc'_proto]; exact hrm.syn_ack_ts_stamps
    case syn_ack_ts_offer =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .syn_ack_ts_offer
      exact syn_ack_ts_offer_of_append hrm rfl rfl rfl rfl (by rw [hinc'_proto]) (by rw [hinc'_proto]) ⟨_, hinc'_ent⟩
    case invalid_ack_sync =>
      change TcpLayerTopFrame.Fld.holds deviceMtu _ _ _ _ row' inc' .invalid_ack_sync
      exact fun hft0 rb k => by rw [hinc'_proto]; exact hrm.invalid_ack_sync hft0 rb k
  have hsub_ne : ∀ n, n ≠ nm → subLog n (toHostLog (l ++ es)) = subLog n (toHostLog l) := fun n hne => by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl =>
        let ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        ⟨a1, a2, a3, by rw [haw_eq] at a4; exact a4, a5, by rw [hsub_ne n hne] at a6; exact a6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [haw_eq] at h'; exact h'
      syn_recv_listen_carried := fun received passive => by
        have carried := hm.syn_recv_listen_carried received passive
        rw [haw_eq] at carried
        exact carried }
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hClk.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hf_clk]; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hf_clk, heff]; exact hClk.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hf_clk, hlat_eq, ht_eq_eff]
      case host_time_le =>
        intro e0 he0 ta hta
        rw [hf_clk]
        rw [hthl, List.mem_append, List.mem_singleton] at he0
        rcases he0 with hm | rfl
        · exact Nat.le_trans (hClk.host_time_le e0 hm ta hta) hclk_le
        · simp only [x1, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; rw [← hta, ht_eq_eff]
      case row_now_le =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact Nat.le_trans (hClk.row_now_le at_ row hslot) hclk_le
        · exact Nat.le_trans (hClk.row_now_le j rj hsj) hclk_le
      case row_ecn_hold_clock =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst rj
          exact (hClk.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl hclk_le
        · exact (hClk.row_ecn_hold_clock j rj previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hsj
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hsj with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst rj
          exact (hClk.row_fresh_isn at_ row hslot).of_frame id rfl rfl rfl rfl rfl hclk_le
        · exact (hClk.row_fresh_isn j rj previous).clock_mono hclk_le
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        rw [HostOwedMatch, howed_eq]
        obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hQ.owed_match
        refine ⟨ost, h1, by rw [hf_ol]; exact h2,
          fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
          by_cases hja : j = at_
          · subst j; obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
            rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
            exact ⟨at_, row', ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrst, hm⟩
          · exact ⟨j, rj, ends0, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst, hm⟩
        · intro j rj ends0 sq tos hop tsp tsv tse hsj hrst
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact h6 at_ row ends0 sq tos hop tsp tsv tse hslot hrst
          · exact h6 j rj ends0 sq tos hop tsp tsv tse hsj hrst
      deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.deferred_rows_sync ⟨at_, row, hslot, hst, hcd⟩
        · exact hQ.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
      deferred_row_logged := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact List.mem_append_left _ (hQ.deferred_row_logged at_ row hslot hne hcd)
        · exact List.mem_append_left _ (hQ.deferred_row_logged j rj hsj hne hcd)
      deferred_tw_live := fun j rj hsj hne hcd => by
        rw [hf_da]
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · deferred_tw (hQ.deferred_tw_live at_ row hslot hne hcd)
        · deferred_tw (hQ.deferred_tw_live j rj hsj hne hcd)
      deferred_owed_imp := fun hne => by rw [hf_ol]; exact hQ.deferred_owed_imp (by rwa [← hf_dm])
      deferred_mask_bits := by rw [hf_dm]; exact hQ.deferred_mask_bits
      deferred_at_far := fun hz => by rw [hf_da]; exact hQ.deferred_at_far (by rwa [← hf_dm])
      reports_owed_sound := fun hf j rj hsj => by
        have hf0 := hrep_owed_imp hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.reports_owed_sound hf0 at_ row hslot
        · exact hQ.reports_owed_sound hf0 j rj hsj
      advice_owed_sound := fun hf j rj hsj => by
        rw [hf_ao] at hf
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hQ.advice_owed_sound hf at_ row hslot
        · exact hQ.advice_owed_sound hf j rj hsj
      pending_reports_match := by
        rw [hrep_eq]
        refine ⟨prs, hprs_eq, hprs_nd, ?_, ?_⟩
        · intro j rj hsj
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hprs_pend at_ row hslot
          · exact hprs_pend j rj hsj
        · intro n r0; rw [hprs_mem n r0]; constructor
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            by_cases hja : j = at_
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hid, hrp⟩
            · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
          · rintro ⟨j, rj, hsj, hid, hrp⟩
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨at_, row, hslot, hid, hrp⟩
            · exact ⟨j, rj, hsj, hid, hrp⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es t at_ row row' init inc inc' :=
    { slot := hslot
      at_row := by
        obtain ⟨_, _, _, selected⟩ := (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩)
        exact selected
      count := hcnt_eq
      other := fun j different => by rw [hrow_eq j, ite_eq_right different]
      generation_eq := rfl
      host_generation := hs'_gen
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm]
      cs'_other := fun n different => by simp [cs', nm, different]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm
      quiet := by
        intro event member
        simp only [es, ev1, toHostLog, List.mem_singleton] at member
        subst event
        exact ⟨x1, rfl, rfl, rfl⟩
      clk_le := by rw [hf_clk]; exact hclk_le
      reports_owed := hrep_owed_true }
  have changed : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es) at_ row' inc' :=
    { (hrows.rows at_ row hslot).of_reads rfl with
      reopen_no_syn_data := fun y m carried => hrows.reopen_no_syn_data nm hrm.in_names inc hinc_mem y m carried
      listen_start_clean := fun next => (TcpLayerTopFrameHostRows.nextStart_ne_listen inc' hrm'.not_ended next).elim
      all_syns_ws := by
        rw [hinc'_proto]
        exact hrows.all_syns_ws nm hrm.in_names inc hinc_mem
      slot_wf := by
        refine { hwf_i with
          closed := fun closed => absurd closed hne_cl
          listener := fun listens => by rw [listens] at hft; exact False.elim hft
          connected := fun _ => ?_ }
        exact { hf_i with
          congestion_wf :=
            ⟨Nat.le_trans hcm hf_i.congestion_wf.1, hf_i.congestion_wf.2.1,
              hf_i.congestion_wf.2.2⟩
          matched := ⟨inc', TcpLayerTopFrameHost.getLast_at step, hrm', hgen_pos⟩ }
      closed_inc_ended := fun noOwner =>
        (noOwner ⟨at_, row', TcpLayerTopFrameHost.slot_at step, hne_cl, rfl, hrm'⟩).elim
      reopen_saved_sync := fun _ marked => by
        obtain ⟨state, opened, seat⟩ :=
          hrows.reopen_saved_sync at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ marked
        exact ⟨state, opened, by reopen_seat seat⟩ }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after step hreads hrows hreads' hClk' changed
    (TcpLayerTopFrameHost.changedPairs_of_same step hrows rfl rfl) hne_cl (fun _ => rfl)
    (by
      intro n tag date member closes
      simp only [es, ev1, toHostLog, List.mem_singleton, HostEv.conn.injEq] at member
      obtain ⟨_, rfl⟩ := member
      simp [x1] at closes)
  have hNb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.rto_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact hnb.persist_floor at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne
        · exact hnb.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact (hnb.persist_at_una at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono
            (by rw [hf_clk]; exact hclk_le)
        · exact (hnb.persist_at_una j rj c0 ha0).clock_mono (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto]; exact hnb.time_wait_exact at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ htw
        · exact hnb.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hntw => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.time_wait_only at_ row hslot hntw
        · exact hnb.time_wait_only j rj hsj hntw
      user_timeout_valid := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.user_timeout_valid at_ row hslot hne
        · exact hnb.user_timeout_valid j rj hsj hne
      idle_positive_and_eligible := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hne
        · exact hnb.idle_positive_and_eligible j rj hsj hne
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact j rj hsj
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor j rj hsj
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq j rj hsj }
  have hDue' : DueInv deviceMtu mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hne
          exact owedHeld_frame
            (hdue.owed_conn_replies at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne)
            (fun ready => ready.imp how id)
            (by rw [hf_clk]; exact hclk_le) (by rw [hinc'_proto])
            rfl rfl rfl rfl rfl rfl rfl rfl
        · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
            (by rw [hf_clk]; exact hclk_le)
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · dsimp only [row']
          exact (hdue.active_open_syn_due at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hss hnx).imp
            (fun ready => ready.imp how id)
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
        · exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun arm => ⟨arm.1, arm.2.imp id (fun far => far.trans (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hidx hna hno
          obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed at_ row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with ⟨ha1, ho1⟩ | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl ⟨ha1, how ho1⟩
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
        · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hf_clk]; omega)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha heo => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at heo
          obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed at_ row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
          dsimp only [row']
          exact ⟨hlt, hdisj.imp (fun h1 => h1.imp how id) (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
          exact ⟨hlt, hdisj.imp id (fun h2 => h2.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · have h0 := hdue.unacked_retransmit_armed at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hlt
          dsimp only [row']
          exact h0.imp id (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
        · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
            (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
      zwp_armed := fun j rj c0 b ha hpw hlen => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hdue.zwp_armed at_ row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw hlen
          dsimp only [row']
          exact ⟨fun heq => (h1 heq).imp (fun h => h.imp how id) (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp (fun h => h.imp how id) (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
        · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
          exact ⟨fun heq => (h1 heq).imp id (fun h => h.imp id (fun arm =>
                    arm.imp id (fun hfar => hfar.clock_mono hclk_le))),
                 fun hlt => (h2 hlt).imp id (fun h => h.imp id (fun hfar => hfar.clock_mono hclk_le))⟩
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq with (ho | hcd) | d2 | d3 | d4
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (d4.trans (Nat.add_le_add_right hclk_le _))))
        · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
      fin_queued_ready := fun j rj c0 ha hq huna hbuf hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.fin_queued_ready at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hq huna hbuf hfree with ho | hc
          · exact Or.inl (how ho)
          · exact Or.inr hc
        · exact hdue.fin_queued_ready j rj c0 ha0 hq huna hbuf hfree
      unsent_progress := fun j rj c0 ha hft0 hns hlen huna => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · rcases hdue.unsent_progress at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hft0 hns hlen huna with (ho | hcd) | d2 | d3
          · exact Or.inl (Or.inl (how ho))
          · exact Or.inl (Or.inr hcd)
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.trans (Nat.add_le_add_right hclk_le _)))
        · rcases hdue.unsent_progress j rj c0 ha0 hft0 hns hlen huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (by omega))
      pending_reset_tracked := fun j rj hsj hnr => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact how (hdue.pending_reset_tracked at_ row hslot hnr)
        · exact hdue.pending_reset_tracked j rj hsj hnr
      pending_report_pullable := fun j rj c0 ha hnp => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact absurd (show NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
              inc'.start.isReopened (inc'.own.any Ev.isRebuilt) by rw [hinc'_ent]; exact (by exact_flag hno')) hnp
        · obtain ⟨hp1, hp2⟩ := hdue.pending_report_pullable j rj c0 ha0 hnp
          exact ⟨hp1, hrep_owed_true hp2⟩ }
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs) :=
    { kept := hKept', clock_inv := hClk', host_queue := hQ',
      witness := ⟨cs', hreads', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hthl]
        exact hNWC.append (NoWireClose.conn (by intro _ equal; cases equal))
      no_rtt_cleared := by
        rw [hthl]
        exact hNWC_nrc.append (NoRttClearLog.conn (by intro _ equal; cases equal))
      open_first := by
        rw [hthl]
        exact hOF.append (NoActiveOpen.conn (by intro _ _ _ _ impossible; cases impossible)) }
  have hAt : r.At t es := fun e0 he0 ta hta => by
    simp only [es, List.mem_singleton] at he0
    subst he0
    (simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev1, x1,
      CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta; exact hta.symm)
  have hOT : OnTime r l es t t := by
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      ackDeadlines_and_live_of_rel_recoverable hClk hreads hrows (by rw [ht_eq_eff]; exact hclk_le) hrec
    refine recoverable_of_rel_at hClk' hQ' hreads' hRows' (by rw [hf_clk, ht_eq_eff])
      ?_ ?_ ?_ hKept'.allowed.2.2.2.2.1 hKept'.allowed.2.2.2.2.2.2
    · intro n hn c0 hc0
      rw [hnames_iff] at hn
      by_cases hnn : n = nm
      · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hi | rfl
        · exact ackDeadlinesOkCalls_append_right (hack_l nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hi))
        · rw [hinc'_proto]; exact ackDeadlinesOkCalls_append_right (hack_l nm hn inc hinc_mem)
      · simp only [cs', hnn, ↓reduceIte] at hc0
        exact ackDeadlinesOkCalls_append_right (hack_l n hn c0 hc0)
    · intro n hn c0 hc0 hna'
      have hend := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
      rw [hnames_iff] at hn
      have hc0_old : c0 ∈ cs n := by
        by_cases hnn : n = nm
        · subst n; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hi | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hi
          · rw [hinc'_proto, hrm.not_ended] at hend; cases hend
        · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
      have hna_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
        rintro ⟨_, _, _, _, _, hm⟩; rw [hm.not_ended] at hend; cases hend
      exact finishedAckOkCalls_append_right (hfin_l n hn c0 hc0_old hna_old)
    · intro j rj c0 ha idx rx hidx hna
      rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
      · rw [hinc'_proto] at hidx hna
        rcases hlive_l at_ row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ idx rx hidx hna with
          ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, by rwa [hinc'_proto], htm.imp id ackDeferredBelow_append_right, by rwa [hinc'_proto]⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
      · rcases hlive_l j rj c0 ha0 idx rx hidx hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htm.imp id ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  have hStep : RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
    refine ⟨cs', hreads', hRows', hNb', hDue', fun hrec => ?_⟩
    intro j rj hsj
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · have old := hrec at_ row hslot
      rw [hcs_nm] at old
      simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte]
      have hpath'_inc' : RowPathCong deviceMtu row' inc' := by
        rw [← hred_eq]
        exact hpath_next inc' hinc'_proto
      have hrec_new : RowRecords deviceMtu (runsLaw laws) row' inc' :=
        rowRecords_of_pmtu_no_reduce t ie old.snoc_last hpath'_inc' rfl rfl hinc'_ent hsm_eq
          hwindow hcm hcm_pos
          (by have := hf_i.una_le_next; have := hf_i.next_le_max; omega) hcm_est
      have hmss : row'.agreed.send_mss = row.agreed.send_mss ∨ row.flight.retry_end = 0#u64 := by
        rw [hred_eq] at noRetry
        by_cases lower : smss < row.agreed.send_mss
        · right
          have unsynced : ¬ row.send.iss < row.send.una := fun synced => noRetry ⟨lower, synced⟩
          have zero : row.flight.retry_end.val = 0 := by
            by_contra armed
            have := hwf_i.flight.bounds.retry_after_syn armed
            exact unsynced this
          exact UScalar.eq_of_val_eq zero
        · left
          exact UScalar.eq_of_val_eq (Nat.le_antisymm hsm (Nat.le_of_not_lt lower))
      exact LastRecords.snoc hrec_new
        (TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet hinc'_ent rfl rfl rfl rfl rfl rfl rfl
          (old.orphan_deadline inc (by simp)))
        (old.retry.of_silent_one_idle rfl rfl rfl rfl hmss id rfl hinc'_ent rfl)
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte]
      exact hrec j rj hsj
  exact arriveOblRecords_of_done harr hRel' hStep hAt hOT

#print axioms arrive_icmp_path_mtu_no_reduce_records
end TcpLayerTopHandshakeArriveIcmpNoReduce
