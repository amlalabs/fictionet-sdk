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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.UnsentResetRel
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.Unsent.SentStatic
import TcpLayer.Lemmas.Timers.Row.Unsent.UnsentRel.UnsentOnTime
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

variable {cookieKey : Option TcpCookieKey}

section Section4B_UnsentRel

variable {cookieKey : Option TcpCookieKey}
open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
open TcpLayerTopFrameHostDue
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

variable {M Bf Rn Rw Ow : Type}

theorem unsent_row_rel_of_cond {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
    {tos : U8} {hop : Option U8} {f : Nr}
    (hRel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey s' cs (l ++ es))
    (hNB' : NotBeforeInv mem laws s' cs (l ++ es))
    (hDue' : DueInv mem laws s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hready : TcpLayerTopTimersBurstHost.PreparedRowReady
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hrq : send_of_with row.ends.network hd.len tos hop = ok hd.requested)
    (hout'_len : out'.length = hd.len.val)
    (hsent : output.Conn.sent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hslot' : SlotSome mem s'' at_ row')
    (hclk'' : s''.clock = TcpLayerStepClock.effNow s' now)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (hs_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (hs_ow : s''.owed = s'.owed) (hs_os : s''.owed_start = s'.owed_start)
    (hs_ol : s''.owed_len = s'.owed_len) (hs_dm : s''.deferred_mask = s'.deferred_mask)
    (hs_da : s''.deferred_at = s'.deferred_at) (hs_ro : s''.reports_owed = s'.reports_owed)
    (hs_ao : s''.advice_owed = s'.advice_owed)
    (hs_turn : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val)
    (hs_key : s''.key = s'.key)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hcond : UnsentSentCond mem laws config key cookieKey s' s'' cs init l es now at_ row row' inc out' seg tos hop f)
    (hs'_gen : s''.generation = s'.generation := by first | rfl | assumption)
    (hs_ck : s''.cookies = s'.cookies := by first | rfl | assumption)
    (hs_am : s''.cookie_ack_mtu = s'.cookie_ack_mtu := by first | rfl | assumption) :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
    TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) := by
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
  let x_tag : TcpProtoSpec.HostForm.Tagged Msg := ⟨some inc.pair, none, .entry (.sent hcond.tx hcond.more)⟩
  let inc2 : Inc Msg := Inc.appendOwn inc [.entry (.sent hcond.tx hcond.more)]
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hstatic := sent_static_frame _ _ _ _ row after s'.built (TcpLayerStepClock.effNow s' now) hsent
  have hrow'_gen : row'.generation = row.generation := by rw [hrow'_eq]; exact hstatic.1
  have hrow'_ends : row'.incarnation.ends = row.incarnation.ends := by rw [hrow'_eq]; exact hstatic.2.1
  have hrow'_reports : row'.reports = row.reports := by rw [hrow'_eq]; exact hstatic.2.2.2.1
  have hrow'_reset : row'.reset = row.reset := by rw [hrow'_eq]; exact hstatic.2.2.2.2.1
  have hrow'_now : row'.now = row.now := by rw [hrow'_eq]; exact hstatic.2.2.2.2.2.1
  have hrow'_neg : row'.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.1
  have hrow'_cm : (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.1
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hrow'_cl : row'.incarnation.state = .Closed ↔ row.incarnation.state = .Closed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.2.1
  have hci' := hRel'.clock_inv
  have hq' := hRel'.host_queue
  have hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val := by
    rw [TcpLayerStepClock.effNow_val]; exact le_max_right _ _
  have hclk_eq_form : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now =
      (TcpLayerStepClock.effNow s' now).val := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci']
  have heff_val : (TcpLayerStepClock.effNow s' now).val = max (callTime now) s'.clock.val :=
    TcpLayerStepClock.effNow_val s' now
  have hnd : NonDecreasing (l ++ es ++ [ev]) :=
    nonDecreasing_append_singleton hci'.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci' e he ta hta) hclk_le)
      (by simp only [ev, CallsEv.time, hcond.t_eq])
  have hinc_entries : TcpProtoSpec.entries inc2.log = TcpProtoSpec.entries inc.log ++ [.sent hcond.tx hcond.more] := by
    change TcpProtoSpec.entries (inc.carried ++ (inc.own ++ [Ev.entry (.sent hcond.tx hcond.more)])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append]
    rfl
  have hinc_proto : inc2.proto = inc.proto ++ [.sent hcond.tx] := by
    change TcpProtoSpec.proj (TcpProtoSpec.entries inc2.log) = _
    rw [hinc_entries, TcpProtoSpec.proj, List.filterMap_append]
    rfl
  have hnet_ex : ∃ net, TcpProtoSpec.HostForm.network inc.pair = some net := by
    obtain ⟨hrecs, -⟩ := hreads'
    obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := hrecs nm hmatch0.in_names
    obtain ⟨net, hnet, _⟩ := hok inc (by rw [hcs_nm]; simp)
    exact ⟨net, hnet⟩
  obtain ⟨net, hnet⟩ := hnet_ex
  have hinc_ok_old : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
      (hostHandedOff (toHostLog (l ++ es)) cs nm inc) := by
    obtain ⟨hrecs, -⟩ := hreads'
    exact (hrecs nm hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
  obtain ⟨net0, hnet0, hown0, hendp0⟩ := hinc_ok_old
  rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0
  have hno0 := hmatch0.no_pending_obl
  have hvalid0 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
    hendp0.2.2.2.2.1
  have hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
      y = (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
    intro y hy
    have hpair_eq := hmatch0.pair_eq hready.live
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hreads' hmatch0.in_names
      inc (by rw [hcs_nm]; simp)
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    have hports_tx : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
        (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
      have hpe : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
          (UInt16.ofNat row.ends.local_port.val, UInt16.ofNat row.ends.remote_port.val) := by
        rw [← hpair_eq]; rfl
      rw [hpe, hcond.ports_eq.1, hcond.ports_eq.2]
    cases en with
    | sent s0 n0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.1 s0 n0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | received r0 m0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.2 r0 m0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | wire w =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      have hsh := hendp0.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [TcpProtoSpec.Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [TcpProtoSpec.Entry.event?] at hev
  have ht_proto : ∀ ev0 ∈ inc.proto, ev0.time ≤ hcond.tx.t := by
    intro ev0 hev0
    have h1 := TcpProtoSpec.HostCalls.Uniq.proto_event_time_le hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names (by rw [hcs_nm]; simp) hev0
    rw [hcond.t_eq]; exact h1
  have ht_entries : ∀ y ∈ TcpProtoSpec.entries inc.log, y.time ≤ hcond.tx.t := by
    intro y hy
    have h1 := TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names inc (by rw [hcs_nm]; simp) y hy
    rw [hcond.t_eq]; exact h1
  have hv_extra := hcond.valid_extra net hnet
  have hvalid2 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      inc2.agreed inc2.proto := by
    rw [hinc_proto]
    exact TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent (tcpLocalConfigOf config.receive_bytes)
      key net 0 inc.agreed inc.proto hcond.tx hvalid0 hports0 hv_extra.1 ht_proto
      hv_extra.2.1 hv_extra.2.2.1 hv_extra.2.2.2.1 hv_extra.2.2.2.2.1
      hmatch0.not_ended hmatch0.not_pending_abort hv_extra.2.2.2.2.2.1 hv_extra.2.2.2.2.2.2
      (hcond.send_ok net hnet)
  have hvalid_entries : TcpProtoSpec.ValidTraceUntimed
      (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [.sent hcond.tx hcond.more])) := by
    rw [← hinc_entries]
    exact hvalid2
  have hendp2 : TcpProtoSpec.EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig inc2.agreed (TcpProtoSpec.entries inc2.log) inc2.start.isReopened
        (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
        (hostHandedOff (toHostLog (l ++ es)) cs nm inc) (inc.own.any Ev.isRebuilt) ∧
      TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc2.agreed
        (TcpProtoSpec.entries inc2.log) inc2.start.isReopened (inc.own.any Ev.isRebuilt) := by as_aux_lemma =>
    have hag : inc2.agreed = inc.agreed := rfl
    have hstart : inc2.start = inc.start := rfl
    rw [hinc_entries, hag, hstart]
    exact unsent_sent_endpoint (tcpLocalConfigOf config.receive_bytes) key net inc hcond.tx hcond.more
      hendp0 hno0 ht_entries hcond.no_rst hmatch0.not_ended hmatch0.no_abort_call
      hvalid_entries (hcond.sent_obl net hnet) hcond.timestamp_ok
      (by
        have read := hreads'.1 nm hmatch0.in_names
        rw [hcs_nm] at read
        exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hmatch0 hready.live read
          (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_entries)
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
      (hostHandedOff (toHostLog (l ++ es)) cs nm inc) := by
    refine ⟨net, hnet, fun e he => ?_,
      hendp2.1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩
    simp only [inc2, Inc.appendOwn, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hown0 e he
    · trivial
  have htag2 : TcpProtoSpec.HostForm.TagOk inc.pair x_tag := by
    refine ⟨fun q hq => by simp [x_tag] at hq; exact hq.symm, fun _ => rfl, ⟨?_, ?_⟩⟩
    · intro lp rp la he0
      simp only [x_tag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he0
      obtain ⟨rfl, rfl, rfl⟩ := he0
      have hpair_eq := hmatch0.pair_eq hready.live
      have hnet_loc : net.localAddress = inc.pair.localSocket.address := by
        unfold TcpProtoSpec.HostForm.network at hnet
        cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
          simp [h1, h2] at hnet
        all_goals (cases hnet; rfl)
      refine ⟨?_, ?_, ?_⟩
      · rw [hcond.ports_eq.1, ← hpair_eq]; rfl
      · rw [hcond.ports_eq.2, ← hpair_eq]; rfl
      · rw [(hcond.sent_obl net hnet).open_local_addr, hnet_loc]
    · simp [x_tag, Ev.openCall, OpensOk]
  have hev_log : toHostLog [ev] = [.conn nm x_tag] := rfl
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) nm row' inc2 := by
    obtain ⟨inc_w, hgl_w, hm_w, _⟩ :=
      (hcond.changed_rows.slot_wf.connected (hrow'_ft.mpr hready.live)).matched
    have hrec_id : slotRecordId at_ row' = nm := by unfold slotRecordId; rw [hrow'_gen]; rfl
    rw [hrec_id] at hgl_w hm_w
    have hinc_eq : inc_w = inc2 := by
      have : (cs' nm).getLast? = some inc2 := by simp [cs']
      rw [this] at hgl_w; exact (Option.some.inj hgl_w).symm
    exact hinc_eq ▸ hm_w
  have finalCore : TcpLayerTopTimersRowEmit.SentCorePreserved row row' := by
    rw [hrow'_eq]
    exact hcore.trans { TcpLayerTopTimersRowEmit.SentCorePreserved.refl after with }
  have updated : cs' nm = init ++ [inc2] := by simp [cs']
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog [ev] →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    rw [hev_log]
    intro n x u member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    intro bad
    cases bad
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs_nm]
      have ht := congrArg List.length (hreads'.1 nm hmatch0.in_names).ownEvents
      rw [hcs_nm] at ht
      have tot : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using ht
      apply TcpLayerTopTimersTickReads.current_key_extendMany inc [x_tag.ev] init
      rw [← tot]
      exact TcpLayerTopRecoverable.subLog_take_length_le nm _ i
    · simp [cs', named]
  have contextual : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es) ++ toHostLog [ev]) cs' nm inc2)
      (hostHandedOff (toHostLog (l ++ es) ++ toHostLog [ev]) cs' nm inc2) := by
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := [x_tag.ev]) hcs_nm updated
      (hreads'.1 nm hmatch0.in_names) rfl rfl rfl rfl rfl (by simp [x_tag, entries])
      hRows'.handOffs_complete ?_ currentFrame hok2
    intro j donor x time y outside atIndex closes next
    rw [List.getElem?_append_right outside] at atIndex
    exact (ordinary donor x time (List.mem_of_getElem? atIndex) closes).elim
  have liveBefore : row.state ≠ .Closed := by
    intro closed
    have h : HasFourTuple row.state := hready.live
    rw [closed] at h
    exact h
  have issChange : TcpLayerTopRecoverable.HandoffIssChange (toHostLog (l ++ es)) cs nm inc inc2 := by
    intro i donor x time previous previousLog y close closed before paired selected iss after different
    have oldMissing : (sndState inc.agreed inc.proto).iss = none := by
      cases oldIssued : (sndState inc.agreed inc.proto).iss with
      | none => rfl
      | some oldIss =>
        exfalso
        have stable (more : List Event) : (sndState inc.agreed (inc.proto ++ more)).iss = some oldIss := by
          induction more using List.reverseRecOn with
          | nil => simpa using oldIssued
          | append_singleton rest event ih =>
            rw [← List.append_assoc]
            exact TcpProtoSpec.SendStream.iss_stays _ _ ih
        rw [show inc2.agreed = inc.agreed from rfl, hinc_proto, stable [.sent hcond.tx]] at after
        exact different (oldIssued.trans after)
    have active : ActiveRowInc mem laws s' cs (l ++ es) at_ row inc :=
      ⟨hslot, liveBefore, by rw [hcs_nm]; simp, hmatch0⟩
    obtain ⟨oldDonor, oldLog, donorRead, fromTw, floorEq⟩ :=
      hRows'.handoff_isn_floor i donor x time at_ row inc y active close closed
        (List.getElem?_eq_some_iff.mp paired).1 paired selected oldMissing
    rw [before] at donorRead
    obtain ⟨rfl, rfl⟩ := Option.some.inj donorRead
    obtain ⟨state, _, seat⟩ := hRows'.reopen_saved_sync at_ row inc active fromTw
    have above : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      rcases seat with ⟨due, max⟩ | lt
      · exact (hready.syn_seated ⟨due, Or.inr state, max⟩).elim
      · exact lt
    have newFour := finalCore.hasFourTuple_iff.mpr hready.live
    have bounds := hcond.changed_rows.slot_wf.connected newFour
    have outstanding : row'.send.iss.val < row'.send.max.val := by
      by_contra! no
      have equal : row'.send.max.val = row'.send.iss.val := by
        have a := bounds.iss_le_una
        have b := bounds.una_le_next
        have c := bounds.next_le_max
        omega
      have nil := (hmatch2_ex.unsent_syn_no_syns newFour equal).1
      have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc2.agreed) _ nil
      rw [after] at none; cases none
    have newIss := (hmatch2_ex.snd_sync newFour outstanding).1
    rw [after, show row'.send.iss = row.send.iss from finalCore.send_iss_eq] at newIss
    unfold ReopenIsnOk
    rw [← floorEq, Option.some.inj newIss]
    exact above
  have hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, hev_log]
    refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hreads' nm x_tag init inc
      hmatch0.in_names hcs_nm ?_ hcond.reopen_ok htag2 hRows'.handOffs_complete
      (fun _ impossible => by cases impossible) issChange (by rw [← hev_log]; exact contextual) trivial
      (fun _ _ h => by cases h)
      (fun a ha ta tb hta htb => by
        simp only [x_tag, Ev.time, Entry.time, Option.some.injEq] at htb
        rw [← htb, hcond.t_eq]
        exact le_trans (hci'.host_time_le a ha ta hta) hclk_le)
      ?_ (fun _ _ _ _ _ h => by cases h)
    · intro hend
      rw [show ({ inc with own := inc.own ++ [x_tag.ev] } : Inc Msg) = inc2 from rfl] at hend
      exact absurd hend (by rw [hmatch2_ex.not_ended]; decide)
    · intro nm' p hne_nm hp
      have hfl := (hreads'.1 nm hmatch0.in_names).2.2.2.2.2.1
      rw [hcs_nm] at hfl
      have hlen_sub : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        have h1 := congrArg List.length hfl
        rw [List.length_map] at h1
        rw [h1]; simp [TcpLayerTopRecoverable.total]
      have hcur2 := TcpLayerTopRecoverable.current_last inc2 init
      have hlen2 : TcpLayerTopRecoverable.total init + inc2.own.length =
          (subLog nm (toHostLog (l ++ es))).length + 1 := by
        simp only [inc2, Inc.appendOwn, List.length_append, List.length_singleton]
        omega
      rw [hlen2] at hcur2
      have hp_eq : p = inc.pair := by
        rw [show ({ inc with own := inc.own ++ [x_tag.ev] } : Inc Msg) = inc2 from rfl] at hp
        unfold TcpProtoSpec.HostForm.stateOf at hp
        rw [hcur2] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · split at hp
          · split at hp
            · split at hp <;> cases hp
            · split at hp
              · simp only [List.mem_singleton] at hp; exact hp
              · cases hp
          · simp only [List.mem_singleton] at hp; exact hp
      subst hp_eq
      have hcur1 := TcpLayerTopRecoverable.current_last inc init
      rw [← hlen_sub] at hcur1
      have hmem_old : inc.pair ∈ (TcpProtoSpec.HostForm.recordAt cs (toHostLog (l ++ es)) nm).tcbs := by
        unfold TcpProtoSpec.HostForm.recordAt TcpProtoSpec.HostForm.stateOf
        rw [hcs_nm, hcur1]
        dsimp only
        have hend0 := hmatch0.not_ended
        change TcpProtoSpec.ended (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = false at hend0
        rw [hend0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = .start
        · rw [hph]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hft0 := hready.live
          have hss : row.state = .SynSent := by
            have hpeq := hmatch0.phase_eq
            change TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = rowPhase row at hpeq
            rw [hph] at hpeq
            cases hrs : row.state <;> simp [rowPhase, hrs, HasFourTuple] at hpeq hft0
            · rfl
          have hlive0 := hmatch0.live_sync hft0
          have hnlis : TcpProtoSpec.HostForm.listens (inc.carried ++ inc.own) = false := hlive0.2 hss
          have hact0 : TcpProtoSpec.HostForm.activeOpen (inc.carried ++ inc.own) = true := by
            change TcpProtoSpec.HostForm.activeOpen inc.log = true
            have hcl := hlive0.1
            have hc_ph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries inc.log)) = .start := hph
            simp only [TcpProtoSpec.connectionLive, hc_ph, bne_self_eq_false, Bool.and_false, Bool.or_false] at hcl
            have hany : (TcpProtoSpec.entries inc.log).any TcpProtoSpec.Entry.openCall = true :=
              (Bool.and_eq_true _ _ |>.mp hcl).1
            have hnl : TcpProtoSpec.HostForm.listens inc.log = false := hnlis
            unfold TcpProtoSpec.HostForm.activeOpen
            unfold TcpProtoSpec.HostForm.listens at hnl
            generalize TcpProtoSpec.entries inc.log = tr at hany hnl ⊢
            unfold TcpProtoSpec.lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user t c =>
                cases c with
                | openActive la rb rt => rfl
                | openPassive la => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hnlis, hact0]
          simp
        · have hbeq : (TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) == .start) = false :=
            beq_false_of_ne hph
          rw [hbeq]
          simp
      have huniq_old := hreads'.2.2.2.1 (toHostLog (l ++ es)).length nm nm' inc.pair (Ne.symm hne_nm)
      rw [List.take_length] at huniq_old
      exact huniq_old hmem_old
  have hci2 : ClockInv mem laws config.receive_bytes key cookieKey s'' (l ++ es ++ [ev]) := by as_aux_lemma =>
    have hclock_eq2 : s''.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l ++ es ++ [ev]) := by
      have hlat : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l ++ es ++ [ev]) =
          (TcpLayerStepClock.effNow s' now).val := by
        rw [TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ hcond.tx.t (by simp [tcpHostForm, TcpProtoSpec.HostCalls.form, ev, CallsEv.time]),
          hcond.t_eq, ← hci'.clock_eq]
        exact Nat.max_eq_right hclk_le
      rw [hclk'', hlat]
    refine hci'.frame [.log, .clock, .turn, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hclk'']; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hclk'']; exact TcpLayerStepClock.effNow_lt_far s' now hci'.clock_lt_far
      case non_decreasing => exact hnd
      case clock_eq => exact hclock_eq2
      case turn_bound => exact hs_turn
      case host_time_le =>
        intro e he ta hta
        rw [toHostLog_append, hev_log, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact le_trans (hci'.host_time_le e he ta hta) (by rw [hclk'']; exact hclk_le)
        · simp only [x_tag, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta, hcond.t_eq, hclk'']
      case row_now_le =>
        intro j rj hsj
        by_cases hje : j = at_
        · subst j
          obtain ⟨_, _, _, hsj_row⟩ := hsj
          obtain ⟨_, _, _, hslot'_row⟩ := hslot'
          rw [hslot'_row] at hsj_row
          obtain rfl := Option.some.inj (ok_inj hsj_row)
          rw [hrow'_now, hclk'']
          exact le_trans (hci'.row_now_le at_ row hslot) hclk_le
        · have hsj' : SlotSome mem s' j rj := by
            obtain ⟨c, hc, hb, hr⟩ := hsj
            exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
          rw [hclk'']
          exact le_trans (hci'.row_now_le j rj hsj') hclk_le
      case row_ecn_hold_clock =>
        rw [hclk'']
        exact unsent_row_hold_clocks hslot hslot' hready.live hready.rto_ge hRows' hci'
          hsent hcore hrow'_eq hs_cnt hs_other hclk_le
      case row_fresh_isn =>
        rw [hclk'']
        exact unsent_row_fresh_isn hslot hslot' hready.live hready.rto_ge hRows' hci'
          hsent hcore hrow'_eq hs_cnt hs_other hclk_le
  have hslot_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hslot'_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ = ok (some row') := by
    obtain ⟨_, _, _, hr⟩ := hslot'; exact hr
  have hslot_step : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] hcond.tx.t at_ row row' init inc inc2 := by
    refine ⟨hslot, hslot'_row, hs_cnt, hs_other, hrow'_gen, hs'_gen, hcs_nm, by simp [cs', nm],
      fun n hn => by simp [cs', show n ≠ nm from hn], rfl, rfl, rfl, rfl,
      hmatch0, ?_, by rw [hclk'']; exact hclk_le, fun h => by rw [hs_ro]; exact h⟩
    · intro h0 hmem0
      rw [hev_log, List.mem_singleton] at hmem0
      subst hmem0
      exact ⟨x_tag, rfl, rfl, rfl⟩
  have hchanged_pairs : ChangedPairs mem s'' at_ row' := by
    refine ⟨fun j r2 hne hsj hft_r hft2 => ?_⟩
    change row'.incarnation.ends ≠ r2.ends
    rw [hrow'_ends]
    have hsj' : SlotSome mem s' j r2 := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne.symm).symm.trans hr⟩
    exact hRows'.unique_tcb at_ j row r2 hne hslot hsj' hready.live hft2
  have retainedReopen : row'.state ≠ .Closed → row'.reopen.from_tw = true →
      row'.reopen.from_tw = row.reopen.from_tw := by
    intro live fromTw
    have active : ActiveRowInc mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 :=
      ⟨hslot', live, by rw [TcpLayerTopFrameHost.recordId_eq hslot_step, updated]; simp,
        by rw [TcpLayerTopFrameHost.recordId_eq hslot_step]; exact hmatch2_ex⟩
    exact finalCore.fresh_back (Or.inr (hcond.changed_rows.reopen_saved_sync active fromTw).1)
  have missingIssReopen : row'.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      row'.reopen = row.reopen := by
    intro live missing
    obtain ⟨_, _, _, trace⟩ := hok2
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase inc2.agreed inc2.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.false_or, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have four : HasFourTuple row'.state := finalCore.hasFourTuple_iff.mpr hready.live
    have fresh : row'.state = .SynSent ∨ row'.state = .SynReceived := by
      rw [hmatch2_ex.phase_eq] at phaseNot
      cases st : row'.state <;> simp [rowPhase, st, HasFourTuple] at phaseNot four ⊢
    have flagEq : row'.reopen.from_tw = row.reopen.from_tw := finalCore.fresh_back fresh
    have floorEq : row'.reopen.prev_max = row.reopen.prev_max := finalCore.reopen_prev_max_eq
    cases a : row'.reopen
    cases b : row.reopen
    rw [a, b] at flagEq floorEq
    cases flagEq
    cases floorEq
    rfl
  have hRows2 : RowsInv mem laws config key cookieKey s'' cs' (l ++ es ++ [ev]) :=
    rowsInv_after_handoff hslot_step hreads' hRows' hreads2 hci2 hcond.changed_rows hchanged_pairs
      liveBefore retainedReopen missingIssReopen ordinary
  have hNB2 : NotBeforeInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    notBefore_after hslot_step hRows' hNB' hcond.changed_nb
  have hDue2 : DueInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    due_after hslot_step hRows' hDue' hcond.changed_due
  have hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]) := by
    obtain ⟨ost, host_eq, host_len, host_rep, host_nodup, host_ab1, host_ab2⟩ := hq'.owed_match
    have host_eq2 : TcpProtoSpec.HostCalls.owedState (l ++ es ++ [ev]) = some ost := by
      unfold TcpProtoSpec.HostCalls.owedState at host_eq ⊢
      rw [TcpProtoSpec.HostCalls.owedFrom_append, host_eq]
      simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
    obtain ⟨prs, hprs_eq, hprs_nodup, hprs_pend, hprs_mem⟩ := hq'.pending_reports_match
    have hprs_eq2 : TcpProtoSpec.HostCalls.pendingReports (l ++ es ++ [ev]) = some prs := by
      unfold TcpProtoSpec.HostCalls.pendingReports at hprs_eq ⊢
      rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs_eq]
      rfl
    have hslot_back : ∀ j rj, j ≠ at_ → (SlotSome mem s'' j rj ↔ SlotSome mem s' j rj) := by
      intro j rj hne
      constructor
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne).symm.trans hr⟩
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt.symm ▸ hc, hb, (hs_other j hne).trans hr⟩
    refine ⟨⟨ost, host_eq2, by rw [hs_ol]; exact host_len, ?_, host_nodup, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨prs, hprs_eq2, hprs_nodup, ?_, ?_⟩⟩
    · intro k hk
      rw [hs_ow, hs_os]
      exact host_rep k (by rw [← hs_ol]; exact hk)
    · intro nm0 entry hmem0
      obtain ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hsj, hrec, hrst, hom⟩ := host_ab1 nm0 entry hmem0
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        refine ⟨at_, row', ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hslot', ?_, ?_, hom⟩
        · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
        · rw [hrow'_reset]; exact hrst
      · exact ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, (hslot_back j rj hje).mpr hsj, hrec, hrst, hom⟩
    · intro j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hsj hrst
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reset] at hrst
        have hr := host_ab2 at_ row ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hslot hrst
        simpa only [slotRecordId, hrow'_gen] using hr
      · exact host_ab2 j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 ((hslot_back j rj hje).mp hsj) hrst
    · intro ⟨j, rj, hsj, hst_ne, hcm_ne⟩
      rw [hs_dm]
      apply hq'.deferred_rows_sync
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        exact ⟨at_, row, hslot, fun hc => hst_ne (hrow'_cl.mpr hc), by rw [← hrow'_cm]; exact hcm_ne⟩
      · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hst_ne, hcm_ne⟩
    · intro j rj hsj hst_ne hcm_ne
      apply List.mem_append_left
      rw [hs_da]
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        simpa only [slotRecordId, hrow'_gen] using
          hq'.deferred_row_logged at_ row hslot (fun hc => hst_ne (hrow'_cl.mpr hc))
            (by rw [← hrow'_cm]; exact hcm_ne)
      · exact hq'.deferred_row_logged j rj ((hslot_back j rj hje).mp hsj) hst_ne hcm_ne
    · intro j rj hsj hst_ne hcm_ne
      rw [hs_da]
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_eq]
        exact hcore.deferredTwLive (hq'.deferred_tw_live at_ row hslot (fun hc => hst_ne (hrow'_cl.mpr hc))
          (by rw [← hrow'_cm]; exact hcm_ne))
      · exact hq'.deferred_tw_live j rj ((hslot_back j rj hje).mp hsj) hst_ne hcm_ne
    · rw [hs_dm, hs_ol]; exact hq'.deferred_owed_imp
    · rw [hs_dm]; exact hq'.deferred_mask_bits
    · intro hm; rw [hs_dm] at hm; rw [hs_da]; exact hq'.deferred_at_far hm
    · intro hro j rj hsj
      rw [hs_ro] at hro
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reports]; exact hq'.reports_owed_sound hro at_ row hslot
      · exact hq'.reports_owed_sound hro j rj ((hslot_back j rj hje).mp hsj)
    · intro hao j rj hsj
      rw [hs_ao] at hao
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_neg]; exact hq'.advice_owed_sound hao at_ row hslot
      · exact hq'.advice_owed_sound hao j rj ((hslot_back j rj hje).mp hsj)
    · intro j rj hsj
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        have hpend : rowPendingReports row' = rowPendingReports row := by
          unfold rowPendingReports; rw [hrow'_reports]
        rw [hrow'_reports, hpend]
        exact hprs_pend at_ row hslot
      · exact hprs_pend j rj ((hslot_back j rj hje).mp hsj)
    · intro nm0 r0
      rw [hprs_mem nm0 r0]
      constructor
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row', hslot', ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mpr hsj, hrec, hmem⟩
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row, hslot, ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [← hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hrec, hmem⟩
  have hKept2 : Kept (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) tcpReading (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Allowed (l ++ es ++ [ev]) := by
      refine ⟨⟨cs', hreads2⟩, ⟨hq2.owed_match.choose, hq2.owed_match.choose_spec.1⟩,
        ⟨hq2.pending_reports_match.choose, hq2.pending_reports_match.choose_spec.1⟩, hnd, ?_, ?_⟩
      · exact TcpProtoSpec.HostCalls.unmatchedIcmpOk_append hRel'.kept.allowed.2.2.2.2.1
          (fun x hx ti e => by
            rw [List.mem_singleton] at hx; subst x; exact fun h => nomatch h)
      · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
    refine TcpLayerTopDataKept.kept_step hRel'.kept hhost2 ?_ ?_ ?_ ?_
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.below,
        Machines.Calls.tookBelow, tcpReading, ev]
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.above,
        Machines.Calls.tookAbove, ev]
    · simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.up, ev]
    · simp only [Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
        Machines.Calls.Ev.asDown, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.down, ev]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        hready.cold_tx_sound hready.tx_ok hready.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤ s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := hready.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, 0#u16, tos, hop, false, 0#u32, 0#u32⟩
          hd.len hlen_le4 hd.requested hrq
      have hpair_eq := hmatch0.pair_eq hready.live
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_df, hcond.df_eq]
      · rw [hrq_tos, hcond.ds_eq]
      · intro v hv; rw [hrq_hop] at hv; exact hcond.ttl_eq v hv
      · rw [hrq_tos, hcond.ect_eq]
      · rw [hrq_pay, ← hout'_len, hcond.bytes_eq]; simp
  have hnw2 : NoWireClose (toHostLog (l ++ es ++ [ev])) := by
    refine NoWireClose.appendCalls hRel'.no_wire_close ?_
    rw [hev_log]
    exact NoWireClose.conn (fun _ h => by cases h)
  have hnw2_nrc : NoRttClearLog (toHostLog (l ++ es ++ [ev])) := by
    refine NoRttClearLog.appendCalls hRel'.no_rtt_cleared ?_
    rw [hev_log]
    exact NoRttClearLog.conn (fun _ h => by cases h)
  have hOpen2 : OpenFirstLog (toHostLog (l ++ es ++ [ev])) := by
    refine OpenFirstLog.appendCalls hRel'.open_first ?_
    rw [hev_log]
    exact NoActiveOpen.conn (fun _ _ _ _ impossible => by cases impossible)
  have hRel2 : TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept2, hci2, hq2, ⟨cs', hreads2, hRows2, hNB2, hDue2⟩, hnw2, hnw2_nrc, hOpen2⟩
  have hAt2 : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) [ev] := by
    intro e he t' ht'
    rw [List.mem_singleton] at he; subst he
    change some hcond.tx.t = some t' at ht'
    rw [← Option.some.inj ht', hcond.t_eq, hclk_eq_form]
  have hOn2 : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) :=
    unsent_on_time now at_ hclk_le hclk_eq_form hclk'' hci' hreads' hRows' hci2 hq2 hreads2 hRows2
      hslot_step hslot' hcs_nm hmatch0 hmatch2_ex hrow'_gen hrow'_ft hready.live
      hcond.ack_deadlines_live hKept2.allowed.2.2.2.2.1
  exact ⟨hRel2, hAt2, hOn2⟩

end Section4B_UnsentRel
end TcpLayerTopTimersRowUnsent
