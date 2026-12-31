import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwBranchAck
import TcpProtoSpec.Progress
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Arrive.AckReach
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveTextNoDataSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.AckTs
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Classify.TwMkStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Paws
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rej
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rst
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Tw.Spec.ArriveTextTwSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {offers : Bool}

variable {M Bf Rn Rw Ow : Type}

/-- Core branch classifier for `arrive_open_with` on a live `TimeWait` row that does
not discard the segment (`timeWaitDonorDiscards = false`). Constructs `x : Rx`, proves `RecvOk` and `AgreedOk`,
and produces either `TwStayRel` (with `action ∈ { dropSilent, replyAck, process }`)
or `TwResetRel` (with `action = .reset`). -/
theorem tw_branch_classify
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {segSpec : TcpProtoSpec.Segment} {now1 : U64} {offers : Bool}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hrecv_fin : row.recv.fin = true)
    (hnow_le : row.now.val ≤ now1.val)
    (hnow1_lt_far : now1.val < seq.FAR.val)
    (hst02 : TwLiveStep row row2 now1)
    (ordinary : TcpLayerTier1.timeWaitDonorDiscards row2 seg offers = false)
    (hrec_net : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val)
    (hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val)
    (hack_s : segSpec.header.ack = UInt32.ofNat seg.ack.val)
    (hwin_s : segSpec.header.window = UInt16.ofNat seg.window.val)
    (htxt_s : seg.text.val = segSpec.data.length)
    (hstmp_s : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (htext_le : seg.text.val ≤ 65535)
    (hdis_f : discardsSyn (dgArrival dg net segSpec) = false)
    (hloc_f : (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (haow : arrive.Conn.arrive_open_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 decoded seg bytes (TcpEffect.ceOf dg.traffic_class) offers = ok (arrive.Reply.None, c'))
    (h2g : TwPre2GHyp row inc seg segSpec) :
    ∃ x : Rx,
      x.t = now1.val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      (x.seg.isSyn = false ∨ x.d.action ≠ .process) ∧
      RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key)
        inc.agreed inc.proto x ∧
      AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key).rcvShiftWanted
        (inc.proto ++ [.received x]) inc.agreed ∧
      (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ x.d.queued = rs.queued ∧ rs.finDone = true) ∧
      (x.d.timestampOffer = twOffer row segSpec offers x.d.action ∧ x.d.hostThrottled = false ∧
        (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row2 = false)) ∧
      (((x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) ∧
        TwStayRel deviceMtu row c' now1 inc x) ∨
       (x.d.action = .reset ∧ TwResetRel row c' now1)) := by
  -- Extract baseline invariants on `row` and `inc`
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have hwf0 := hRows.slot_wf i row hslot
  have hch_le0 : row.challenge.count.val ≤ row.settings.challenge_limit.val :=
    hwf0.challenge_le
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hmaxw_le := (hwf0.connected h4t).max_window_limit
  have hsh_snd := (hwf0.connected h4t).send_shift_le
  have hirs_lo := (hwf0.connected h4t).irs_min
  have hirs_nxt := (hwf0.connected h4t).irs_le_next
  have hnxt_edge := (hwf0.connected h4t).next_le_edge
  have hW_le := (hwf0.connected h4t).window_limit
  have hedge_lim := (hwf0.connected h4t).edge_lt_limit
  have hkaf_le := (hwf0.connected h4t).keep_alive_from
  have hos_le := (hwf0.connected h4t).retry_since
  have hlh_le := (hwf0.connected h4t).last_heard
  have hB : 4294967296 ≤ row.recv.next.val := by
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  have hrx_lim : row.recv.next.val < seq.LIMIT.val := by omega
  have huna_lim : row.send.una.val < seq.LIMIT.val := by omega
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  have hsy_t : synced inc.agreed inc.proto = true := by unfold synced; rw [hph_sync]
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.2.2.1
  set net0 : TcpProtoSpec.Network := netSwap (TcpSegmentRfc.netOf net)
  obtain ⟨net0', hnet0_p, -, het0⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0' = net0 := by
    rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hvu0 : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net0 0 inc.agreed inc.proto :=
    het0.2.2.2.2.1
  obtain ⟨rs, hrs, hrs_nxt, hrs_fd0, -, -⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
  have hrs_fd : rs.finDone = true := by rw [hrs_fd0, hrecv_fin]
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hAg0 : AgreedOk net0.version (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key).rcvShiftWanted
      inc.proto inc.agreed := by
    cases hp : inc.proto using List.reverseRecOn with
    | nil => rw [hp] at hps_some; simp [peerSyn, rxs] at hps_some
    | append_singleton pre last =>
      have hlast := hvu0.2.2.2.2.2.2.2.2.2.2 (pre, last)
        (by rw [hp, withPrefix_snoc_local]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have h1 := hlast.1
      exact h1
  have hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1) := by
    rw [← hrs_nxt]; exact peerFinSeq_eq_next_sub_one hvu0.2.2.2.2.2.2.2.2.2.2 hrs hrs_fd
  have hiss_lt : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    have hns := (hrmi.unsent_syn_no_syns h4t heq).1
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    exact ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa hns
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, hsyn_acked, hsnd_mw, -⟩ := hrmi.snd_sync h4t hiss_lt
  have check : TcpLayerAckReach.Matches inc.agreed inc.proto row :=
    { synchronized := hph_sync
      state := by change row.state ≠ _; rw [htw]; exact conn.State.noConfusion
      una := hsnd_una, nxt := hsnd_nxt, maxWnd := hsnd_mw, synAcked := hsyn_acked
      acked := TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) het0 hrmi h4t
        hiss_lt hiss_una (by omega) (hwf0.connected h4t).send_room.1 (hRows.send_max_le_buf i row hslot h4t)
        (hwf0.connected h4t).fin_sent
      iss_lo := hiss_lo, iss_le_una := hiss_una
      una_le_max := by rw [huna_max]
      flight := by show row.send.max.val - row.send.una.val ≤ _; rw [huna_max]; omega
      una_lim := by have limit := huna_lim; rw [seq.LIMIT_val] at limit; exact limit
      max_window := hmaxw_le }
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hfin_sent : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    have hne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
    have hofa : ourFinAcked inc.agreed inc.proto = true := by
      have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
    cases hf : row.send.fin with
    | None => exact absurd hf hne
    | Queued =>
      have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hf)
      unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    have hos_ne : ourSyns inc.proto ≠ [] := by
      have hofa : ourFinAcked inc.agreed inc.proto = true := by
        have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
      exact fun h => ourFinAcked_implies_ourSyns_ne_nil hvu0 hofa h
    cases ho : ourSyns inc.proto with
    | nil => exact absurd ho hos_ne
    | cons _ _ => simp [hps_some]
  obtain ⟨hrcv_sh_eq, hsnd_sh_eq, hts_ok_eq⟩ :=
    TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled hAg0 hhs h2g.crossing_settled
  obtain ⟨-, hag_rcv, hag_snd, hag_ts, -, -⟩ := hrmi.agreed_sync h4t (by rw [htw]; intro h; cases h)
  -- Idle deadlines on a TIME-WAIT row are FAR (`idle_deadlines_exact`); the tick keeps them
  -- or clears them.
  have hid_ex := hNb.idle_deadlines_exact i row hslot
  have hkd : keepAliveDeadline row = seq.FAR.val := by unfold keepAliveDeadline; simp [htw]
  have hud : userTimeoutDeadline row = seq.FAR.val := by unfold userTimeoutDeadline; simp [htw]
  have hrow_kaa : row.keep_alive_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2.1 hid).1.trans hkd)
  have hrow_uta : row.user_timeout_at = seq.FAR := by
    cases hid : row.idle
    · exact (hid_ex.2.2.1 hid).2.1
    · exact UScalar.eq_of_val_eq ((hid_ex.2.2.2.1 hid).2.trans hud)
  have hrow_idle : row.timers.idle = seq.FAR :=
    UScalar.eq_of_val_eq (by rw [hid_ex.1, hrow_kaa, hrow_uta, Nat.min_self])
  have hc1_idle : row2.timers.idle = seq.FAR ∧ row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      (row2.keep_alive_owed = conn.KeepAlive.No ∨ row2.keep_alive_owed = row.keep_alive_owed) := by
    rcases hst02.idle_eq_or_far with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a.trans hrow_idle, b.trans hrow_kaa, c.trans hrow_uta, Or.inr d⟩
    · exact ⟨a, b, c, Or.inl d⟩
  -- The row the arrival runs on is `row2` (`c1`); its facts
  have hc1_st : row2.state = conn.State.TimeWait := hst02.pres.state
  have hc1_rfin : row2.recv.fin = true := by rw [hst02.pres.recv]; exact hrecv_fin
  have hc1_fsent : ∃ at', row2.send.fin = conn.Fin.Sent at' := by rw [hst02.pres.send]; exact hfin_sent
  have hc1_B : 4294967296 ≤ row2.recv.next.val := by rw [hst02.pres.recv]; exact hB
  have hc1_rxl : row2.recv.next.val < seq.LIMIT.val := by rw [hst02.pres.recv]; exact hrx_lim
  have hc1_W : row2.recv.edge.val - row2.recv.next.val ≤ 1073741824 := by
    rw [hst02.pres.recv]; exact hW_le
  have hc1_una : row2.send.una.val < seq.LIMIT.val := by rw [hst02.pres.send]; exact huna_lim
  have hc1_sh : row2.agreed.send_shift.val ≤ 14 := by rw [hst02.pres.agreed]; exact hsh_snd
  have hc1_pres : TwPreserved row row2 now1 := hst02.pres
  have hc1_step : TwLiveStep row row2 now1 := hst02
  have hc1_def : (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hst02.cold_def_eq
  have hc1_sound : ColdMaskSound row2 := hst02.cold_sound (hRows.cold_mask_sound i row hslot)
  have hc1_times : row2.keep_alive_from.val ≤ now1.val ∧
      row2.retrans.retry_since.val ≤ now1.val ∧ row2.last_heard.val ≤ now1.val :=
    hc1_step.times_le hkaf_le hos_le hlh_le hnow_le
  have hc1_reset : row2.reset = conn.Reset.None := by
    rw [hc1_pres.reset]; exact hRows.live_no_reset i row hslot (by rw [htw]; intro h; cases h)
  -- `arrive_open_with` is `arrive_open_general_with` with the effective SACK blocks and CE bit
  obtain ⟨sk', skl', ce', hred, hce_of, hce_to⟩ := tw_reduce_ce
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row2 decoded seg bytes (TcpEffect.ceOf dg.traffic_class) offers ordinary
    (Or.inl (by rw [hc1_st]; intro h; cases h))
    (by rw [hc1_st]; exact conn.State.noConfusion)
  rw [hred] at haow
  have hns : row2.state ≠ conn.State.SynReceived := by rw [hc1_st]; intro h; cases h
  have hack_total : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2, arrive.Conn.arrive_ack_with
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row2 seg sk' skl' = ok (step, c2) ∧
        step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
        (∀ r, step ≠ arrive.Step.Reset r) ∧
        (step = arrive.Step.Go →
          c2.recv.next.val < seq.LIMIT.val ∧
          ∀ c5 : conn.Conn Bf Rn,
            c5.state = c2.state → c5.recv = c2.recv → c5.send = c2.send →
            c5.agreed = c2.agreed → c5.now = c2.now → c5.idle = c2.idle →
            c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
            (ColdMaskSound c2 → ColdMaskSound c5) →
            ∃ c6, arrive.Conn.arrive_text
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              c5 seg bytes = ok c6) := by
    intro _ _ _
    obtain ⟨ack, -, step, c2, hacw, hbad, hgood⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row2 seg sk' skl' hc1_st (by
          have same : row2.incarnation.send = row.incarnation.send := hst02.pres.send
          rw [same]; exact hiss_una) hc1_una hc1_rxl hc1_sh
    have hstep : step = arrive.Step.Drop ∨
        (step = arrive.Step.Go ∧ c2.state = row2.state ∧ c2.recv = row2.recv) := by
      by_cases hb : ¬ TcpEffect.AckInside row2 ack
      · exact Or.inl (hbad hb).1
      · obtain ⟨hs, maxw', -, hnt, ht⟩ := hgood hb
        refine Or.inr ⟨hs, ?_⟩
        by_cases hcond : row2.send.una = row2.send.iss ∧ row2.send.una.val < ack.val
        · obtain ⟨_, _, _, -, -, hc⟩ := ht hcond
          rw [hc]; exact ⟨rfl, rfl⟩
        · rw [hnt hcond]; exact ⟨rfl, rfl⟩
    refine ⟨step, c2, hacw, ?_, ?_, ?_⟩
    · rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro r; rcases hstep with h | ⟨h, -⟩ <;> rw [h] <;> intro h' <;> cases h'
    · intro hgo
      rcases hstep with h | ⟨-, hst, hrecv⟩
      · rw [h] at hgo; cases hgo
      · refine ⟨by rw [hrecv]; exact hc1_rxl, fun c5 h5st h5recv _ _ _ _ _ _ _ => ?_⟩
        obtain ⟨c6, hc6, -, -⟩ := arrive_text_tw_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 seg bytes (h5st.trans (hst.trans hc1_st))
          (by
            change c5.recv.fin = true
            rw [h5recv, hrecv]
            exact hc1_rfin)
          (by
            change c5.recv.next.val < seq.LIMIT.val
            rw [h5recv, hrecv]
            exact hc1_rxl)
        exact ⟨c6, hc6⟩
  obtain ⟨lifted, hlifted, c'', hgen, hb_rst, hb_rej, hb_pass⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row2 seg bytes sk' skl' ce' hns hc1_B hc1_rxl hc1_W htext_le hack_total
  rw [haow] at hgen
  obtain ⟨-, hc''⟩ := Prod.mk.inj (Result.ok_injective hgen)
  subst hc''
  -- Relate Rust's `paws`, `acc` and zero-window allowance on `row2` to the RFC's
  obtain ⟨hfl_fin, hfl_syn, hfl_rst, hfl_ack, hfl_cwr⟩ := seg_flags_eq hfl_s
  have hfl_urg : segSpec.header.flags.urg = ((seg.flags &&& arrive.URG) != 0#u8) := by
    rw [hfl_s]; exact (flags_bit_of_val seg.flags arrive.URG 5 (by rewrite [arrive.URG_eq]; decide)).symm
  have hsegLen_eq : segSpec.segLen =
      seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
    unfold Segment.segLen; rw [htxt_s, hfl_syn, hfl_fin]
  have hacc_eq :
      TcpLayerAcceptable.nativeOk row2.recv.next.val (row2.recv.edge.val - row2.recv.next.val)
        seg.seq.val (seg.text.val +
          (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
          (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)) =
      twInWin row segSpec := by
    rw [hc1_pres.recv]
    have hs_lt : seg.seq.val < 4294967296 := seg.seq.hBounds
    have hseq_tn : segSpec.header.seq.toNat = seg.seq.val := by
      rw [hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using hs_lt)]
    have hL_lt : seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) < 1073741824 := by
      have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
      omega
    exact TcpLayerAcceptable.nativeOk_eq row.recv.next.val (row.recv.edge.val - row.recv.next.val)
      seg.seq.val _ hB hs_lt hW_le hL_lt segSpec hseq_tn hsegLen_eq
  have hlift_row : seq.lift_seq row.recv.next seg.seq = ok lifted := by
    rw [← hc1_pres.recv] at *; exact hlifted
  have hlim62 : row.recv.next.val < 2 ^ 62 := by
    have hl : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    omega
  have hat_next : lifted = row.recv.next ↔ segSpec.header.seq = twRcvNxt row := by
    dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_base_iff hB hlim62 hlift_row
  have hat_next1 : lifted.val = row.recv.next.val + 1 →
      segSpec.header.seq = twRcvNxt row + 1 := by
    intro h; dsimp only [twRcvNxt]; rw [hseq_s]
    exact lift_seq_eq_next1 hB hlim62 hlift_row h
  have hW_row : row2.recv.edge.val - row2.recv.next.val = twRcvWnd row := by
    rw [hc1_pres.recv]; rfl
  -- Common `RxDecision` facts
  have hts_ok_stamps : tsOkNow inc.agreed inc.proto =
      (match row.agreed.stamps with | .On => true | .Off => false) := by
    rw [hts_ok_eq, hag_ts]; cases row.agreed.stamps <;> rfl
  have hpaws_rxEff := fun act => tw_paws_rxEff (dg := dg) (net := net) (bytes := bytes) (rs := rs)
    (offers := offers)
    hps_some hts_ok_stamps hc1_pres hnow_le hrep hstmp_s hfl_rst hseq_s
    (fun hst tc0 htc0 =>
      let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) h2g act
  have hverd_ok : ∀ act,
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.verdict =
        (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)).1 ∨
      ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.verdict = .dropMissingTs ∧
        missingTs inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = true) :=
    fun act => Or.inl (hpaws_rxEff act).1.symm
  -- Shared `RecvOk` builder given `ActionOk`, `isSyn = false ∨ act ≠ .process`, and `act = .process → rst = false`
  have hmk_recvOk : ∀ act,
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) →
      RecvOk net0 (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) := by
    intro act hnsyn hproc_nrst hact_ok
    have hnot_hs : isHandshakeSyn inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = false :=
      (peerSyns_snoc_tw_settled (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) hnsyn h2g.crossing_settled).2
    refine ⟨hrec_net, ?_, ?_, hverd_ok act, ?_, ?_, trivial, ?_, ?_, ?_, ?_⟩
    · dsimp only [twMkRx, Rx.seg, dgArrival, twRstEcho]
      split
      · exact optionChoice_head_map _
      · rfl
    · rw [hnot_hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold PawsTsInput; dsimp only [twMkRx, Rx.seg, dgArrival, twTsVal]
      split
      · exact optionChoice_head_map _
      · rfl
    · unfold InvalidateOk
      cases hts_st : tsState inc.agreed inc.proto with
      | none =>
        have hst_off : row.agreed.stamps = conn.Stamps.Off := by
          cases h0 : row.agreed.stamps with
          | Off => rfl
          | On => have := h2g.ts_isSome h0; rw [hts_st] at this; cases this
        dsimp only [twMkRx, twInv]; rw [hst_off]
      | some tc0 =>
        cases hst0 : row.agreed.stamps with
        | Off =>
          have hts_f : tsOkNow inc.agreed inc.proto = false := by rw [hts_ok_stamps, hst0]
          simp [hts_f, twMkRx, twInv, hst0]
        | On =>
          have hts_t : tsOkNow inc.agreed inc.proto = true := by rw [hts_ok_stamps, hst0]
          obtain ⟨-, -, htc_lr, -, -, -⟩ := (hrmi.ts_sync h4t hst0).2.2.2.2.2.2 tc0 hts_st
          obtain ⟨hlr_le, -, -, -⟩ := tsState_lastRecord_le_lastSegment inc.agreed inc.proto hvu0.2.2.2.2.2.2.1 tc0 hts_st
          cases hrst_b : segSpec.header.flags.rst with
          | true =>
            simp only [twMkRx, Rx.seg, dgArrival, twInv, hst0, hrst_b, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases seg.stamps <;> rfl
          | false =>
            simp only [twMkRx, Rx.seg, dgArrival, h2g.paws_enabled, hts_t, hrst_b, Bool.not_false,
              Bool.and_true, ↓reduceIte, twInv, hst0, Bool.true_and]
            cases hsp : seg.stamps with
            | none =>
              have htsV : twTsVal inc segSpec = none := by
                dsimp only [twTsVal]; rw [hts_t]; simp only [↓reduceIte]
                rw [tsValues_head_eq hrep hstmp_s, hsp]; rfl
              refine ⟨fun ⟨_, v, hv, _⟩ => (by rw [htsV] at hv; cases hv), fun h => by cases h⟩
            | some pr =>
              refine ⟨fun ⟨hgt, _⟩ => ?_, fun h => ?_⟩
              · rw [decide_eq_true_iff]; omega
              · rw [decide_eq_true_iff] at h; omega
    · unfold ReceiveQueueOk receiveArrival
      rw [hrs]
      cases ht : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).taken <;> simp [ht, hrs_fd, twMkRx]
    · have hg_f : (discardsSyn (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).arrival ||
          ((twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).seg.header.flags.syn && net0.localGroup)) = false := by
        change (discardsSyn (dgArrival dg net segSpec) || (segSpec.header.flags.syn && net0.localGroup)) = false
        rw [hdis_f, hloc_f]; rfl
      rw [hg_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hact_ok
    · intro hce; dsimp only [twMkRx, Rx.seg, dgArrival, twCeHon] at hce ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hce
      exact ⟨hce.1.1.1.1, hsy_t, hce.1.1.1.2⟩
    · intro h; rw [hsy_t] at h; cases h
    · intro _
      refine ⟨inWindowOk_of_sentAcksBounded h2g.sentAcks_bounded, ?_, ?_, ?_⟩
      · unfold RcvNxtOk; rw [hrs]; exact hrs_nxt.symm
      · rw [hrcv_sh_eq, hag_rcv]; exact h2g.edge_shift_bound
      · intro hce hacc hact_p _ hreq
        have hecn_on : row.agreed.ecn = conn.Ecn.On := h2g.ecn_req hreq
        have hrst_f : segSpec.header.flags.rst = false := hproc_nrst hact_p
        have hact_eq : act = .process := hact_p
        have hinw : twInWin row segSpec = true := by
          revert hacc; dsimp only [twMkRx, twVerd, twVerdW]
          cases twPawsBool row2 seg <;> cases twInWin row segSpec <;> simp
        dsimp only [twMkRx, Rx.ce, dgArrival] at hce
        dsimp only [twMkRx, twCeHon]; subst hact_eq; simp [hce, hrst_f, hecn_on, hinw]
  -- Shared RFC & state helpers
  have htw_ex0 := hNb.time_wait_exact i row inc hact htw
  have hrst_echo_acc : ∀ act,
      rstEchoAccepted (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = true := by
    intro act; unfold rstEchoAccepted
    dsimp only; split_ifs
    · rfl
    · cases (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.rstEcho <;> rfl
  have hecn_ece0 : row.agreed.ecn = conn.Ecn.On → eceOn inc.proto = true →
      row.ecn.ece_owed = true := fun on => ((hrmi.ecn_sync h4t).2.2.2.1 (.inl on)).mp
  have hseg_isSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isSyn = false := by
    intro h; unfold Segment.isSyn; rw [hfl_syn, h]
  have hseg_isInitSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isInitialSyn = false := by
    intro h; unfold Segment.isInitialSyn; rw [hfl_syn, h]; rfl
  have htw_stay_proto : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      timeWait inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) = true := fun act hnsyn =>
    (state_snoc_tw htw_proto hph_sync (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn).1
  have htw_anc_stay : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) =
        if restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) then now1.val
        else twAnchor inc.agreed inc.proto := fun act hnsyn =>
    twAnchor_snoc_tw htw_proto (htw_stay_proto act hnsyn)
  have hmw_non_proc : ∀ act, act ≠ .process →
      (sndState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)])).maxWnd =
        row.send.max_window.val := by
    intro act hnp
    have hst := sndState_snoc_tw (x := twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)
      (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp)
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    rw [hst.2.2.2.2]; dsimp only [twMkRx]; simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hsnd_mw
  have hece_non_proc : ∀ act, act ≠ .process →
      (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
      eceOn (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) = true →
      row.ecn.ece_owed = true := by
    intro act hnp hce_f on hece
    rw [eceOn_snoc_received, hce_f] at hece
    have hbf : (act == .process) = false := beq_eq_false_iff_ne.mpr hnp
    dsimp only [twMkRx] at hece
    simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hece
    exact hecn_ece0 on hece
  have hfinish_stay : ∀ act,
      (act = .dropSilent ∨ act = .replyAck ∨ act = .process) →
      (segSpec.isSyn = false ∨ act ≠ .process) →
      (act = .process → segSpec.header.flags.rst = false) →
      ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) →
      TwStayPre deviceMtu row c' now1 inc (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) →
      (act = .process → (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = true →
        c'.ecn.ece_owed = true) →
      TwBranchResult deviceMtu (config.places (slotRecordId i row)) key row row2 c' now1 inc dg net bytes segSpec offers := by
    intro act hact_in hnsyn hproc_nrst hact_ok hpre hce
    refine ⟨twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act, rfl, rfl, rfl, hnsyn,
      hmk_recvOk act hnsyn hproc_nrst hact_ok,
      agreedOk_snoc_tw_settled hnsyn h2g.crossing_settled hAg0,
      ⟨rs, hrs, rfl, hrs_fd⟩,
      twMkRx_policy_read row row2 now1 inc dg net bytes seg segSpec rs offers act,
      Or.inl ⟨hact_in, hpre.to_rel (fun hh => ?_) (fun hh => ?_)⟩⟩
    rotate_left
    · revert hh
      dsimp only [twMkRx, twCeHon]
      cases e : row.agreed.ecn <;> simp
    cases hp : (act == .process)
    · have hf : (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = false := by
        dsimp only [twMkRx, twCeHon]; rw [hp]; simp
      rw [hf] at hh; cases hh
    · exact hce (beq_iff_eq.mp hp) hh
  have hts_unchanged : ∀ act, act ≠ .process →
      row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val) := by
    intro act hnp hst tc htc
    have hts := (hpaws_rxEff act).2 hst tc htc
    cases hsp : seg.stamps with
    | none => rw [hsp] at hts; exact hts
    | some pr =>
      rcases pr with ⟨v, echo⟩
      rw [hsp] at hts
      dsimp only at hts
      split at hts
      · rename_i h; exact absurd h.2.1 hnp
      · exact hts
  have howed_of_owes_true : ∀ (act : RxAction), c'.owes = true →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := fun _ ho _ _ => Or.inl ho
  have howed_of_dropSilent : (row.owes = true → c'.owes = true) →
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers .dropSilent)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c' := by
    intro hm hdef hne hpre
    rw [owedReplies_snoc_tw hph_sync] at hne
    rcases hpre hne with ho | hd
    · exact Or.inl (hm ho)
    · exact Or.inr (by rw [hdef]; exact hd)
  have htw_unchanged : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = false →
      row2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
      row2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val) := by
    intro act hnsyn hnr
    rw [htw_anc_stay act hnsyn, hnr, hc1_pres.time_wait]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨htw_ex0.1, hc1_pres.tw_at_far.trans htw_ex0.2⟩
  have htw_restarted : ∀ act (tm : conn.Timers), (segSpec.isSyn = false ∨ act ≠ .process) →
      restartsTimeWait inc.agreed inc.proto (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = true →
      tm.retransmit = seq.FAR → tm.ack = seq.FAR → tm.persist = seq.FAR → tm.idle = seq.FAR →
      tm.time_wait.val = min (now1.val + 2 * mslMs) seq.FAR.val → tm.wake = tm.time_wait →
      (tm.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
       decide (now1.val + 2 * mslMs = seq.FAR.val) =
         decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val)) ∧
      tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
    intro act tm hnsyn hrst_tw h1 h2 h3 h4 h5 h6
    rw [htw_anc_stay act hnsyn, hrst_tw]
    refine ⟨⟨h5, rfl⟩, ?_⟩
    rw [h6, h1, h2, h3, h4]
    have hle : tm.time_wait.val ≤ seq.FAR.val := by rw [h5]; exact Nat.min_le_right _ _
    simp only [Nat.min_self, Nat.min_eq_left hle, Nat.min_eq_right hle]
  let env : TwBranchEnv deviceMtu mem (config.places (slotRecordId i row)) key row row2 c' c' now1 inc dg net bytes seg segSpec rs offers :=
    { h2g := h2g, hB := hB, hrx_lim := hrx_lim, huna_lim := huna_lim, hW_le := hW_le,
      hnxt_edge := hnxt_edge, hmaxw_le := hmaxw_le, hsh_snd := hsh_snd, hch_le0 := hch_le0,
      huna_max := huna_max, hiss_lo := hiss_lo, hiss_una := hiss_una,
      hiss_lt_una := by rw [huna_max]; exact hiss_lt, htext_le := htext_le,
      hph_sync := hph_sync, htw_proto := htw_proto, hnow1_lt_far := hnow1_lt_far,
      hinv_sync := hrmi.invalid_ack_sync h4t, hpf_eq := hpf_eq, hsnd_iss := hsnd_iss, hsnd_una := hsnd_una,
      hsnd_nxt := hsnd_nxt, hsnd_mw := hsnd_mw, check := check, huna_nxt_p := huna_nxt_p, hsnd_sh_eq := hsnd_sh_eq,
      hag_snd := hag_snd, hseq_s := hseq_s, hack_s := hack_s, hwin_s := hwin_s, htxt_s := htxt_s,
      hfl_fin := hfl_fin, hfl_syn := hfl_syn, hfl_rst := hfl_rst, hfl_ack := hfl_ack,
      hfl_cwr := hfl_cwr, hsegLen_eq := hsegLen_eq, hc1_st := hc1_st, hc1_rfin := hc1_rfin,
      hc1_fin := hc1_fsent, hc1_rxl := hc1_rxl, hc1_una := hc1_una, hc1_sh := hc1_sh,
      hc1_pres := hc1_pres, hc1_step := hc1_step, hc1_idle := hc1_idle, hc1_def := hc1_def,
      hc1_reset := hc1_reset, hc1_sound := hc1_sound, hc1_times := hc1_times,
      hrs := hrs, hrs_fd := hrs_fd, hAg0 := hAg0, hecn_ece0 := hecn_ece0, hce_f := rfl,
      hseg_isSyn_f := hseg_isSyn_f, hseg_isInitSyn_f := hseg_isInitSyn_f,
      hts_las_sync := fun hst tc0 htc0 =>
        let h := (hrmi.ts_sync h4t hst).2.2.2.2.2.2 tc0 htc0
        ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩,
      hpaws_rxEff := hpaws_rxEff, hmk_recvOk := hmk_recvOk, hrst_echo_acc := hrst_echo_acc,
      hmw_non_proc := hmw_non_proc, hece_non_proc := hece_non_proc, hfinish_stay := hfinish_stay,
      hmk_stay := tw_mk_stay hc1_pres hc1_step hc1_reset hc1_sound hc1_def hc1_idle hc1_times,
      hts_unchanged := hts_unchanged, howed_of_owes_true := howed_of_owes_true,
      howed_of_dropSilent := howed_of_dropSilent, htw_unchanged := htw_unchanged,
      htw_restarted := htw_restarted }
  cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8)
  swap
  · exact tw_branch_rst env hrst_b (hb_rst hrst_b)
  have hrst_s : segSpec.header.flags.rst = false := by rw [hfl_rst, hrst_b]
  by_cases hrej : twPawsBool row2 seg = true ∨
      (twInWin row segSpec = false ∧
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = false)
  · obtain ⟨h1_paws, h1_oob⟩ := hb_rej hrst_b
      (by rcases hrej with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by rw [hacc_eq]; exact h1, h2⟩)
    refine tw_branch_rej env hrst_b
      (hrej.imp id (fun h => h.1)) ?_ h1_paws h1_oob
    intro hpf
    rcases hrej with h | ⟨-, hzw⟩
    · rw [hpf] at h; cases h
    cases hz : (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
      ((decide (segSpec.header.seq = twRcvNxt row) &&
          (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
        (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack)))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
      have hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = false := by rw [← hfl_syn]; exact hz.1.2
      rw [hW_row, hz.1.1, hsyn_b] at hzw
      rcases hz.2 with ⟨hsq, ha | hu⟩ | ⟨hsq, ha⟩
      · have hlv : lifted.val = row2.recv.next.val := by
          rw [hc1_pres.recv]; exact congrArg UScalar.val (hat_next.mpr hsq)
        have ha_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true := by rw [← hfl_ack]; exact ha
        rw [hlv, ha_b] at hzw; simp at hzw
      · have hlv : lifted.val = row2.recv.next.val := by
          rw [hc1_pres.recv]; exact congrArg UScalar.val (hat_next.mpr hsq)
        have hu_b : ((seg.flags &&& arrive.URG) != 0#u8) = true := by rw [← hfl_urg]; exact hu
        rw [hlv, hu_b] at hzw; simp at hzw
      · have hlv : lifted.val = row2.recv.next.val + 1 := by
          have hsq1 : seg.seq.val = (row.recv.next.val + 1) % 4294967296 := by
            have := congrArg UInt32.toNat hsq
            rw [hseq_s, UInt32.toNat_ofNat_of_lt' (by simpa using seg.seq.hBounds)] at this
            simpa [twRcvNxt, UInt32.toNat_add, UInt32.toNat_ofNat'] using this
          rw [hc1_pres.recv]
          have hdist : TcpLayerAcceptable.dist row.recv.next.val seg.seq.val = 1 := by
            unfold TcpLayerAcceptable.dist; omega
          obtain ⟨l0, hl0, hl0v⟩ := TcpLayerAcceptable.ok_of_spec
            (TcpLayerAcceptable.lift_seq_spec row2.recv.next seg.seq (by
              have := seq.LIMIT_val; have := hc1_rxl; omega))
          rw [hlifted] at hl0
          obtain rfl := Result.ok_injective hl0
          rw [hl0v, hc1_pres.recv]
          unfold TcpLayerAcceptable.lifted
          rw [hdist]
          simp
        have ha_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true := by rw [← hfl_ack]; exact ha
        rw [hlv, ha_b] at hzw; simp at hzw
  · have hpaws_f : twPawsBool row2 seg = false := by
      cases h : twPawsBool row2 seg
      · rfl
      · exact absurd (Or.inl h) hrej
    have hpass : twInWin row segSpec = true ∨
        (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))) = true := by
      cases h1 : twInWin row segSpec
      · right
        cases h2 : (decide (row2.recv.edge.val - row2.recv.next.val = 0) &&
          (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
          ((decide (lifted.val = row2.recv.next.val) &&
            (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
           (decide (lifted.val = row2.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8))))
        · exact absurd (Or.inr ⟨h1, h2⟩) hrej
        · rfl
      · exact Or.inl rfl
    obtain ⟨h2_syn, h2_noack, h2_ack⟩ := hb_pass hrst_b hpaws_f
      (hpass.imp (fun h => by rw [hacc_eq]; exact h) id)
    -- The segment passed: by acceptability, or by the zero-window allowance
    have hzw_spec : twInWin row segSpec = false →
        twRcvWnd row = 0 ∧ segSpec.header.flags.syn = false ∧
        (segSpec.header.seq = twRcvNxt row ∨
          (segSpec.header.flags.ack = true ∧ segSpec.header.seq = twRcvNxt row + 1)) ∧
        (segSpec.header.seq = twRcvNxt row →
          (segSpec.header.flags.ack = true ∨ segSpec.header.flags.urg = true)) := by
      intro hinw
      have hz := hpass.resolve_left (by rw [hinw]; decide)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
      obtain ⟨⟨hw0, hsy0⟩, hcase⟩ := hz
      refine ⟨by rw [← hW_row]; exact hw0, by rw [hfl_syn]; exact hsy0, ?_, ?_⟩
      · rcases hcase with ⟨hl, -⟩ | ⟨hl, ha⟩
        · left; exact hat_next.mp (UScalar.eq_of_val_eq (by rw [hl, hc1_pres.recv]))
        · right; exact ⟨by rw [hfl_ack]; exact ha, hat_next1 (by rw [hl, hc1_pres.recv])⟩
      · intro hsq
        rcases hcase with ⟨-, hfl⟩ | ⟨hl, -⟩
        · rcases hfl with ha | hu
          · left; rw [hfl_ack]; exact ha
          · right; rw [hfl_urg]; exact hu
        · exfalso
          have h1 := congrArg UScalar.val (hat_next.mpr hsq)
          rw [hc1_pres.recv] at hl; omega
    -- A withheld reply to a processed segment outside the window is the pacing's.
    have hthrottled : ∀ act,
        zeroWindowEmptyAck (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) = true →
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).d.throttled =
          invalidAckPaced (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
            (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act).t := by
      intro act bare
      have parts : (act == .process && twVerd row row2 seg segSpec == .outsideWindow &&
        segSpec.data.isEmpty && !segSpec.header.flags.fin) = true := bare
      have process : act = .process := by
        simp only [Bool.and_eq_true, beq_iff_eq] at parts
        exact parts.1.1.1
      subst process
      have quiet : twChallengeSuppressed row row2 seg segSpec .process = false := rfl
      show (twChallengeSuppressed row row2 seg segSpec .process ||
        twReplyPaced row row2 seg segSpec .process) = _
      rw [quiet, Bool.false_or]
      unfold twReplyPaced
      rw [parts, Bool.true_and]
      have cold : row2.incarnation.recv_cold = row.incarnation.recv_cold := hc1_pres.recv_cold
      exact TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw (row := row2)
        (fun rb' k' => by rw [cold]; exact hrmi.invalid_ack_sync h4t rb' k')
        (by rw [hc1_pres.now]; exact hnow1_lt_far) (config.receive_bytes (slotRecordId i row)) key
        (by rw [hc1_pres.now]; rfl)
    have hgate : ∀ act, SyncedActionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
        (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) act →
        ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto
          (twMkRx row row2 now1 inc dg net bytes seg segSpec rs offers act) := by
      intro act hsync
      unfold ActionOk
      simp only [twMkRx, Rx.seg, dgArrival, hph_sync, hrst_s, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, reduceCtorEq, false_and, ↓reduceIte, twVerd, twVerdW, hpaws_f]
      refine Or.inr ?_
      simp only [twMkRx, dgArrival, twVerd, twVerdW, hpaws_f, Bool.false_eq_true, ↓reduceIte] at hsync
      cases hinw : twInWin row segSpec <;> rw [hinw] at hsync
      · obtain ⟨hw0, hsy0, hsq, hurg_of⟩ := hzw_spec hinw
        simp only [hinw, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, false_and, and_false]
        split
        · exact hsync
        · refine Or.inr (Or.inr ⟨hw0, hsy0, hsq, hsync, ?_⟩)
          have paced := hthrottled act
          simpa only [twMkRx, Rx.seg, dgArrival, twVerd, twVerdW, hpaws_f, hinw,
            Bool.false_eq_true, ↓reduceIte] using paced
      · simp only [hinw, ↓reduceIte, reduceCtorEq]
        exact hsync
    have hfin_prev : segSpec.header.flags.syn = false → segSpec.header.flags.fin = true →
        finSeqOf segSpec ≠ UInt32.ofNat row.recv.next.val - 1 := by
      intro hsy hff heq
      cases hinw : twInWin row segSpec
      · obtain ⟨-, -, hsq, -⟩ := hzw_spec hinw
        rcases hsq with hsq | ⟨-, hsq⟩
        · exact fin_ne_prev_of_seq (Or.inl hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
        · exact fin_ne_prev_of_seq (Or.inr hsq) hff hsy (by rw [← htxt_s]; exact htext_le) heq
      · have hf := acceptable_false_of_finSeq_eq_prev hff hsy
          (by rw [← htxt_s]; exact htext_le) hW_le heq
        change twInWin row segSpec = false at hf
        rw [hinw] at hf; cases hf
    have hinw_or_zw : twInWin row segSpec = true ∨
        (decide (twRcvWnd row = 0) && !segSpec.header.flags.syn &&
          ((decide (segSpec.header.seq = twRcvNxt row) &&
              (segSpec.header.flags.ack || segSpec.header.flags.urg)) ||
            (decide (segSpec.header.seq = twRcvNxt row + 1) && segSpec.header.flags.ack))) = true := by
      cases hinw : twInWin row segSpec
      · right
        obtain ⟨hw0, hsy0, hsq, hurg_of⟩ := hzw_spec hinw
        rcases hsq with hsq | ⟨ha, hsq⟩
        · rcases hurg_of hsq with ha | hu
          · simp [hw0, hsy0, hsq, ha]
          · simp [hw0, hsy0, hsq, hu]
        · simp [hw0, hsy0, hsq, ha]
      · exact Or.inl rfl
    refine tw_branch_ack env hgate hfin_prev hrst_b hpaws_f hinw_or_zw sk' skl' ce'
      hce_of hce_to h2_syn h2_noack ?_
    intro hsyn_f hack_f
    obtain ⟨step, c2a, haa, hcases⟩ := h2_ack hsyn_f hack_f
    refine ⟨step, c2a, haa, hcases.imp id ?_⟩
    rintro ⟨hgo, c3, c4, c5, c6, hh, hts, hce5, htxt, -, -, -, -, -, -, -, hc'⟩
    refine ⟨hgo, c3, c4, c5, c6, hh, ?_, ?_, htxt, ?_⟩
    · rw [hacc_eq] at hts; exact hts
    · rw [hacc_eq] at hce5; exact hce5
    · rw [hacc_eq] at hc'
      exact hc'

#print axioms TcpLayerTopCloseArriveTwClassify.tw_branch_classify

end TcpLayerTopCloseArriveTwClassify
