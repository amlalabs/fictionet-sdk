import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingLastAck

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)

variable {M Bf Rn Rw Ow : Type}

/-- **LAST-ACK -> CLOSED, the public arrival** (RFC 9293 §3.10.7.4, fifth
check, LAST-ACK STATE: "If our FIN is now acknowledged, delete the TCB,
enter the CLOSED state, and return."): the selected LAST-ACK row, no timer
due at the arrival clock, and an arrival whose in-range ACK acknowledges our
FIN (`FinAckedRun`). The endpoint log of the received entry and the ACK's
reactions (`FinAckedLog`) is the receive obligation of the processed
segment. -/
theorem lastAck_fin_acked
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (acked : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now))
    (log : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          FinAckedLog config.receive_bytes key net dst inc x rsE
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩ := selected.active
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [state]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  -- addresses, ports, the record
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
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
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  -- the native run and the endpoint log
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    acked dg src dst net bytes decoded sg harrival
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    log cs inc hact dg src dst net bytes decoded sg segSpec harrival hrec_net
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  -- the row's send facts
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows.syn_una_iss_sync i row hslot h4t).2
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  -- the record is established, LAST-ACK, with the peer's FIN taken
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hrmi.state_sync h4t
  rw [state] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  -- the open-row facts
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hrmi
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hinc_last hrmi hco)
  -- the log after the arrival
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hrmi state hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin.window_range hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row) hrmi.in_names inc hinc_mem)
  have hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := quiet
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb.time_wait_only i row hslot (by simp [ClosingTimerInactive, state])).2]
    exact fun h => Bool.false_ne_true h.2
  obtain ⟨rows_final, es, htake, hrel', hat, htime⟩ :=
    lastAck_close_take_general_ticked mem laws config key now now1 b rel hR hRows hNb hDue hact
      hcs_eq state hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port
      hrem_port hnet_pair hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1
      htw1 hws1 hrsE htrk hno1 sy (dgCeBit dg) hdec hseg hign_seg hfind hsame hwake htw env hlift
      hin hfin hrst hchecks hsyn hack_flag reply hrun
  have harr : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s
      { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
      haddr hnet hbytes hsy hce (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  exact ⟨.Done, _, harr, trivial,
    Or.inl ⟨es, hrel', hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms lastAck_fin_acked

end TcpLayerTopCloseArriveClosingLastAck
