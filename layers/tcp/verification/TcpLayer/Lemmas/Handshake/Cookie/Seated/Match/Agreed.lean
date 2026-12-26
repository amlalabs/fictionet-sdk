import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Frame.SmssLeSendMss

/-!
# The seated row's match: the agreement and the handshake segments

A cookie connection agrees on MSS only (RFC 4987 §3.6; DEVIATIONS 3): the
rebuilt <SYN> carries the cookie's MSS and no other option, the rebuilt
<SYN,ACK> this side's MSS and no other. So no window scaling, no SACK, no
Timestamps, no ECN; one SYN of ours, a <SYN,ACK> with no Window Scale; no
crossing. These are the fields of `RowMatchesInc` that read the agreement and
the handshake's SYNs, against the seated log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem Seat.r_ws (h : SEAT) : r.seg.wsValues = [] := by
  rw [h.op.synSeg]; simp [Segment.wsValues, TcpLayerCookieTrace.rebuiltSyn_options]

theorem Seat.r_sack (h : SEAT) : r.seg.hasSackPermitted = false := by
  rw [h.op.synSeg]; simp [Segment.hasSackPermitted, TcpLayerCookieTrace.rebuiltSyn_options]

theorem Seat.s_ws (h : SEAT) : s.seg.wsValues = [] := by
  rw [h.op.synAckSeg]; simp [Segment.wsValues, TcpLayerCookieTrace.rebuiltSynAck_options]

theorem Seat.ourSyns (h : SEAT) : ourSyns (seatInc inc p a r rm s sm).proto = [s.seg] := by
  rw [h.op.proto]; exact ourSyns_rs h.op.shape

theorem Seat.peerSyns (h : SEAT) : peerSyns (seatInc inc p a r rm s sm).proto = [r.seg] := by
  rw [h.op.proto]; exact peerSyns_rs h.op.shape

theorem Seat.peerSyn (h : SEAT) : peerSyn (seatInc inc p a r rm s sm).proto = some r := by
  rw [h.op.proto]; exact TcpLayerCookieTrace.peerSyn_rs h.op.shape

theorem Seat.established (h : SEAT) :
    established (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto = false := by
  rw [h.op.proto]; exact TcpLayerCookieTrace.established_rs _ h.op.shape

theorem Seat.crossing (h : SEAT) : crossingSyns (seatInc inc p a r rm s sm).proto = false := by
  rw [h.op.proto]; exact crossingSyns_rs h.op.shape

theorem seat_agreed_scaling_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .agreed_scaling_sync := by
  intro _ _
  show (accepted.agreed.scaling = conn.Scaling.On ↔ _) ∧ (accepted.agreed.scaling = conn.Scaling.On → _) ∧
    (accepted.agreed.stamps = conn.Stamps.On → _)
  rw [h.peerSyns, h.acc.scaling, h.acc.stamps, TcpLayerTopPeerWsOffered.peerWsOffered_singleton, h.r_ws]
  exact ⟨by simp, nofun, nofun⟩

theorem seat_agreed_sack_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .agreed_sack_sync := by
  intro _ _ _
  show (accepted.agreed.sack = conn.Sack.On ↔ _) ∧ (accepted.agreed.sack = conn.Sack.On → _)
  rw [h.peerSyn, h.acc.sack]
  exact ⟨by simp [h.r_sack], nofun⟩

theorem seat_repair_sack_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .repair_sack_sync :=
  fun _ hr => h.acc.repair hr

theorem seat_agreed_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .agreed_sync := by
  intro _ _
  have hsm := h.acc.sendMss
  rw [h.acc.stamps] at hsm
  show accepted.agreed.send_mss.val ≤ min a.sendMss
      (TcpEffect.deviceMss accepted.ends.network deviceMtu).val -
      (match accepted.agreed.stamps with | .On => 12 | .Off => 0) ∧
    a.rcvShift = accepted.agreed.receive_shift.val ∧ a.sndShift = accepted.agreed.send_shift.val ∧
    a.tsOk = (match accepted.agreed.stamps with | .On => true | .Off => false) ∧
    a.pawsEnabled = true ∧ (established a (seatInc inc p a r rm s sm).proto = true → _)
  rw [h.acc.stamps, h.acc.facts.ends_eq, h.op.agreedMss, h.op.agreedRcv, h.op.agreedSnd, h.op.agreedTs,
    h.op.agreedPaws, h.acc.receiveShift, h.acc.sendShift]
  exact ⟨hsm, rfl, rfl, rfl, rfl, fun he => by
    have := h.established; change established a _ = false at this
    rw [this] at he; cases he⟩

theorem seat_our_syns_ws (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .our_syns_ws := by
  have alike (lacks : Segment → Bool) : OurSynsAlike lacks (seatInc inc p a r rm s sm).proto := by
    intro _ s1 h1 s2 h2
    rw [h.ourSyns, List.mem_singleton] at h1 h2
    rw [h1, h2]
  refine ⟨alike _, fun _ _ _ => ⟨r.seg, ?_, by rw [h.r_ws]; rfl⟩, alike _, fun _ there => ?_⟩
  swap
  · rw [h.ourSyns, List.mem_singleton] at there
    rw [there]; exact h.op.shape.s_data
  rw [h.op.proto]; exact peerInitialSyn_rs h.op.shape

theorem seat_ts_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ts_sync := by
  intro _ hon
  change accepted.agreed.stamps = _ at hon
  rw [h.acc.stamps] at hon; cases hon

theorem seat_cong_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .cong_sync := by
  intro _ he
  rw [h.established] at he; cases he

theorem seat_cubic_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .cubic_sync := by
  intro _ _ active
  change accepted.cc.cubic.epoch_active = true at active
  rw [h.acc.epoch] at active; cases active

theorem seat_owed_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .owed_sync := by
  intro _ q hq
  change q ∈ owedReplies a (seatInc inc p a r rm s sm).proto at hq
  rw [h.op.proto, owedReplies_rs a h.op.shape] at hq
  cases hq

theorem seat_syn_unacked_syn_acks (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_unacked_syn_acks := by
  intro _ _ _ _ s1 hs1
  rw [h.ourSyns, List.mem_singleton] at hs1
  subst hs1
  refine ⟨TcpLayerCookieTrace.s_isSynAck h.op.shape, ?_⟩
  show s.seg.wsValues.isEmpty = true ↔ accepted.agreed.scaling = conn.Scaling.Off
  rw [h.s_ws, h.acc.scaling]
  simp

theorem seat_syn_ack_ts_stamps (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_ack_ts_stamps := by
  intro _ s1 hs1
  rw [h.ourSyns] at hs1
  simp [TcpLayerCookieTrace.s_isSynAck h.op.shape] at hs1
  subst hs1
  refine ⟨(fun hs => nomatch h.state.symm.trans hs), ?_⟩
  show (!s.seg.tsValues.isEmpty) = (match accepted.agreed.stamps with | .On => true | .Off => false)
  rw [h.op.shape.s_ts, h.acc.stamps]
  rfl

theorem seat_syn_ack_ts_offer (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_ack_ts_offer := by
  intro _ _ _ hnil
  rw [h.ourSyns] at hnil
  cases hnil

theorem seat_crossing_offers (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .crossing_offers := by
  intro _ _ hcr
  rw [h.crossing] at hcr; cases hcr

theorem seat_syn_recv_crossing_offer (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_recv_crossing_offer := by
  intro _ _ hany
  rw [h.ourSyns] at hany
  simp [TcpLayerCookieTrace.s_isInitialSyn h.op.shape] at hany

theorem seat_receive_mss_ok (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .receive_mss_ok := by
  intro _
  show accepted.agreed.receive_mss = TcpEffect.deviceMss accepted.ends.network deviceMtu
  rw [h.acc.facts.ends_eq]; exact h.acc.receiveMss

/-- A cookie connection opens its congestion state with its send MSS (`Congestion::opened`). -/
theorem seat_smss_le_send_mss (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .smss_le_send_mss :=
  TcpLayerTopFrame.smss_le_send_mss_of_eq (by exact h.acc.congestionMss)

/-- A cookie connection agrees no Timestamps, and its send MSS is at most the device MSS. -/
theorem seat_device_mss_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .device_mss_sync := by
  intro _
  have hsm := h.acc.sendMss
  show accepted.agreed.send_mss.val + (match accepted.agreed.stamps with | .On => 12 | .Off => 0) ≤
    (TcpEffect.deviceMss accepted.ends.network deviceMtu).val
  rw [h.acc.stamps] at hsm ⊢
  rw [h.acc.facts.ends_eq]
  simp only at hsm ⊢
  omega

theorem seat_syn_probe_unanswered (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_probe_unanswered :=
  fun _ _ => h.acc.probeAnswered

theorem seat_probe_at_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .probe_at_sync :=
  TcpLayerTopFrame.probeAt_far h.acc.probeAt (fun _ _ => by
    rw [h.op.proto]
    have hs : (sndState (seatInc inc p a r rm s sm).agreed [.received r]).synAcked = false := by
      simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
    have hr : probeLatched (seatInc inc p a r rm s sm).agreed [.received r] = false := by
      simp [probeLatched, withPrefix, withPrefixAux]
    rw [show [Event.received r, Event.sent s] = [.received r] ++ [.sent s] from rfl,
      probeLatched_snoc]
    simp [hr, hs])

theorem seat_syn_ack_peer_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .syn_ack_peer_sync :=
  fun _ _ _ => ⟨r, h.peerSyn, h.rnext_u32⟩

theorem seat_ecn_setup_syn_ack (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ecn_setup_syn_ack := by
  intro _ hon
  change accepted.agreed.ecn = _ at hon
  rw [h.ecnOff] at hon; cases hon

theorem seat_unsent_syn_no_syns (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .unsent_syn_no_syns := by
  intro _ heq
  change sent.val = start.val at heq
  have := h.sentVal; omega

private theorem lastSend_no_sent (prof : RtoProfile) (a' : Agreed) (tr : List (Entry Msg))
    (y' : UInt32) (hno : ∀ e ∈ tr, match e with | .sent _ _ => False | _ => True) :
    lastSend prof a' tr y' = none := by
  unfold lastSend
  apply TcpLayerCookieTrace.foldl_inv (fun o => o = none) _ none _ rfl
  intro pe hpe acc hacc
  have hmem := hno _ (TcpLayerCookieTrace.prefixes_mem hpe)
  obtain ⟨pre, e⟩ := pe
  subst hacc
  cases e with
  | sent _ _ => exact hmem.elim
  | rtt _ _ => rfl
  | received _ _ => simp
  | _ => rfl

theorem seat_retrans_timer_ge_lastSend (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .retrans_timer_ge_lastSend := by
  intro _ hne _ t0 r0 hls
  have hsplit : entries (seatInc inc p a r rm s sm).log =
      (entries inc.log ++ [Entry.received r rm]) ++ [Entry.sent s sm] := by
    rw [seatInc_entries]; simp
  change lastSend tcpEndpointConfig.rto a (entries (seatInc inc p a r rm s sm).log)
    (UInt32.ofNat start.val) = some (t0, r0) at hls
  rw [hsplit] at hls
  unfold lastSend at hls
  rw [TcpLayerCookieTrace.prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil] at hls
  dsimp only at hls
  split at hls
  · cases hls
    have ht0 : s.t = eff.val := h.op.synAckAt.trans h.op.ackAt
    have hr0 : (rtoAfter tcpEndpointConfig.rto a (entries inc.log ++ [Entry.received r rm])).rto = 1000 := by
      rw [TcpLayerTopHandshakeArriveListenSyn.rtoAfter_listen_syn _ _ h.op.clean.2.2.1 r rm]
      rfl
    rw [ht0, hr0]
    have hsat : (seatRow accepted ackOwed start sent eff).timers.retransmit.val =
        min (eff.val + 1000) 18446744073709551615 := by
      change (core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted)).val = _
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, h.acc.rto, seq.FAR_val]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by simp [U64.max, U64.numBits]
      rw [hmax]
      omega
    have hlt : (seatRow accepted ackOwed start sent eff).timers.retransmit.val ≠ 18446744073709551615 := by
      intro heq
      exact hne (UScalar.eq_of_val_eq (heq.trans seq.FAR_val.symm))
    have hval : (seatRow accepted ackOwed start sent eff).timers.retransmit.val = eff.val + 1000 := by
      omega
    rw [hval]
    exact le_of_eq (by push_cast; rfl)
  · have hnone : lastSend tcpEndpointConfig.rto a (entries inc.log ++ [Entry.received r rm])
        (UInt32.ofNat start.val) = none := by
      apply lastSend_no_sent
      intro e he
      rcases List.mem_append.mp he with he | he
      · have hok := h.op.clean.2.2.1 _ he
        cases e <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk]
      · simp only [List.mem_singleton] at he; subst he; trivial
    unfold lastSend at hnone
    rw [hnone] at hls
    cases hls

theorem seat_last_send_rto (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .last_send_rto := by
  intro _ he
  rw [h.established] at he; cases he

end TcpLayerCookieSeatedPremises
