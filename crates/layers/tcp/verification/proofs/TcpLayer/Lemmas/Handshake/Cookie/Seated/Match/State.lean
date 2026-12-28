import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Row.Reads.KeepAliveSynAcked
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Log
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers

/-!
# The seated row's match: send state, liveness, RTO and ECN

The remaining state functions of the seated log `[.received r, .sent s]`
(RFC 4987 §3.6) read against the seated row: the send variables (ISS,
SND.UNA, SND.NXT from the rebuilt <SYN,ACK>, SND.MAX.WND from the rebuilt
<SYN>'s window, no window adopted yet: RFC 9293 §3.10.7.2), no keep-alive
or probe (RFC 9293 §3.8.4, §3.8.6.1), the initial RTO (RFC 6298 §2.1), no
ECN (DEVIATIONS 3), and the rebuilt <SYN> acknowledged by the rebuilt
<SYN,ACK>.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopRowReads (lastKeepAliveTime_of_synAcked_false)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem wnd_rs (a : Agreed) (sh : TcpLayerCookieTrace.Shape r s y) :
    (sndState a [.received r, .sent s]).wnd = none := by
  rw [show [Event.received r, .sent s] = [.received r] ++ [.sent s] from rfl,
    TcpLayerCookieTrace.sndState_snoc', TcpLayerCookieTrace.sndState_r]
  unfold sndStep
  simp [SndState.init, keepAliveForm, sh.s_flags, Cookie.synAckOnly, Segment.isSyn]

theorem seat_snd_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .snd_sync := by
  intro _ _
  dsimp only
  rw [h.op.proto]
  obtain ⟨hiss, huna, hnxt, hsa⟩ :=
    TcpLayerCookieTrace.sndState_rs (seatInc inc p a r rm s sm).agreed h.op.shape
  have hmw := maxWnd_rs (seatInc inc p a r rm s sm).agreed h.op.shape
  have hwnd := wnd_rs (seatInc inc p a r rm s sm).agreed h.op.shape
  have hps := TcpLayerCookieTrace.peerSyn_rs h.op.shape
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hiss, ← h.iss_u32]; rfl
  · rw [huna, ← h.iss_u32]; rfl
  · rw [hnxt, ← h.sent_u32]; rfl
  · rw [hsa]; show false = decide (start.val < start.val); simp
  · rw [hmw]
    show r.seg.header.window.toNat = accepted.send.max_window.val
    rw [h.acc.maxWindow, h.op.synSeg]
    show y.seg.header.window.toNat = sg.window.val
    rw [h.op.ackSeg.window]
    exact UInt16.toNat_ofNat_of_lt' (by simpa using sg.window.hBounds)
  · intro _ wl1 wl2 wnd hw
    rw [hwnd] at hw; cases hw
  · intro _ ps hp _
    rw [hps] at hp
    obtain rfl := Option.some.inj hp
    refine ⟨h.acc.wl1, ?_, h.irs_u32.symm⟩
    show UInt32.ofNat start.val = initialWl2 r (UInt32.ofNat start.val)
    simp [initialWl2, h.op.synPassive]

/-- The confirmation is taken after the rebuilt <SYN,ACK>: at the seat no edge is offered. -/
theorem seat_edge_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .edge_sync := by
  intro _ _
  rw [h.op.proto, wnd_rs (seatInc inc p a r rm s sm).agreed h.op.shape]
  refine .of_unset ?_ h.acc.edge (h.acc.taken.trans (by decide)) le_rfl
  rw [show [Event.received r, .sent s] = [.received r] ++ [.sent s] from rfl,
    TcpLayerEdge.maxOfferedEdge_not_received (fun _ same => by cases same),
    TcpLayerEdge.maxOfferedEdge_no_syn rfl]

theorem seat_alive_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .alive_sync := by
  intro _
  have hka : lastKeepAliveTime (seatInc inc p a r rm s sm).agreed (entries (seatInc inc p a r rm s sm).log) = none := by
    refine lastKeepAliveTime_of_synAcked_false _ _ ?_
    change (sndState _ (seatInc inc p a r rm s sm).proto).synAcked = false
    rw [h.op.proto]
    exact (TcpLayerCookieTrace.sndState_rs _ h.op.shape).2.2.2
  have hpa : probesAnswered (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto =
      false := by
    rw [h.op.proto]
    simp [probesAnswered, TcpLayerCookieTrace.withPrefix_rs, isEffProbe, h.op.shape.s_data, h.op.shape.s_flags, Cookie.synAckOnly]
  have hrt : r.t = eff.val := h.op.synAt.trans h.op.ackAt
  refine ⟨?_, fun _ => ⟨?_, ?_, ?_⟩, fun _ => ?_, fun _ t0 ht0 => ?_,
    .of_ineligible (by rw [h.state]; rfl)⟩
  · show accepted.probes_unanswered.val ≤ _
    rw [h.acc.probes]; exact Nat.zero_le _
  · intro x hx
    rw [h.op.proto, rxs_rs] at hx
    simp at hx; obtain ⟨rfl, -⟩ := hx
    show x.t ≤ accepted.last_heard.val
    rw [h.acc.lastHeard, hrt]
  · intro x hx
    rw [h.op.proto, rxs_rs] at hx
    simp at hx; obtain ⟨rfl, -⟩ := hx
    show x.t ≤ accepted.keep_alive_from.val
    rw [h.acc.keepAliveFrom, hrt]
  · intro t0 ht0; rw [hka] at ht0; cases ht0
  · rw [hpa]
    show (accepted.send.window = 0#u64 ∧ accepted.probe_answered = conn.Answered.Yes) ↔ false = true
    rw [h.acc.probeAnswered]; simp
  · rw [hka] at ht0; cases ht0

theorem seat_rto_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .rto_sync := by
  intro _
  dsimp only
  have hest : established (seatInc inc p a r rm s sm).agreed
      (proj (entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm])) = false := by
    rw [List.append_assoc, TcpLayerCookieTrace.proj_append',
      show proj (entries inc.log) = [] from h.op.clean.1]
    exact TcpLayerCookieTrace.established_rs _ h.op.shape
  have hsnoc : rtoAfter tcpEndpointConfig.rto (seatInc inc p a r rm s sm).agreed
      (entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm]) =
      rtoAfter tcpEndpointConfig.rto (seatInc inc p a r rm s sm).agreed
        (entries inc.log ++ [Entry.received r rm]) := by
    unfold rtoAfter
    rw [TcpLayerCookieTrace.prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold rtoStep
    dsimp only
    rw [hest]
    simp only [Bool.and_false, Bool.false_and]
    rfl
  rw [seatInc_entries, show entries inc.log ++ [Entry.received r rm, Entry.sent s sm] =
    entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm] by simp]
  refine TcpLayerRtoWhole.stored_kept hsnoc (by simp [Entry.isRtt]) ?_
  rw [TcpLayerTopHandshakeArriveListenSyn.wholeRto_listen_syn _ _ h.op.clean.2.2.1 r rm,
    TcpLayerTopHandshakeArriveListenSyn.rtoAfter_listen_syn _ _ h.op.clean.2.2.1 r rm]
  show _ ≤ ((accepted.rtt.rto.val : Nat) : Rat) ∧ accepted.rtt.short_syn_timeout = false ∧
    ((accepted.rtt.rto.val : Nat) : Rat) ≤ _
  rw [h.acc.rto, h.acc.shortSyn]
  exact ⟨by simp [tcpEndpointConfig], rfl, by simp [tcpEndpointConfig]⟩

theorem seat_unacked_rx_le (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .unacked_rx_le := by
  intro _
  refine ⟨fun hs => absurd (h.state.symm.trans hs) (by nofun), fun idx rx q hlt hidx _ _ hnack => ?_⟩
  exfalso
  change idx < (seatInc inc p a r rm s sm).proto.length at hlt
  change (seatInc inc p a r rm s sm).proto[idx]? = some _ at hidx
  have hp := h.op.proto
  rw [hp] at hlt hidx
  have h0 : idx = 0 := by
    rcases idx with _ | _ | _
    · rfl
    · simp at hidx
    · simp at hlt
  subst h0
  simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
  subst hidx
  have hk := hnack 1 s (by omega) (by rw [hp]; simp) (by rw [hp]; rfl)
  rw [hp] at hk
  rw [show ([Event.received r, Event.sent s] : List Event).take 0 = [] from rfl,
    acksRx_rs _ h.op.shape h.op.synAccepted h.op.synQueued h.synAck_ack] at hk
  cases hk

end TcpLayerCookieSeatedPremises
