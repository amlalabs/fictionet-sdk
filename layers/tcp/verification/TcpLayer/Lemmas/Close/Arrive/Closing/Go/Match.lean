import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields
/-! # The match of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoMatch`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check, CLOSING and LAST-ACK: "Ignore the segment text."

On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the row `c2`,
the processed row `c'` is `c2` but for the fields the receive tail sets
(`TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`), and `c2` is the old
row `c` but for the ACK stage's writes
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`).
The record's new last log is `procInc inc (.received x m :: es)`, `es` the
reaction entries (`ReactEntry`).

* `CloseGoKeep`, `close_go_keep`: the parts of `c'` that are `c`'s (the
  sequence numbers but SND.UNA, the FIN, the receive side, the clock, the
  ends, the Agreed, the settings and the generation), and the ACK window the
  ACK stage records. `c'` is in CLOSING, LAST-ACK or TIME-WAIT.
* `phase_snoc_synchronized`: a synchronized log stays synchronized after a
  received segment without SYN.
* `close_go_log_fields` (`CloseGoLogFields`): the fields of `RowMatchesInc`
  that read the log through observers a received segment without SYN and
  the reaction entries keep, or that say nothing in CLOSING, LAST-ACK and
  TIME-WAIT, for `c'` against the new last log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoMatch

section Keep

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The parts of the processed CLOSING or LAST-ACK row that are the old row's,
and the ACK window the ACK stage records. -/
structure CloseGoKeep (c c' : conn.Conn B E) (sg : arrive.Seg) : Prop where
  state : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait
  iss : c'.send.iss = c.send.iss
  max : c'.send.max = c.send.max
  una_ge : c.send.una.val ≤ c'.send.una.val
  una_le : c'.send.una.val ≤ c'.send.max.val
  fin : c'.send.fin = c.send.fin
  recv : c'.recv = c.recv
  now : c'.now = c.now
  ends : c'.ends = c.ends
  agreed : c'.agreed = c.agreed
  nagle : c'.nagle = c.nagle
  idle : c'.idle = c.idle
  opened : c'.opened = c.opened
  keep_alive_ms : c'.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : c'.user_timeout_ms = c.user_timeout_ms
  generation : c'.generation = c.generation
  tos : c'.tos = c.tos
  hop_limit : c'.hop_limit = c.hop_limit
  settings : c'.settings = c.settings
  has_rx_ack_window : c'.has_rx_ack_window = true
  last_rx_ack_window : c'.last_rx_ack_window = sg.window
  recv_buffer : c'.recv_buffer = c.recv_buffer
  early : c'.early = c.early
  recv_cold : c'.recv_cold = { c.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at }
  /-- The row stays in CLOSING or LAST-ACK unless the ACK covers our FIN in
  CLOSING (RFC 9293 section 3.10.7.4: "enter the TIME-WAIT state"). -/
  stays : c'.state ≠ .TimeWait → c'.state = c.state
  to_tw : c'.state = .TimeWait → c.state = .Closing
  /-- The ACK covers our FIN exactly when the row enters TIME-WAIT (a LAST-ACK row whose FIN
  is acknowledged closes, which `Go` excludes). -/
  fin_acked : ∀ at' : U64, c.send.fin = .Sent at' → (at'.val < c'.send.una.val ↔ c'.state = .TimeWait)
  tw_fin_sent : c'.state = .TimeWait → ∃ at' : U64, c.send.fin = .Sent at'
  /-- Entering TIME-WAIT stops the retransmission timer. -/
  tw_retransmit : c'.state = .TimeWait → c'.timers.retransmit = seq.FAR
  repair : c'.congestion.repair = c.congestion.repair

/-- **What the processed CLOSING or LAST-ACK row keeps** (see `CloseGoKeep`),
for any segment the ACK check takes: acceptable, or outside the window with
the zero-window allowance (RFC 9293 section 3.10.7.4, first check: "special
allowance should be made to accept valid ACKs"), and a FIN on a row the ACK
moved to TIME-WAIT too (eighth check, TIME-WAIT STATE: "Restart the 2 MSL
time-wait timeout"), from `TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any`. -/
theorem close_go_keep_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    CloseGoKeep c c' sg := by
  obtain ⟨-, hst2, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, hrecv2, hshape, hrc, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨hsend, hstate, hgen, hiss, hmax, hge, hle⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', _, hout, hin2, _, _, _, _, _, _, _, _, _, ackRepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, -, -, -, -, a_now, a_ends, a_agreed, -, -, a_nagle,
    a_idle, -, -, -, -, a_opened, -, -, -, -, a_kam, a_utm, -, -, -, a_gen, a_tos, a_hop, -, a_rc, -,
    -, a_settings, -, -, -, -, -, -, -, -, -, -, -, a_has, a_last, a_fa⟩ := hin2 hrange
  have a_fin : c2.send.fin = c.send.fin ∧ (c2.state ≠ .TimeWait → c2.state = c.state) ∧
      (c2.state = .TimeWait → c.state = .Closing) ∧
      (∀ at' : U64, c.send.fin = .Sent at' →
        (at'.val < (if c.send.una.val < ack.val then ack.val else c.send.una.val) ↔
          c2.state = .TimeWait)) ∧
      (c2.state = .TimeWait → ∃ at' : U64, c.send.fin = .Sent at') ∧
      (c2.state = .TimeWait → c2.timers.retransmit = seq.FAR) := by
    obtain ⟨hF, hT⟩ := a_fa
    have notTw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, hs, -, -, -, hf, -⟩ := hF hfa
      refine ⟨hf, fun _ => hs, fun htw => absurd (hs.symm.trans htw) notTw, fun at' hfs => ?_,
        fun htw => absurd (hs.symm.trans htw) notTw, fun htw => absurd (hs.symm.trans htw) notTw⟩
      rw [hfs] at hfa
      simp only [decide_eq_false_iff_not] at hfa
      exact ⟨fun h => absurd h hfa, fun htw => absurd (hs.symm.trans htw) notTw⟩
    · obtain ⟨-, hC, hL, -⟩ := hT hfa
      rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' => exact hcwfin h at' hcf
        | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨-, hs, -, -, -, -, hf, -, hrtf, -⟩ := hC h
        refine ⟨hf, fun hne => absurd hs hne, fun _ => h, fun at' hfs => ?_, fun _ => ?_,
          fun _ => hrtf⟩
        · rw [hfs] at hfa
          simp only [decide_eq_true_eq] at hfa
          exact ⟨fun _ => hs, fun _ => hfa⟩
        · cases hcf : c.send.fin with
          | Sent at' => exact ⟨at', rfl⟩
          | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨hdrop, -⟩ := hL h
        cases hdrop
  have hrecv : c'.recv = c2.recv := by rw [hshape]
  have hnow : c'.now = c2.now := by rw [hshape]
  have hends : c'.ends = c2.ends := by rw [hshape]
  have hagreed : c'.agreed = c2.agreed := by rw [hshape]
  have hnagle : c'.nagle = c2.nagle := by rw [hshape]
  have hidle : c'.idle = c2.idle := by rw [hshape]
  have hopened : c'.opened = c2.opened := by rw [hshape]
  have hkam : c'.keep_alive_ms = c2.keep_alive_ms := by rw [hshape]
  have hutm : c'.user_timeout_ms = c2.user_timeout_ms := by rw [hshape]
  have htos : c'.tos = c2.tos := by rw [hshape]
  have hhop : c'.hop_limit = c2.hop_limit := by rw [hshape]
  have hsettings : c'.settings = c2.settings := by rw [hshape]
  have hhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have hlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  have hrb : c'.recv_buffer = c2.recv_buffer := by rw [hshape]
  have hea : c'.early = c2.early := by rw [hshape]
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack
    sack_len hgo
  refine ⟨by rw [hstate]; exact hst2, hiss, hmax, hge, hle, by rw [hsend]; exact a_fin.1,
    hrecv.trans hrecv2, hnow.trans a_now, hends.trans a_ends, hagreed.trans a_agreed,
    hnagle.trans a_nagle, hidle.trans a_idle, hopened.trans a_opened, hkam.trans a_kam,
    hutm.trans a_utm, hgen, htos.trans a_tos, hhop.trans a_hop, hsettings.trans a_settings,
    hhas.trans a_has, hlast.trans a_last, hrb.trans storage.1, hea.trans storage.2,
    by rw [hrc, a_rc], fun hne => ?_, fun htw => ?_, fun at' hf => ?_, fun htw => ?_, fun htw => ?_,
    by rw [hshape]; exact ackRepair⟩
  · rw [hstate] at hne ⊢; exact a_fin.2.1 hne
  · rw [hstate] at htw; exact a_fin.2.2.1 htw
  · have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [hsend, a_una]; split <;> rfl
    rw [hu, hstate]; exact a_fin.2.2.2.1 at' hf
  · rw [hstate] at htw; exact a_fin.2.2.2.2.1 htw
  · rcases htm with ⟨hrt', -⟩ | ⟨-, hrtF, -⟩
    · rw [hstate] at htw; rw [hrt']; exact a_fin.2.2.2.2.2 htw
    · exact hrtF

#print axioms close_go_keep_any

/-- **What the processed CLOSING or LAST-ACK row keeps** (see `CloseGoKeep`):
`close_go_keep_any` for an acceptable segment. -/
theorem close_go_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (_hnotw : s.header.flags.fin = false ∨ c2.state ≠ .TimeWait) :
    CloseGoKeep c c' sg :=
  close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack (Or.inl hverd) hgo hrun

#print axioms close_go_keep

end Keep

section Phase

/-- The acknowledgment of our SYN stays recorded after a received segment. -/
theorem synAcked_snoc_rx (a : Agreed) (p : List Event) (x : Rx)
    (h : (sndState a p).synAcked = true) :
    (sndState a (p ++ [.received x])).synAcked = true := by
  have e := (TcpLayerTopDataGeneralGoAckObs.observers_after a p x [] (fun _ h => by cases h)).1
  rw [List.append_nil] at e
  rw [e]
  unfold sndStep
  dsimp only
  split
  · simp [h]
  · split <;> exact h

/-- A synchronized log stays synchronized after a received segment without
SYN: the peer's SYN, our FIN and the acknowledgment of our SYN stay as they
were. -/
theorem phase_snoc_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (hph : phase a p = .synchronized) :
    phase a (p ++ [.received x]) = .synchronized := by
  obtain ⟨hps, -, -, -, hof, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  have hcase : established a p = true ∨ ((peerSyn p).isSome && (ourFinSeq p).isSome) = true := by
    unfold phase at hph
    by_cases h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    · exact Bool.or_eq_true_iff.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hph
      split at hph
      · cases hph
      · split at hph <;> cases hph
  unfold phase
  rcases hcase with h | h
  · have hest : established a (p ++ [.received x]) = true := by
      unfold established at h ⊢
      rw [hps]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨h1, synAcked_snoc_rx a p x h2⟩
    simp [hest]
  · rw [hps, hof]; simp [h]

#print axioms phase_snoc_synchronized

end Phase

section Log

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The fields of `RowMatchesInc` of the processed CLOSING or LAST-ACK row that
`close_go_log_fields` proves. -/
structure CloseGoLogFields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  in_names : Fld.in_names.holds lwB lwE l nm row inc
  pair_eq : Fld.pair_eq.holds lwB lwE l nm row inc
  receive_mss_ok : Fld.receive_mss_ok.holds lwB lwE l nm row inc
  sent_le_now : Fld.sent_le_now.holds lwB lwE l nm row inc
  fin_sent_iff : Fld.fin_sent_iff.holds lwB lwE l nm row inc
  no_abort_call : Fld.no_abort_call.holds lwB lwE l nm row inc
  fin_called_iff : Fld.fin_called_iff.holds lwB lwE l nm row inc
  settings_sync : Fld.settings_sync.holds lwB lwE l nm row inc
  path_room : Fld.path_room.holds lwB lwE l nm row inc
  our_syns_ws : Fld.our_syns_ws.holds lwB lwE l nm row inc
  syn_unacked_syn_acks : Fld.syn_unacked_syn_acks.holds lwB lwE l nm row inc
  not_ended : Fld.not_ended.holds lwB lwE l nm row inc
  not_awaiting_rst : Fld.not_awaiting_rst.holds lwB lwE l nm row inc
  not_pending_abort : Fld.not_pending_abort.holds lwB lwE l nm row inc
  no_owed_rst : Fld.no_owed_rst.holds lwB lwE l nm row inc
  listening_eq : Fld.listening_eq.holds lwB lwE l nm row inc
  phase_eq : Fld.phase_eq.holds lwB lwE l nm row inc
  live_sync : Fld.live_sync.holds lwB lwE l nm row inc
  agreed_scaling_sync : Fld.agreed_scaling_sync.holds lwB lwE l nm row inc
  agreed_sack_sync : Fld.agreed_sack_sync.holds lwB lwE l nm row inc
  repair_sack_sync : Fld.repair_sack_sync.holds lwB lwE l nm row inc
  agreed_sync : Fld.agreed_sync.holds lwB lwE l nm row inc
  rx_ack_window_sync : Fld.rx_ack_window_sync.holds lwB lwE l nm row inc
  fin_in_closing : Fld.fin_in_closing.holds lwB lwE l nm row inc
  unsent_syn_no_syns : Fld.unsent_syn_no_syns.holds lwB lwE l nm row inc
  ecn_setup_syn_ack : Fld.ecn_setup_syn_ack.holds lwB lwE l nm row inc
  listen_sync : Fld.listen_sync.holds lwB lwE l nm row inc
  syn_sent_syns : Fld.syn_sent_syns.holds lwB lwE l nm row inc
  syn_recv_passive : Fld.syn_recv_passive.holds lwB lwE l nm row inc
  syn_recv_reopened : Fld.syn_recv_reopened.holds lwB lwE l nm row inc
  syn_recv_not_resumed : Fld.syn_recv_not_resumed.holds lwB lwE l nm row inc
  syn_recv_listen_carried : Fld.syn_recv_listen_carried.holds lwB lwE l nm row inc
  syn_unacked_no_text : Fld.syn_unacked_no_text.holds lwB lwE l nm row inc
  early_fin_below_edge : Fld.early_fin_below_edge.holds lwB lwE l nm row inc
  syn_unacked_fin_sent : Fld.syn_unacked_fin_sent.holds lwB lwE l nm row inc
  syn_ack_ts_stamps : Fld.syn_ack_ts_stamps.holds lwB lwE l nm row inc
  syn_sent_edge : Fld.syn_sent_edge.holds lwB lwE l nm row inc
  syn_ack_ts_offer : Fld.syn_ack_ts_offer.holds lwB lwE l nm row inc
  syn_ack_peer_sync : Fld.syn_ack_peer_sync.holds lwB lwE l nm row inc
  rx_urgent_sync : Fld.rx_urgent_sync.holds lwB lwE l nm row inc
  rx_urgent_floor : Fld.rx_urgent_floor.holds lwB lwE l nm row inc

/-- **The log-observer fields of the processed CLOSING or LAST-ACK row**
(`CloseGoLogFields`), CLOSING -> TIME-WAIT included, against the record's new
last log, for any call log `l'` that extends `l`. Any segment the ACK check takes: an
acceptable one owes nothing new, one outside the window with the zero-window allowance owes an
ACK (`ended_and_owed_snoc_process_outside`), never a reset. -/
theorem close_go_log_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l r : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsyn_una : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) (hsyns : ourSyns inc.proto ≠ []) :
    CloseGoLogFields lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by
    rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnss' : c'.state ≠ .SynSent := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnsr' : c'.state ≠ .SynReceived := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hoff : ∀ f : Fld, f.offIn c'.state = true → f.holds lwB lwE (l ++ r) nm c'
      (procInc inc (Entry.received x m :: es)) := fun f h => f.off_holds h
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hentries : entries (procInc inc (Entry.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by
    rw [procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := env.phase
  have hph1 := phase_snoc_synchronized inc.agreed inc.proto x hno_syn hphase
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  -- an acceptable segment owes nothing new; one outside the window owes an ACK, not a reset
  have hlogEnd : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed
        (inc.proto ++ [.received x]) := by
    rcases hverd with hv | ⟨hv, -⟩
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (hacc.trans hv) hphase hm.not_ended
      refine ⟨h1, h2, fun o => ?_⟩
      rw [h4]
      exact hm.no_owed_rst o
    · obtain ⟨h1, h2, -, h4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (hacc.trans hv) hphase hm.not_ended
      refine ⟨h1, h2, fun o ho => ?_⟩
      rw [h4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hm.no_owed_rst o ho
      · simp at ho
  obtain ⟨-, -, o_fin, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  obtain ⟨-, -, -, -, -, -, -, -, o_pss, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨g_settings, g_abort, g_closecall, g_mss, -, -, -⟩ :=
    go_log (row' := c') (es := Entry.received x m :: es) hm
      (fun e he => by
        rcases List.mem_cons.mp he with h | h
        · exact Or.inl ⟨x, m, h⟩
        · exact burstEntry_of_react (hes e h))
      hft hft' hnss' hnsr' k.nagle (by rw [k.settings]) (by rw [k.settings]) k.user_timeout_ms
      k.keep_alive_ms (by rw [k.settings]) k.tos k.hop_limit k.opened (by rw [k.agreed]) k.fin
  have hrfin' : c'.recv.fin = true := by rw [k.recv]; exact hrfin
  refine
    { in_names := ?_, pair_eq := ?_, receive_mss_ok := ?_, sent_le_now := ?_,
      fin_sent_iff := ?_, no_abort_call := g_abort, fin_called_iff := fun _ => g_closecall,
      settings_sync := g_settings, path_room := ?_, our_syns_ws := ?_, syn_unacked_syn_acks := ?_,
      not_ended := ?_,
      not_awaiting_rst := ?_, not_pending_abort := ?_, no_owed_rst := ?_, listening_eq := ?_,
      phase_eq := ?_, live_sync := ?_, agreed_scaling_sync := ?_,
      agreed_sack_sync := fun _ _ _ => by
        rw [k.agreed, hproto,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.peerSyn
            (fun p _ => TcpLayerTopInv.peerSyn_snoc_nonRx_keep p _ (fun _ h => by cases h)) _ _ hws,
          TcpLayerTopDataGeneralGoAdvRow.cwnd_list TcpProtoSpec.ourSyns
            (fun p _ => TcpLayerTopInv.ourSyns_snoc_nonSent_keep p _ (fun _ h => by cases h)) _ _ hws,
          hpeer1, hours]
        exact hm.agreed_sack_sync hft hnss
          (by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'),
      repair_sack_sync := fun _ => by rw [k.repair, k.agreed]; exact hm.repair_sack_sync hft,
      agreed_sync := ?_,
      rx_ack_window_sync := ?_, fin_in_closing := ?_, unsent_syn_no_syns := ?_,
      ecn_setup_syn_ack := ?_,
      listen_sync := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_sent_syns := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_passive := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_reopened := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_not_resumed := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_recv_listen_carried := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      early_fin_below_edge := fun _ h => (by rw [hrfin'] at h; cases h),
      syn_sent_edge := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_ts_offer := TcpLayerTopInv.syn_ack_ts_offer_of_ourSyns_ne
        (by rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]; exact hsyns),
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_live hm hft
        (by rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h') (by rw [k.agreed])
        (by rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hours]),
      syn_unacked_fin_sent := fun _ hu _ => by
        have hu0 : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
          have h1 := k.una_ge
          have h2 := env.iss_le_una
          have h3 : c'.send.una.val = c'.send.iss.val := by rw [hu]
          rw [k.iss] at h3
          omega)
        have hcl : c.state = .FinWait1 ∨ c.state = .Closing := by
          rcases hsyn_una hu0 with h | h | h | h <;> rcases hst with h' | h' | h' <;> rw [h] at h' <;>
            first | exact Or.inr h | exact Or.inl h | cases h'
        rw [k.fin]; exact hm.syn_unacked_fin_sent hft hu0 hcl,
      syn_unacked_no_text := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      syn_ack_peer_sync := hoff _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl),
      rx_urgent_sync := fun _ _ h => (by rw [hrfin'] at h; cases h),
      rx_urgent_floor := fun _ _ h => (by rw [hrfin'] at h; cases h) }
  · change nm ∈ names (toHostLog (l ++ r))
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    exact Or.inl hm.in_names
  · change HasFourTuple c'.state → endsToPair c'.ends = inc.pair
    intro _
    rw [k.ends]
    exact hm.pair_eq hft
  · intro _; exact g_mss
  · change ∀ t, c'.now.val ≤ t → bytesSent (procInc inc (Entry.received x m :: es)).proto t =
      bytesSent (procInc inc (Entry.received x m :: es)).proto c'.now.val
    intro t ht
    rw [hproto, o_bytes, o_bytes, k.now]
    exact hm.sent_le_now t (by rwa [k.now] at ht)
  · intro _
    rw [k.fin, hproto, o_fin]
    exact hm.fin_sent_iff hft
  · dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · exact hm.path_room e hn t n hmtu
      · rw [List.mem_singleton] at hn
        subst e
        rcases hmtu with hm' | hm' <;> cases hm'
    · obtain ⟨t', rfl⟩ := hws e hn
      rcases hmtu with hm' | hm' <;> cases hm'
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    exact hm.our_syns_ws
  · dsimp only [Fld.holds]
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws,
      TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hcrossing, hours]
    intro _ hu _ hnc s hs
    rw [k.agreed]
    have hu0 : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have h1 := k.una_ge
      have h2 := env.iss_le_una
      have h3 : c'.send.una.val = c'.send.iss.val := by rw [hu]
      rw [k.iss] at h3
      omega)
    exact hm.syn_unacked_syn_acks hft hu0
      (by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h') hnc s hs
  · change ended (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.ended_cwnd _ _ hws]
    exact hlogEnd.1
  · change awaitingRstClose (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, TcpLayerTopDataGeneralGoAdvRow.awaitingRstClose_cwnd _ _ hws]
    exact hlogEnd.2.1
  · change pendingAbort (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = false
    rw [hproto, hagreed]
    exact TcpLayerTopDataGeneralGoAdvRow.pendingAbort_rx_cwnd _ _ _ _ hws
  · change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies
      (procInc inc (Entry.received x m :: es)).agreed (procInc inc (Entry.received x m :: es)).proto
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws]
    exact hlogEnd.2.2
  · change listening (entries (procInc inc (Entry.received x m :: es)).log) =
      (match c'.state with | .Listen => true | _ => false)
    have hl1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hno_syn hm.not_ended).2.2.2.2.2.2.2.2.2.1
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.listening_react _ _ hes, hl1, hm.listening_eq]
    rcases hst with h | h | h <;> rw [h] <;> rcases k.state with h' | h' | h' | h' <;> rw [h']
  · change phase (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = rowPhase c'
    rw [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.phase_cwnd _ _ _ hws, hph1]
    unfold rowPhase
    rcases k.state with h | h | h | h <;> rw [h]
  · intro _
    refine ⟨?_, fun h => absurd h hnss'⟩
    change connectionLive inc.agreed (entries (procInc inc (Entry.received x m :: es)).log)
      inc.start.isReopened = true
    rw [hentries, TcpLayerTopDataGeneralGoAdvRow.connectionLive_react _ _ _ _ hes,
      TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
        x m inc.start.isReopened hact hphase hph1 hm.not_ended]
    exact (hm.live_sync hft).1
  · intro _ _
    rw [k.agreed, hproto, o_pss, hpeer_syns]
    exact hm.agreed_scaling_sync hft hnss
  · dsimp only [Fld.holds]
    intro _ _
    rw [k.agreed, k.ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, -⟩ := hm.agreed_sync hft hnss
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun hest' hc => ?_⟩
    unfold crossingOptionsSettled
    rw [TcpProtoSpec.crossingAckSeen_of_established _ hest' hc]
    rfl
  · exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go hes hact (by rw [hxseg]; exact hack)
      k.has_rx_ack_window k.last_rx_ack_window (by rw [hxseg]; exact hseg.window)
  · intro hin
    rw [k.fin]
    rcases hst with h | h | h
    · exfalso
      have hs := k.stays (fun htw => by have := k.to_tw htw; rw [h] at this; cases this)
      rw [hs, h] at hin
      rcases hin with h0 | h0 | h0 | h0 | h0 <;> cases h0
    · exact hm.fin_in_closing (by simp [h])
    · exact hm.fin_in_closing (by simp [h])
  · intro _ h
    exfalso
    apply hsyns
    refine (hm.unsent_syn_no_syns hft ?_).1
    have h1 := congrArg UScalar.val k.max
    have h2 := congrArg UScalar.val k.iss
    omega
  · intro _ _ hui
    rw [hproto, o_pss, hpeer_syns]
    have hui0 : c.send.una = c.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 := congrArg UScalar.val hui
      have h2 := congrArg UScalar.val k.iss
      have := k.una_ge
      have := env.iss_le_una
      omega
    exact hm.ecn_setup_syn_ack hft (by rwa [← k.agreed]) hui0

#print axioms close_go_log_fields

end Log

section Recv

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)

/-- **The receive-side fields of the processed CLOSING or LAST-ACK row**: the
peer's FIN was taken, so the arrival leaves the log's receive state, octets
and urgent pointer as they were (RFC 9293 section 3.10.7.4, seventh check:
"Ignore the segment text"; `TcpLayerTopDataProcRfc.receive_snoc_process_after_fin`),
and the row keeps its receiving side. `hq`: the arrival retains the queue
the receive state holds (none, `TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone`). -/
theorem close_go_recv_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hle : c.recv.next.val ≤ c.recv.edge.val) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rcv_sync.holds lwB lwE l' nm' c' inc' ∧
    Fld.recv_buf_bytes.holds lwB lwE l' nm' c' inc' ∧
    Fld.recv_early_bytes.holds lwB lwE l' nm' c' inc' ∧
    Fld.early_above_next.holds lwB lwE l' nm' c' inc' ∧
    Fld.kept_fin_backed.holds lwB lwE l' nm' c' inc' := by
  intro inc'
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs0, hrs0, hrn, hrfd, -, hpf, -, hsa2, hqu⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  have hfd : rs.finDone = true := hrfd.trans hrfin
  have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  obtain ⟨-, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs env.rcv hfd
      hpfs hq
  have hsa' := TcpLayerTopDataGeneralGoTextSpec.sentAcks_advance inc.agreed inc.proto x
    c.recv.next.val c.recv.next.val c.recv.edge.val env.peer_syn hnxt (Nat.le_refl _) hle
    env.wnd_le hsa2
  obtain ⟨o_rs, o_pfin, o_rd, o_ro, o_po, o_ab, -, o_sa, -⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [procInc_entries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) es x m
      (fun e he => burstEntry_of_react (hes e he))
  have hpo' : peerOctets inc.agreed (inc.proto ++ [.received x]) = peerOctets inc.agreed inc.proto := by
    unfold peerOctets; rw [hro']
  have hrfin' : c'.recv.fin = true := by rw [k.recv]; exact hrfin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → RcvSyncAt lwE c' inc'.agreed inc'.proto
    intro _ _
    unfold RcvSyncAt
    rw [k.recv, k.early, hproto, hagreed, o_rs, o_pfin, o_sa, hrs', hpf']
    exact ⟨rs, rfl, hrn, hrfd, fun h => (by rw [hrfin] at h; cases h), hpf, hsa'.1, hsa'.2,
      fun y hy => hqu y hy⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvBufAt lwB c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length
    intro _ _
    obtain ⟨hb1, hb2, -, hb4⟩ := hm.recv_buf_bytes hft hnss
    unfold RecvBufAt
    rw [k.recv, k.recv_buffer, hproto, hagreed, hdelivered, o_rd, o_po, o_ab, hrcvd', hpo', hab']
    exact ⟨hb1, hb2, fun _ h => (by rw [hrfin] at h; cases h), hb4⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → RecvEarlyAt lwB lwE c' inc'.agreed inc'.proto
    intro _ _
    have h := hm.recv_early_bytes hft hnss
    unfold RecvEarlyAt at h ⊢
    rw [k.recv, k.recv_buffer, k.early, hproto, hagreed, o_ro, o_ab, hro', hab']
    exact h
  · intro _
    rw [k.recv, k.early]
    exact hm.early_above_next hft
  · intro _ h
    unfold keptPeerFin at h
    rw [hrfin'] at h
    simp at h

#print axioms close_go_recv_fields

end Recv

section State

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Serial order of two lifted sequence numbers less than 2^31 apart is their order. -/
theorem lt32_ofNat_iff {u v : Nat} (h : u ≤ v + 2147483647) (h' : v ≤ u + 2147483647) :
    lt32 (UInt32.ofNat u) (UInt32.ofNat v) = decide (u < v) := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat']
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  apply decide_eq_decide.mpr
  constructor <;> intro <;> omega

/-- **`state_sync`, `tw_una_max` and `tw_retransmit_clear` of the processed
CLOSING or LAST-ACK row.** The ACK covers our FIN exactly when SND.UNA moves
past it (`ourFinAcked`); in CLOSING the row then enters TIME-WAIT with
SND.UNA = SND.MAX and no retransmission timer (RFC 9293 section 3.10.7.4,
CLOSING STATE: "if the ACK acknowledges our FIN, then enter the TIME-WAIT
state"), and in LAST-ACK the `Go` answer means it did not. `hsnd'` is the
processed row's `snd_sync` (`close_go_snd_sync` when ISS < SND.UNA);
`hfin_flight`: a sent FIN of a CLOSING or LAST-ACK row is not yet
acknowledged and is the last octet sent (SND.MAX is just past it). -/
theorem close_go_state_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) (hq : x.d.queued = rs.queued)
    (hsnd' : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)))
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.state_sync.holds lwB lwE l' nm' c' inc' ∧
    Fld.tw_una_max.holds lwB lwE l' nm' c' inc' ∧
    Fld.tw_retransmit_clear.holds lwB lwE l' nm' c' inc' := by
  intro inc'
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by
    rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hws := cwndOnly_proj hes
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨rs0, hrs0, -, hrfd, -, hpf, -⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  obtain ⟨-, -, hpf', -⟩ :=
    TcpLayerTopDataProcRfc.receive_snoc_process_after_fin inc.agreed inc.proto x rs env.rcv
      (hrfd.trans hrfin) (hpf.trans hrfin) hq
  obtain ⟨hfa1, hla1, htw1, hcl1⟩ :=
    TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hno_syn hpf'
  obtain ⟨-, -, -, -, -, -, -, -, -, o_tw, o_cl, o_la, o_ofa⟩ :=
    TcpLayerTopDataGeneralGoAdvRow.receive_obs_cwnd inc.agreed (inc.proto ++ [.received x])
      (proj es) hws
  obtain ⟨tw0, cl0, la0, -⟩ := hm.state_sync hft
  have hiss' : c'.send.iss.val < c'.send.max.val := by rw [k.iss, k.max]; exact hiss_max
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    have h := (hsnd' hft' hiss').2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
    exact h
  -- Our FIN is acknowledged after the arrival exactly when the row is in TIME-WAIT.
  have hF : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c'.state with | .TimeWait => true | _ => false) := by
    rw [hfa1]
    cases hcf : c.send.fin with
    | Sent at' =>
      rw [(hm.fin_sent_iff hft).1 at' hcf]
      dsimp only
      rw [huna']
      obtain ⟨hlo, hhi⟩ := hfin_flight at' hcf
      have hu1 := k.una_ge
      have hu2 := k.una_le
      have hm1 := congrArg UScalar.val k.max
      have hfl := env.flight_le
      rw [lt32_ofNat_iff (by omega) (by omega)]
      have hiff := k.fin_acked at' hcf
      by_cases htw : c'.state = .TimeWait
      · rw [htw]; simp [hiff.mpr htw]
      · have hnl : ¬ at'.val < c'.send.una.val := fun h => htw (hiff.mp h)
        rcases k.state with h | h | h | h
        · rw [h]; simp [hnl]
        · rw [h]; simp [hnl]
        · rw [h]; simp [hnl]
        · exact absurd h htw
    | None =>
      rw [(hm.fin_sent_iff hft).2 (Or.inl hcf)]
      rcases k.state with h | h | h | h <;> rw [h]
      obtain ⟨at', hs⟩ := k.tw_fin_sent h
      rw [hcf] at hs; cases hs
    | Queued =>
      rw [(hm.fin_sent_iff hft).2 (Or.inr hcf)]
      rcases k.state with h | h | h | h <;> rw [h]
      obtain ⟨at', hs⟩ := k.tw_fin_sent h
      rw [hcf] at hs; cases hs
  refine ⟨?_, ?_, ?_⟩
  · intro _
    change timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    rw [hproto, hagreed, o_tw, o_cl, o_la, o_ofa, htw1, hcl1, hla1, hF]
    have hpfs : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    rw [hpfs]
    rcases hst with h0 | h0 | h0
    · -- CLOSE-WAIT: the peer closed first and we have not closed.
      have ofa0 := (hm.state_sync hft).2.2.2
      rw [h0] at cl0 la0 ofa0
      simp only at cl0 la0 ofa0
      have hac : activeClose inc.agreed inc.proto = false := by
        cases hac : activeClose inc.agreed inc.proto with
        | false => rfl
        | true => unfold closing at cl0; simp [hac, hpfs, ofa0] at cl0
      rw [hac]
      have hc' : c'.state = .CloseWait := by
        have := k.stays (fun htw => by have := k.to_tw htw; rw [h0] at this; cases this)
        rw [this, h0]
      rw [hc']
      simp [la0]
    · -- CLOSING: we closed first.
      rw [h0] at cl0 la0
      simp only at cl0 la0
      have hac : activeClose inc.agreed inc.proto = true := by
        unfold closing at cl0
        simp only [Bool.and_eq_true] at cl0
        exact cl0.1.1
      rw [hac]
      rcases k.state with h | h | h | h
      · have := k.stays (by rw [h]; intro h'; cases h')
        rw [h0] at this; rw [h] at this; cases this
      · rw [h]; simp [la0]
      · have := k.stays (by rw [h]; intro h'; cases h')
        rw [h0] at this; rw [h] at this; cases this
      · rw [h]; simp [la0]
    · -- LAST-ACK: the peer closed first.
      rw [h0] at la0
      simp only at la0
      have hac : activeClose inc.agreed inc.proto = false := by
        unfold lastAck at la0
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at la0
        exact la0.1.1
      rw [hac]
      have hc' : c'.state = .LastAck := by
        have := k.stays (fun htw => by have := k.to_tw htw; rw [h0] at this; cases this)
        rw [this, h0]
      rw [hc']
      simp [la0]
  · intro htw
    obtain ⟨at', hcf⟩ := k.tw_fin_sent htw
    have hacked := (k.fin_acked at' hcf).mpr htw
    obtain ⟨-, hhi⟩ := hfin_flight at' hcf
    have hm1 := congrArg UScalar.val k.max
    have hle := k.una_le
    refine ⟨UScalar.eq_of_val_eq (by omega), hkao htw⟩
  · intro htw
    exact k.tw_retransmit htw

#print axioms close_go_state_fields

end State

section SynAck

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` after the ACK that acknowledges our SYN** (SND.UNA = ISS <
SEG.ACK =< SND.NXT; RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE: "If SND.UNA
< SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing
with the variables below set to: SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ,
SND.WL2 <- SEG.ACK"). The sibling of
`TcpLayerTopDataGeneralGoAckSnd.snd_sync_go` for a row whose SYN is not yet
acknowledged: the log's send state sets the acknowledged-SYN latch and takes
the window from the segment, as the row does (`hwnd'`). -/
theorem snd_sync_syn_acked {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {aw wv : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsyn : c.send.iss.val < c.send.max.val) (hui : c.send.una = c.send.iss)
    (hcyc : 4294967296 ≤ c.send.una.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hmw : c.send.max_window.val ≤ 1073725440)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsynx : x.seg.header.flags.syn = false)
    (hackw : x.seg.header.ack = UInt32.ofNat aw) (haw : aw < 4294967296)
    (hwin : x.seg.header.window.toNat = wv)
    (hlo : c.send.una.val - c.send.max_window.val ≤ lifted c.send.una.val aw)
    (hhi : lifted c.send.una.val aw ≤ c.send.max.val)
    (hadv : c.send.una.val < lifted c.send.una.val aw)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val = lifted c.send.una.val aw)
    (hmw' : c'.send.max_window.val = max c.send.max_window.val (wv * 2 ^ c.agreed.send_shift.val))
    (hwnd' : c'.send.window.val = wv * 2 ^ c.agreed.send_shift.val ∧
      UInt32.ofNat c'.send.wl1.val = x.seg.header.seq ∧
      c'.send.wl2.val = lifted c.send.una.val aw) :
    Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  intro _ _
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_sa, hs_mw, -⟩ := hm.snd_sync hft hsyn
  have huv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨hofA, hlt, hle32, hnxt32, -⟩ :=
    TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp c.send.una.val c.send.max.val
      c.send.max_window.val aw hcyc hle (by omega) hmw haw hlo hhi
  have hst' : sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto =
      sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    rw [proto_procInc]
    exact (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x _
      (cwndOnly_proj hes)).1
  rw [hst']
  have hsa_false : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hs_sa, huv]; exact decide_eq_false (Nat.lt_irrefl _)
  have hpw : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) =
      wv * 2 ^ c.agreed.send_shift.val := by
    unfold peerWindow
    have : x.seg.isSyn = false := by unfold Segment.isSyn; simp [hsynx]
    rw [this, hshift, hwin]; rfl
  have hisSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hs_iss]; rfl
  have hissEq : ((sndState inc.agreed inc.proto).iss == some (sndState inc.agreed inc.proto).una) =
      true := by
    rw [hs_iss, hs_una, huv]; simp
  unfold sndStep
  simp only [hact, hackf, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw, hissEq]
  rw [hs_una, hs_nxt, hackw, hlt, hle32, hnxt32, hsa_false, decide_eq_true hadv,
    decide_eq_true (Nat.le_of_lt hadv)]
  simp only [Bool.and_true, Bool.not_false, Bool.true_or, Bool.or_true, ↓reduceIte]
  refine ⟨by rw [hs_iss, hiss'], ?_, by rw [hmax'], ?_, ?_, ?_, fun _ _ _ hw => absurd hw (by simp)⟩
  · rw [huna']; exact hofA.symm
  · rw [huna', hiss']
    have : c.send.iss.val < lifted c.send.una.val aw := by omega
    simp only [this, decide_true]
  · show max (sndState inc.agreed inc.proto).maxWnd (wv * 2 ^ c.agreed.send_shift.val) =
      c'.send.max_window.val
    rw [hs_mw, hmw']
  · intro _ wl1 wl2 wnd hwnd
    simp only [Option.some.injEq, Prod.mk.injEq] at hwnd
    obtain ⟨rfl, rfl, rfl⟩ := hwnd
    refine ⟨hwnd'.2.1.symm, ?_, hwnd'.1.symm⟩
    rw [hwnd'.2.2, hofA]

#print axioms snd_sync_syn_acked

end SynAck

section ClosingSyn

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed row whose ACK acknowledges our SYN** (SND.UNA =
ISS < SEG.ACK), for any row with a four-tuple whose receive keeps the ACK
check's send state (`hsend`): CLOSING and LAST-ACK (`close_go_snd_sync_syn`),
and the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left. The ACK stage takes the
window from the segment (`arrive_ack_with_sync_total_detail_spec`, the
SYN-acknowledging branch of `take_window`), and the log's send state does too
(`snd_sync_syn_acked`). -/
theorem go_snd_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hui : c.send.una = c.send.iss) (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hadv : c.send.una.val < c'.send.una.val) :
    Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [hlim] at this; omega
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -, h2mw, -⟩ := hin2 hrange
  have hadv' : c.send.una.val < ack.val := by
    have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
      rw [hsend, h2una]
    by_contra hn
    rw [hu] at hadv
    simp only [hn, ↓reduceIte] at hadv
    exact Nat.lt_irrefl _ hadv
  obtain ⟨hupd0, -, -, -⟩ := hwinp hrange
  have hR2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [hlim] at this; exact this
  obtain ⟨pos, hposr, hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  obtain ⟨pos', hpos', hT, -⟩ := hupd0 (Nat.le_of_lt hadv')
  rw [hposr] at hpos'
  obtain rfl := TcpLayerArrive.ok_inj hpos'
  obtain ⟨hw, hwl1, hwl2⟩ := hT (Or.inl ⟨hui, hadv'⟩)
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq _ _ env.next_lo hseq, Nat.mod_eq_of_lt hseq]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  rw [hackv] at hrange hadv'
  exact snd_sync_syn_acked (aw := sg.ack.val) (wv := sg.window.val) hm hft hes hiss_max hui hU
    env.una_le_max env.flight_le env.max_window_le hshift hact (by rw [hxseg]; exact hack)
    (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hseg.ack) haw hxwin hrange.1 hrange.2 hadv'
    (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
    (by rw [hsend, h2una]; simp only [Nat.lt_of_lt_of_eq hadv' hackv.symm, ↓reduceIte]; exact hackv)
    (by rw [hsend]; exact h2mw)
    ⟨by rw [hsend]; exact hw, by rw [hsend, hwl1]; exact hpos32, by rw [hsend, hwl2, hackv]⟩

#print axioms go_snd_sync_syn

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed CLOSING or LAST-ACK row whose ACK acknowledges
our SYN** (SND.UNA = ISS < SEG.ACK; reachable by CLOSE in SYN-RECEIVED, then
the peer's FIN in FIN-WAIT-1). The ACK stage takes the window from the segment
(`arrive_ack_with_sync_total_detail_spec`, the SYN-acknowledging branch of
`take_window`), and the log's send state does too (`snd_sync_syn_acked`). -/
theorem close_go_snd_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hui : c.send.una = c.send.iss) (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hadv : c.send.una.val < c'.send.una.val) :
    Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨hsend, -⟩ := TcpLayerTopCloseArriveClosingGoFields.close_go_send lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun hnotw
  exact go_snd_sync_syn lwB lwE env hm hft hui hiss_max hshift hseg hsyn hack hxa hact hgo hsend
    hes hadv

#print axioms close_go_snd_sync_syn

end ClosingSyn

section SendBuf

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoAckBuf (finAt) in
/-- **`written_eq` and `send_buf_bytes` of the processed CLOSING or LAST-ACK
row**, the ACK advancing SND.UNA or not: the ACK stage drops the acknowledged
text from the send buffer up to our FIN (`advance_una_inner`), and the receive
tail keeps the send side. `hsmb` and `hfinpos` are the old row's
`RowsInv.send_max_le_buf` and the FIN-position conjunct of its `slot_wf`. -/
theorem close_go_send_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.written_eq.holds lwB lwE l' nm' c' inc' ∧
    Fld.send_buf_bytes.holds lwB lwE l' nm' c' inc' := by
  intro inc'
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [hsend, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [hbuf]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;> simp only [finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]
      rw [hnoadv hadv]
  have hbytes : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt lwB c'.send_buffer k =
        ringByteAt lwB c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    rw [hbuf]
    intro j hj
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨hl, hb⟩ := hadvbuf hadv
      rw [hb j hj]
      simp only [hadv, ↓reduceIte]
      congr 1
      cases hf : c.send.fin <;> simp only [finAt, textStart, hf] at hl ⊢ <;> omega
    · simp only [hadv, ↓reduceIte, Nat.add_zero]
      rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hiss' : c'.send.iss = c.send.iss := by rw [hsend]; exact h2iss
  have hmax' : c'.send.max = c.send.max := by rw [hsend]; exact h2max
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hm hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hmax' huna' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hm hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' k.fin huna' hlen' hbytes⟩

#print axioms close_go_send_fields

end SendBuf

section Allowance

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ack_allowance_sync` of the processed CLOSING or LAST-ACK row**: the row
keeps its receiving side, so the octets not yet acknowledged stay as they
were (`TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react`). -/
theorem close_go_ack_allowance (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ack_allowance_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  exact TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hm hft hnss (cwndOnly_proj hes)
    (proto_procInc inc x m es) rfl hact (by rw [k.recv]; omega)

#print axioms close_go_ack_allowance

end Allowance

section AckDeadline

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `ProcRowOk.ack_deadline_armed`'s body for row `row`, log `p`, call log `l`,
record `nm` and host clock `clock`. -/
def AckArmed (row : conn.Conn B E) (a : Agreed) (p : List Event) (l : List (CallsEv Msg))
    (nm clock : Nat) : Prop :=
  ∀ idx rx, p[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck a (p.take idx) rx = true →
    (∀ k tx, idx < k → p[k]? = some (.sent tx) → TcpProtoSpec.acksRx a (p.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l nm rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clock)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))

/-- A segment taken after the peer's FIN owes no acknowledgment: RCV.NXT
stays (RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"). -/
theorem needsAck_after_fin (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs) (hfd : rs.finDone = true) :
    TcpProtoSpec.needsAck a p x = false := by
  unfold TcpProtoSpec.needsAck
  cases ht : x.taken
  · rfl
  · have harr : receiveArrival a p (receiveState a p) x = some rs := by
      unfold receiveArrival; rw [hrs]; simp [ht, hfd]
    rw [harr, hrs]
    simp only [Option.map_some, Option.getD_some, Bool.true_and]
    rw [TcpLayerArrive.lt32_nat]
    simp

/-- **The ACK stage of a CLOSE-WAIT, CLOSING or LAST-ACK row keeps the ACK
owed, and the delayed-ACK timer unless the row enters TIME-WAIT**
(`arrive_ack_with_stage_detail_spec`: `r_owed`, `r_ack`; an ACK of our FIN
moves CLOSING to TIME-WAIT, LAST-ACK drops the row, CLOSE-WAIT has sent no FIN). -/
theorem close_ack_stage_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {s : Segment} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧
            (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c2.ack_owed = c.ack_owed ∧ (c'.state ≠ .TimeWait → c2.timers.ack = c.timers.ack) := by
  obtain ⟨-, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, r_owed, -, -, -, r_ack, -, -, -, -, -, -, -, hfa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  obtain ⟨hF, -, hC⟩ := hfa
  cases hf : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
  · obtain ⟨-, e⟩ := hF hf
    rw [e]; exact ⟨r_owed, fun _ => r_ack⟩
  · rcases hst with h | h | h
    · exfalso
      cases hcf : c.send.fin with
      | Sent at' =>
        exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
      | _ => rw [hcf] at hf; cases hf
    · obtain ⟨-, tm, e, -⟩ := hC hf h
      refine ⟨by rw [e]; exact r_owed, fun hne => absurd ?_ hne⟩
      rw [hstate, e]
    · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h
      cases hdrop

/-- **`ProcRowOk.ack_deadline_armed` of the processed CLOSING or LAST-ACK row**
for the arrival alone (`TcpLayerTopDataGeneralGoAdvRow.ack_armed_react` adds
the reaction). The arrival owes no acknowledgment (`needsAck_after_fin`); an
older segment keeps its cover: an ACK owed stays owed, the deferred bit and the
delayed-ACK timer stay as they were while the row stays in CLOSING or LAST-ACK
(`arrive_ack_with_stage_detail_spec`). Entering TIME-WAIT stops the delayed-ACK
timer, so there `hcover` says a segment covered only by it has its ACK owed. Any segment the ACK
check takes: an acceptable one, or one with the zero-window allowance, with or without a FIN. -/
theorem close_go_ack_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l0 l' : List (CallsEv Msg)} {nm nm0 : Nat} {clock clock' : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsub : ∀ e ∈ l0, e ∈ l') (hclk : clock ≤ clock')
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock)
    (hcover : c'.state = .TimeWait → ∀ idx rx, inc.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
      c.ack_owed = true) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, hst2, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, -, -, -, hdef, howed,
    -, -, hao_owes, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨hsend, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, hdef2, -⟩ := hin2 hrange
  -- The ACK stage keeps the ACK owed, and the delayed-ACK timer unless it enters TIME-WAIT.
  have c2_owed := close_ack_stage_owed lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
  have hdef' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef, hdef2]
    rcases hst2 with h | h | h | h <;> rw [h]
  obtain ⟨rs0, hrs0, -, hrfd, -⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  have hfd : rs.finDone = true := hrfd.trans hrfin
  have hstates : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    rcases k.state with h | h | h | h <;> rw [h] <;> exact ⟨by nofun, by nofun, by nofun⟩
  intro idx rx hidx hneed hnoack
  by_cases hlt : idx < inc.proto.length
  · rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
    have hnoack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
      intro j tx hj hjt
      have hj' : j < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_gt hge)] at hjt
        cases hjt
      apply hnoack j tx hj
      rw [List.getElem?_append_left hj']; exact hjt
    obtain ⟨-, -, -, hdisj⟩ := hold idx rx hidx hneed hnoack0
    refine ⟨hstates.1, hstates.2.1, hstates.2.2, ?_⟩
    rcases hdisj with ⟨ao, -⟩ | ⟨ao, dz, d⟩ | ⟨ne, lt⟩
    · exact Or.inl ⟨howed (c2_owed.1.trans ao), hao_owes (c2_owed.1.trans ao)⟩
    · exact Or.inr (Or.inl ⟨howed (c2_owed.1.trans ao), by rw [hdef']; exact dz,
        d.imp (TcpLayerTopDataKept.ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hclk)⟩)
    · by_cases htw : c'.state = .TimeWait
      · exact Or.inl ⟨howed (c2_owed.1.trans (hcover htw idx rx hidx hneed hnoack0)),
          hao_owes (c2_owed.1.trans (hcover htw idx rx hidx hneed hnoack0))⟩
      · -- off TIME-WAIT the receive tail keeps the delayed-ACK timer
        have hta : c'.timers.ack = c2.timers.ack := by
          rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
          · exact h
          · exact absurd (hstate.trans htw2) htw
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hta, c2_owed.2 htw]; exact ne
        · rw [hta, c2_owed.2 htw]; exact lt
  · exfalso
    have hge : inc.proto.length ≤ idx := Nat.le_of_not_gt hlt
    rw [List.getElem?_append_right hge] at hidx
    have h0 : idx - inc.proto.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hidx
      cases hidx
    rw [h0] at hidx
    simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
    subst hidx
    have hidx' : idx = inc.proto.length := by omega
    subst hidx'
    have htk : (inc.proto ++ [Event.received x]).take inc.proto.length = inc.proto := by simp
    rw [htk, needsAck_after_fin inc.agreed inc.proto x rs env.rcv hfd] at hneed
    cases hneed

#print axioms close_go_ack_armed

end AckDeadline

end TcpLayerTopCloseArriveClosingGoMatch
