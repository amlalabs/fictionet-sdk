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
import TcpLayer.Effect.Arrive.ReceiveMss
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Congestion.Opened

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed
  synAckInc_entries)
open TcpLayerTopHandshakeSynSentEstLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstFields

/-! # SYN-SENT `<SYN,ACK>`: the fields of the new row's match (`TcpLayerTopHandshakeSynSentEstFields`)

The fields of `RowMatchesInc` that `synAckNeeds_bare` leaves to the case,
for the ESTABLISHED row a SYN-SENT `<SYN,ACK>` leaves and the record after
it (`synAckInc`), RFC 9293 section 3.10.7.3, fourth check.

The send side: the SYN-SENT row has sent only its SYN (SND.UNA = ISS,
SND.MAX = ISS + 1, `SynSentSnd` from the old match), and the acceptable
SEG.ACK is ISS + 1, so SND.UNA = SND.MAX after it:

* `synAck_snd_sync`: SND.UNA, SND.NXT, the SYN acknowledged, SND.WND,
  SND.WL1, SND.WL2 and the largest window against `sndState` of the log;
* `synAck_retrans_sync`, `synAck_retrans_timer_ge_lastSend`,
  `synAck_last_send_rto`: nothing is outstanding.
-/

theorem ofNat_succ (n : Nat) : UInt32.ofNat (n + 1) = UInt32.ofNat n + 1 := by
  rw [UInt32.ofNat_add, UInt32.ofNat_one]

/-- No window is taken from the peer while no segment is processed. -/
theorem maxWnd_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p → (sndState a p).maxWnd = 0 := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hnp)
    rw [ZeroWindow.sndState_append]
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hnp)
      simp [sndStep, hb, ih']
    | sent t =>
      -- no processed segment, so no peer SYN for our SYN to take a window from
      have hps : peerSyn p = none := by
        unfold peerSyn
        rw [List.find?_eq_none]
        intro r hr
        have hnp' := TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hnp r hr
        simp [hnp']
      simp only [sndStep]
      split
      · exact ih'
      · split
        · split <;> simp [ih', hps]
        · simp [ih']
    | _ => simp [sndStep, ih']

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The send variables of the log of a SYN-SENT row that has sent only its SYN. -/
structure SynSentSnd (c : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  iss : (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat c.send.iss.val)
  una : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.iss.val
  nxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.iss.val + 1
  synAcked : (sndState inc.agreed inc.proto).synAcked = false
  maxWnd : (sndState inc.agreed inc.proto).maxWnd = c.send.max_window.val

/-- The send variables of the log after the `<SYN,ACK>`. -/
theorem sndState_synAckInc {c : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx}
    {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) :
    sndState a' (synAckInc inc a' x m rtt cg urg).proto =
      { sndState inc.agreed inc.proto with
        una := UInt32.ofNat ack.val
        synAcked := true
        wnd := some (x.seg.header.seq, UInt32.ofNat ack.val, peerWindow x.seg 0)
        effWnd := peerWindow x.seg 0
        maxWnd := max c.send.max_window.val (peerWindow x.seg 0) } := by
  have hu : (sndState inc.agreed inc.proto).una + 1 = UInt32.ofNat ack.val := by
    rw [hs.una, hack, ofNat_succ]
  rw [synAckInc_proto, sndState_synAck hnp hact hackf (by rw [hs.iss, hs.una]) hs.synAcked
    (by rw [hs.nxt, hs.una]) (by rw [hackw, ← hu]), hu, hs.maxWnd]

/-- Nothing is outstanding on the ESTABLISHED row (`retrans_sync`). -/
theorem synAck_retrans_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (heq : row.send.una = row.send.max) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ hlt
  rw [heq] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- `retrans_timer_ge_lastSend`: nothing is outstanding. -/
theorem synAck_retrans_timer_ge_lastSend {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (heq : row.send.una = row.send.max) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hlt
  rw [heq] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- The MSS this side announces comes from its stored receive MSS. -/
theorem receive_mss_bound {c : conn.Conn Bf Rn} {ours : U64}
    (h : arrive.Conn.receive_mss bR bM eR eM c = ok ours) :
    ours = c.incarnation.agreed.receive_mss := by
  rw [TcpEffect.receive_mss_eq] at h
  exact (TcpLayerArrive.ok_inj h).symm

theorem synAckAgreed_receive_mss (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).receive_mss = a.receive_mss := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  repeat' split
  all_goals rfl

/-- `recv_early_bytes`: no out-of-order run is held. -/
theorem synAck_recv_early_bytes {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h0 : row.early.len = 0#usize) :
    Fld.recv_early_bytes.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ r hr
  rw [h0] at hr
  simp [TcpLayerSackInv.boardOf] at hr

/-- `early_above_next`: no out-of-order run is held. -/
theorem synAck_early_above_next {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h0 : row.early.len = 0#usize) :
    Fld.early_above_next.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ r hr
  rw [h0] at hr
  simp [TcpLayerSackInv.boardOf] at hr

/-- SEND's octets the `<SYN,ACK>` leaves untouched: the text starts at
ISS + 1 before and after it. -/
theorem textStart_synAck {c row : conn.Conn Bf Rn} {ack : U64}
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hiss : row.send.iss = c.send.iss) :
    textStart row = textStart c := by
  unfold textStart
  rw [huna, hiss, huna0, hack, Nat.max_self, Nat.max_eq_right (Nat.le_add_right _ 1)]

/-- The reply a processed segment demands is never a reset. -/
theorem demandedReply_process_ne_rst {a : Agreed} {p : List Event} {x : Rx}
    (hact : x.d.action = .process) {r : Reply} (hr : demandedReply a p x = some r) (o : Segment) :
    r ≠ .rst o := by
  intro hro
  subst hro
  unfold demandedReply at hr
  rw [hact] at hr
  dsimp only at hr
  split at hr <;> (try split at hr) <;> (try split at hr) <;> simp_all

/-- The send facts of `owed_sync`'s `.ackData` arm carried to a row that keeps them. -/
theorem sendArm_of_eq {r r' : conn.Conn Bf Rn}
    (e1 : r'.send.next = r.send.next) (e2 : r'.send.una = r.send.una)
    (e3 : r'.send.max = r.send.max) (e4 : r'.send.iss = r.send.iss)
    (e5 : r'.incarnation.resend = r.incarnation.resend)
    (h : r.send.next = r.send.max ∧ r.send.una = r.send.max ∧
      r.incarnation.resend = conn.Resend.No ∧ r.send.iss.val < r.send.una.val) :
    r'.send.next = r'.send.max ∧ r'.send.una = r'.send.max ∧
      r'.incarnation.resend = conn.Resend.No ∧ r'.send.iss.val < r'.send.una.val := by
  rw [e1, e2, e3, e4, e5]; exact h

theorem any_openCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m rtt cg urg).any Entry.openCall =
      tr.any Entry.openCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estBurst, Entry.openCall]

/-- The ACK allowance after a received segment whose reply is not withheld. -/
theorem ackAllowance_snoc_rx (a : Agreed) (p : List Event) (x : Rx) (answered : x.replyWithheld = false) :
    ackAllowance a (p ++ [.received x]) =
      (if (ackAllowance a p).2 then 1 else (ackAllowance a p).1 + 1, false) := by
  unfold ackAllowance
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, answered, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- `ack_owed_read`: the `<SYN,ACK>` leaves ACK credit. -/
theorem synAck_ack_owed_read {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (answered : x.replyWithheld = false) :
    Fld.ack_owed_read.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _ _ h0
  have := ackAllowance_snoc_received_pos a' inc.proto x answered
  omega

/-- `ack_timer_unacked`: the delayed-ACK timer the SYN-SENT row left is off. -/
theorem synAck_ack_timer_unacked {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hackt : row.timers.ack = seq.FAR) :
    Fld.ack_timer_unacked.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hne
  exact absurd hackt hne

/-- A `<SYN,ACK>` without URG leaves no receive urgent pointer. -/
theorem rcvUpOffset_synAck_none {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hurg : x.seg.header.flags.urg = false) : rcvUpOffset a' (p ++ [.received x]) = none := by
  unfold rcvUpOffset
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc] at hpe
  rcases List.mem_append.mp hpe with hpe | hpe
  · obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hq)
      simp [hb]
    | _ => rfl
  · simp only [List.mem_singleton] at hpe
    subst hpe
    simp [rxUrgentOffset, rxUrgent, hurg]

/-- `rx_urgent_floor` without URG: RCV.UP = RCV.NXT = IRS + 1. -/
theorem synAck_rx_urgent_floor {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (hurg : x.seg.header.flags.urg = false)
    (hup : row.recv.irs.val + 1 ≤ row.recv.urgent.val) :
    Fld.rx_urgent_floor.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, rcvUpOffset_synAck_none hnp hurg]
  intro _ _ _
  exact ⟨hup, fun _ v hv => by cases hv⟩

/-- `kept_fin_backed` when the row keeps no peer FIN out of order. -/
theorem synAck_kept_fin_backed {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hkf : keptPeerFin row = none) :
    Fld.kept_fin_backed.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ h
  rw [hkf] at h
  cases h

/-- `early_fin_below_edge` when the row keeps no peer FIN marker. -/
theorem synAck_early_fin_below_edge {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfar : row.recv_cold.early_fin = seq.FAR) :
    Fld.early_fin_below_edge.holds deviceMtu lwB lwE l' nm row inc' :=
  fun _ _ => Or.inl hfar

end

/-- The window a connection opens with (RFC 5681 section 3.1, RFC 3390):
IW = min(4*SMSS, max(2*SMSS, 4380)) in segments of SMSS. -/
theorem opened_cwnd {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss repair = ok cg) :
    cg.mss = mss ∧ cg.cwnd.val = initialWindow mss.val := by
  obtain ⟨iw, hiw, rfl⟩ := TcpEffect.Congestion.opened_state h
  refine ⟨rfl, ?_⟩
  show iw.val = initialWindow mss.val
  rw [TcpEffect.Congestion.initial_window_val hiw]
  unfold initialWindow initialWindowSegments
  split_ifs <;> omega

/-! ## The log readings the remaining fields use -/

/-- No window is adopted and our SYN is not acknowledged while no segment is
processed. -/
theorem wnd_synAcked_noProc (a : Agreed) :
    ∀ (p : List Event), NoProc p →
      (sndState a p).wnd = none ∧ (sndState a p).synAcked = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hnp)
    rw [ZeroWindow.sndState_append]
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hnp)
      simp [sndStep, hb, ih']
    | sent t =>
      simp only [sndStep]
      split
      · exact ih'
      · split
        · split <;> simp [ih']
        · simp [ih']
    | _ => simp [sndStep, ih']

/-- No keep-alive is unanswered while no segment is processed: a keep-alive
is sent only once our SYN is acknowledged (`keepAliveForm`). -/
theorem keepAlivesUnanswered_noProc_zero {M : Type} (a : Agreed) {tr : List (Entry M)}
    (hnp : NoProc (proj tr)) : keepAlivesUnanswered a tr = 0 := by
  unfold keepAlivesUnanswered
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  have hq := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_pe1 hnp hpe
  have hmem : pe.2 ∈ tr :=
    (TcpLayerTopHandshakeSynSentAgreedRttFns.prefix_of_mem_prefixes hpe).subset
      (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨q, e⟩ := pe
  cases e with
  | sent s _ =>
    have hf : keepAliveForm (sndState a (proj q)) s.seg = false := by
      unfold keepAliveForm
      simp [(wnd_synAcked_noProc a (proj q) hq).2]
    simp [hf]
  | received r _ =>
    have hb : (r.d.action == .process) = false :=
      beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedRttFns.received_not_process hnp hmem)
    simp [hb]
  | _ => rfl

/-- No keep-alive is unanswered just after a processed arrival. -/
theorem keepAlivesUnanswered_snoc_proc (a : Agreed) (tr : List (Entry Msg)) (x : Rx) {m : RecvMore}
    (hact : x.d.action = .process) : keepAlivesUnanswered a (tr ++ [.received x m]) = 0 :=
  TcpLayerTopDataGeneralGoProcAlive.keepAlivesUnanswered_proc a tr [] x m hact (fun _ h => by cases h)

/-- No keep-alive time is left just after a processed arrival. -/
theorem lastKeepAliveTime_snoc_proc (a : Agreed) (tr : List (Entry Msg)) (x : Rx) {m : RecvMore}
    (hact : x.d.action = .process) : lastKeepAliveTime a (tr ++ [.received x m]) = none :=
  TcpLayerTopDataGeneralGoProcAlive.lastKeepAliveTime_proc a tr [] x m hact (fun _ h => by cases h)

/-- No keep-alive is unanswered once the SYN,ACK is processed: the burst it adds is the
processed arrival followed by entries that are not segments. -/
theorem keepAlivesUnanswered_estBurst (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hact : x.d.action = .process) :
    keepAlivesUnanswered a (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = 0 :=
  TcpLayerTopDataGeneralGoProcAlive.keepAlivesUnanswered_proc a tr _ x m hact
    (by intro e he; cases rtt <;> cases urg <;> simp [proj, Entry.event?] at he)

/-- The SYN,ACK, once processed, leaves no keep-alive time: same burst as above. -/
theorem lastKeepAliveTime_estBurst (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hact : x.d.action = .process) :
    lastKeepAliveTime a (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = none :=
  TcpLayerTopDataGeneralGoProcAlive.lastKeepAliveTime_proc a tr _ x m hact
    (by intro e he; cases rtt <;> cases urg <;> simp [proj, Entry.event?] at he)

/-- No zero-window probe has been sent before any segment is processed (no
window adopted, so none is zero), so none is answered. -/
theorem probesAnswered_synAck (a : Agreed) {p : List Event} {x : Rx} (hnp : NoProc p) :
    probesAnswered a (p ++ [.received x]) = false := by
  unfold probesAnswered
  rw [List.filter_eq_nil_iff.mpr ?none]
  · simp
  case none =>
    intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append] at hpe
    rcases hpe with hpe | hpe
    · obtain ⟨q, e⟩ := pe
      have hq : NoProc q :=
        TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hnp hpe
      cases e with
      | sent s => simp [isEffProbe, adoptedZero, effectiveWindow, (wnd_synAcked_noProc a q hq).1]
      | _ => simp
    · rw [List.mem_singleton] at hpe
      subst hpe
      simp

/-- No crossing SYNs after a `<SYN,ACK>` that is the first segment processed. -/
theorem crossingSyns_snoc_synAck {p : List Event} {x : Rx} (hp : NoProc p)
    (hackf : x.seg.header.flags.ack = true) : crossingSyns (p ++ [.received x]) = false := by
  unfold crossingSyns
  rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.any_append]
  have hno : (rxs p).any (fun r => r.seg.isInitialSyn && r.d.action == .process) = false := by
    rw [List.any_eq_false]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp r hr h.2
  have hx : (x.seg.isInitialSyn && x.d.action == .process) = false := by
    simp [Segment.isInitialSyn, hackf]
  rw [hno]
  simp only [List.any_cons, List.any_nil, hx, Bool.or_false, Bool.false_or, Bool.and_false]

/-- The timestamp state after a `<SYN,ACK>` that is the first segment
processed: initialized from its TSval (RFC 7323 section 3.2). -/
theorem tsState_synAck {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true) :
    tsState a' (p ++ [.received x]) = tsInitFrom x := by
  have h0 := TcpLayerTopHandshakeSynSentAgreedEventCommon.tsState_none a' p hnp
  unfold tsState at h0 ⊢
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, h0]
  simp [tsStep, rxEffect, TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hsyn,
    hact]

/-- No ACK is in the log once the SYN-SENT log's acknowledgments are none. -/
theorem sentAcks_synAck {a a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (h0 : sentAcks a p = []) : sentAcks a' (p ++ [.received x]) = [] := by
  have h1 : sentAcks a' p = [] := by
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.sentAcks_agreed a a' hnp]; exact h0
  unfold sentAcks at h1 ⊢
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, h1]
  simp

/-- The `Agreed` a SYN-SENT `<SYN,ACK>` fixes, in the values `agree`
installs: SendMSS the MSS option it read or the network's default (RFC 9293
section 3.7.1), the shifts of its Window Scale outcome (RFC 7323 section 2.3)
and Timestamps on when both SYNs carried them (RFC 7323 section 3.2). -/
def synAckSpecAgreed {B E : Type} (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (shift : U8) (seg : arrive.Seg) : Agreed :=
  { sendMss := TcpLayerTier1.peerSendMss c.incarnation.ends.network mss
    rcvShift := (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1.val
    sndShift := (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1.val
    tsOk := TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
    pawsEnabled := true }

theorem synAckAgreed_fields (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).send_mss = a.send_mss ∧
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).send_shift = a.send_shift ∧
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).receive_shift = a.receive_shift ∧
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).scaling = a.scaling ∧
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).stamps = a.stamps := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- With no loss detected there is neither a loss episode nor a previous
loss window (RFC 6582 section 3.2, RFC 6675 section 5). -/
theorem lossEpisode_none_none {M : Type} (a : Agreed) :
    ∀ (tr : List (Entry M)), (∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y) →
      lossEpisode a tr = (none, none) := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton init e ih =>
    intro hno
    have hinit := ih (fun z hz => hno z (List.mem_append_left _ hz))
    unfold lossEpisode at hinit ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, hinit]
    cases e with
    | lossDetected ti y =>
      exact absurd rfl (hno _ (List.mem_append_right _ List.mem_cons_self) ti y)
    | _ => rfl

/-- Reaction entries keep the post-RTO RecoveryPoint. -/
theorem rtoRecoveryPoint_append_reactions {M : Type} (a : Agreed) (tr : List (Entry M)) :
    ∀ (es : List (Entry M)), (∀ e ∈ es, e.isReaction = true) →
      rtoRecoveryPoint a (tr ++ es) = rtoRecoveryPoint a tr := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro _; rw [List.append_nil]
  | append_singleton es e ih =>
    intro hes
    have ih' := ih (fun z hz => hes z (List.mem_append_left _ hz))
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc]
    unfold rtoRecoveryPoint at ih' ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, ih']
    cases e <;> first | rfl | (simp [Entry.isReaction] at he)

/-- A processed ACK that acknowledges new data up to the post-RTO
RecoveryPoint clears it (RFC 6675 section 5.1). -/
theorem rtoRecoveryPoint_snoc_received_none {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore)
    (hrp : ∀ rp, rtoRecoveryPoint a tr = some rp →
      (acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una) = true) :
    rtoRecoveryPoint a (tr ++ [.received x m]) = none := by
  unfold rtoRecoveryPoint
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  show List.foldl _ (rtoRecoveryPoint a tr) [(tr, Entry.received x m)] = none
  cases h0 : rtoRecoveryPoint a tr with
  | none => rfl
  | some rp =>
    have hc := hrp rp h0
    simp only [List.foldl_cons, List.foldl_nil, hc, ↓reduceIte]

theorem congestionNow_snoc_ne {M : Type} (tr : List (Entry M)) (e : Entry M)
    (he : ∀ t c, e ≠ .congestion t c) (hr : ∀ t c, e ≠ .idleRestart t c) :
    congestionNow (tr ++ [e]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  cases e <;> first | exact absurd rfl (he _ _) | exact absurd rfl (hr _ _) | simp

/-- Entries that are no reduction keep the offset of the last congestion
reduction (RFC 3168 section 6.1.2). -/
theorem lastReductionOffset_snoc_keep {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h1 : ∀ t, e ≠ .wire (.cwndReduced t)) (h2 : ∀ t, e ≠ .timerExpired t)
    (h3 : ∀ t y, e ≠ .lossDetected t y)
    (h4 : ∀ t c, e = .congestion t c → congestionNow tr = none)
    (notRetry : ∀ x m, e = .sent x m → repeatsOutstandingSynAck a (proj tr) x.seg = false) :
    lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases e with
  | wire w =>
    cases w with
    | cwndReduced t => exact absurd rfl (h1 t)
    | _ => rfl
  | timerExpired t => exact absurd rfl (h2 t)
  | lossDetected t y => exact absurd rfl (h3 t y)
  | congestion t c => simp only [h4 t c rfl]
  | sent x m => simp only [notRetry x m rfl, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

/-- The `<SYN,ACK>` and its reactions record no reduction while no
congestion state was recorded before them. -/
theorem lastReductionOffset_estBurst {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat)
    (hcn : congestionNow tr = none) :
    lastReductionOffset a (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m rtt cg urg) =
      lastReductionOffset a tr := by
  have hr : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr :=
    lastReductionOffset_snoc_keep a tr _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hcr : congestionNow (tr ++ [.received x m]) = none := by
    rw [congestionNow_snoc_ne _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h), hcn]
  have hrep : ∀ (q : List (Entry M)) (n : Nat),
      lastReductionOffset a (q ++ [.report x.t (.urgent n)]) = lastReductionOffset a q :=
    fun q _ => lastReductionOffset_snoc_keep a q _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  cases rtt with
  | none =>
    have hc : lastReductionOffset a (tr ++ [.received x m] ++ [.congestion x.t cg]) =
        lastReductionOffset a tr := by
      rw [lastReductionOffset_snoc_keep a _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ => hcr) (fun _ _ h => by cases h), hr]
    cases urg with
    | none =>
      rw [show tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m none cg none =
        tr ++ [.received x m] ++ [.congestion x.t cg] by
          simp [TcpLayerTopHandshakeEstRxTrace.estBurst]]
      exact hc
    | some n =>
      rw [show tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m none cg (some n) =
        tr ++ [.received x m] ++ [.congestion x.t cg] ++ [.report x.t (.urgent n)] by
          simp [TcpLayerTopHandshakeEstRxTrace.estBurst], hrep, hc]
  | some r =>
    have hrt : lastReductionOffset a (tr ++ [.received x m] ++ [.rtt x.t r]) =
        lastReductionOffset a tr := by
      rw [lastReductionOffset_snoc_keep a _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h), hr]
    have hcrt : congestionNow (tr ++ [.received x m] ++ [.rtt x.t r]) = none := by
      rw [congestionNow_snoc_ne _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h), hcr]
    have hc : lastReductionOffset a (tr ++ [.received x m] ++ [.rtt x.t r] ++
        [.congestion x.t cg]) = lastReductionOffset a tr := by
      rw [lastReductionOffset_snoc_keep a _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ => hcrt) (fun _ _ h => by cases h), hrt]
    cases urg with
    | none =>
      rw [show tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m (some r) cg none =
        tr ++ [.received x m] ++ [.rtt x.t r] ++ [.congestion x.t cg] by
          simp [TcpLayerTopHandshakeEstRxTrace.estBurst]]
      exact hc
    | some n =>
      rw [show tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m (some r) cg (some n) =
        tr ++ [.received x m] ++ [.rtt x.t r] ++ [.congestion x.t cg] ++
          [.report x.t (.urgent n)] by
          simp [TcpLayerTopHandshakeEstRxTrace.estBurst], hrep, hc]

/-- The `<SYN,ACK>` leaves the "reduced this window" test of the SYN-SENT log
(RFC 3168 section 6.1.2): it records no reduction, acknowledges no stream
octet and sends nothing. -/
theorem reducedThisWindow_synAck {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hiss : (sndState inc.agreed inc.proto).iss = some (sndState inc.agreed inc.proto).una)
    (hsa : (sndState inc.agreed inc.proto).synAcked = false)
    (hnxt : (sndState inc.agreed inc.proto).nxt = (sndState inc.agreed inc.proto).una + 1)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1)
    (hcn : congestionNow (entries inc.log) = none) :
    reducedThisWindow a' (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) =
      reducedThisWindow inc.agreed (entries inc.log) := by
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hp : proj (entries inc.log) = inc.proto := rfl
  unfold reducedThisWindow
  rw [lastReductionOffset_estBurst a' _ x m rtt cg urg hcn,
    ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp',
    TcpLayerTopHandshakeEstRxTrace.estBurst_proj, hp,
    TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck hnp hact hackf hiss hsa hnxt hak,
    TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst,
    ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']

theorem isSyn_of_isEcnSetup {s : Segment} (h : s.isEcnSetup = true) : s.isSyn = true := by
  unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck Segment.isInitialSyn
    Segment.isSynAck at h
  unfold Segment.isSyn
  cases hs : s.header.flags.syn
  · simp [hs] at h
  · rfl

theorem isEcnSetupSynAck_of {s : Segment} (h : s.isEcnSetup = true)
    (hack : s.header.flags.ack = true) : s.isEcnSetupSynAck = true := by
  unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isInitialSyn at h
  simpa [hack] using h

/-- ECN is on for the row after the `<SYN,ACK>` when it was on, or when our
SYN offered it and the `<SYN,ACK>` is an ECN-setup SYN-ACK (RFC 3168
section 6.1.1). -/
theorem synAckAgreed_ecn_on (a : conn.Agreed) (e : conn.Ecn) (f : U8)
    (h : a.ecn = .On ∨
      (e = .On ∧ (((f &&& arrive.ECE) != 0#u8) && !((f &&& arrive.CWR) != 0#u8)) = true)) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).ecn = .On := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  rcases h with h | ⟨rfl, hf⟩
  · split_ifs <;> first | rfl | exact h
  · split_ifs with hc
    · rfl
    · exfalso
      apply hc
      rw [hf]; rfl

/-- The RTO state after a processed segment that establishes the connection:
a SYN-timeout RTO drops to 3 s once data can flow (RFC 6298 section 5.7). -/
theorem rtoAfter_snoc_establish {M : Type} (p : RtoProfile) (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore)
    (hnest : established a (proj tr) = false)
    (hest : established a (proj tr ++ [.received x]) = true) :
    (rtoAfter p a (tr ++ [.received x m])).rto =
        (if (rtoAfter p a tr).shortSyn then 3000 else (rtoAfter p a tr).rto) ∧
      (rtoAfter p a (tr ++ [.received x m])).estimate = (rtoAfter p a tr).estimate ∧
      (rtoAfter p a (tr ++ [.received x m])).shortSyn = false := by
  have h1 : rtoAfter p a (tr ++ [.received x m]) =
      rtoStep p a (rtoAfter p a tr) (tr, .received x m) := by
    unfold rtoAfter
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  rw [h1]
  unfold rtoStep
  dsimp only
  rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hest, hnest]
  cases hs : (rtoAfter p a tr).shortSyn <;> simp [hs]

theorem sub_min_le (P O path k : Nat) : min (min P O) path - k ≤ min P O - k :=
  Nat.sub_le_sub_right (Nat.min_le_left _ _) k

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

theorem opened_fields {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss repair = ok cg) :
    cg.duplicate_acks = 0#u64 ∧ cg.recovery = .None ∧ cg.mss = mss := by
  obtain ⟨iw, -, rfl⟩ := TcpEffect.Congestion.opened_state h
  exact ⟨rfl, rfl, rfl⟩

/-- The post-RTO RecoveryPoint after the `<SYN,ACK>`: a SYN-SENT row's point is
ISS + 1 (`RowRecovery.rto_sync`, SND.UNA = ISS, SND.MAX = ISS + 1), which
SEG.ACK = ISS + 1 reaches, so it clears (RFC 6675 section 5.1). -/
theorem rtoRecoveryPoint_synAck {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} {c : conn.Conn Bf Rn} {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hacks : acksNew a' inc.proto x = true)
    (hrp : ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1)) :
    rtoRecoveryPoint a'
      (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = none := by
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons,
    show entries inc.log ++ Entry.received x m :: TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg =
      (entries inc.log ++ [Entry.received x m]) ++
        TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg urg by simp,
    rtoRecoveryPoint_append_reactions _ _ _
      (TcpLayerTopHandshakeEstRxTrace.estTail_all_reaction x.t rtt cg urg)]
  apply rtoRecoveryPoint_snoc_received_none
  intro rp h0
  rw [← TcpLayerTopHandshakeSynSentAgreedCongFns.rtoRecoveryPoint_eqA inc.agreed a' hnp'] at h0
  have hrp' := hrp rp h0
  have hsnd := sndState_synAckInc (a' := a') (m := m) (rtt := rtt) (cg := cg) (urg := urg) hs hnp
    hact hackf hack hackw
  rw [synAckInc_proto] at hsnd
  have hsnd' : sndState a' (proj (entries inc.log) ++ [.received x]) = _ := hsnd
  rw [TcpLayerTopDataRfcRx.proj_snoc_received, hsnd']
  simp only [Bool.and_eq_true]
  refine ⟨hacks, ?_⟩
  show le32 rp (UInt32.ofNat ack.val) = true
  rw [hrp', ← hack]
  exact le32_self _

end

end TcpLayerTopHandshakeSynSentEstFields

#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_timer_ge_lastSend
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_recv_early_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_early_above_next
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ack_timer_unacked
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_urgent_floor
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_kept_fin_backed
#print axioms TcpLayerTopHandshakeSynSentEstFields.opened_cwnd
#print axioms TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc
#print axioms TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_noProc_zero
#print axioms TcpLayerTopHandshakeSynSentEstFields.probesAnswered_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.crossingSyns_snoc_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.tsState_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.sentAcks_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none
#print axioms TcpLayerTopHandshakeSynSentEstFields.rtoRecoveryPoint_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.reducedThisWindow_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_ecn_on
#print axioms TcpLayerTopHandshakeSynSentEstFields.rtoAfter_snoc_establish
