import TcpLayerTopHandshakeSynSentEstLog
import TcpLayerTopDataUserHelpers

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstFields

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
      simp only [sndStep]
      split
      · exact ih'
      · split
        · split <;> simp [ih']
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

/-- `SynSentSnd` from the old row's match. -/
theorem synSentSnd_of_match {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax : c.send.max.val ≤ c.send.iss.val + 1)
    (huna : c.send.una = c.send.iss) : SynSentSnd c inc := by
  have h := rowMatchesInc_field hm .snd_sync
  simp only [Fld.holds] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h (by rw [hst]; trivial) hsent
  have hmx : c.send.max.val = c.send.iss.val + 1 := by omega
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · rw [h2, huna]
  · rw [h3, hmx, ofNat_succ]
  · rw [h4, huna]; simp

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

/-- The ESTABLISHED row's send variables match the log (`snd_sync`). -/
theorem synAck_snd_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack irs W : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hmax : c.send.max.val = c.send.iss.val + 1)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = W.val)
    (hmw0 : c.send.max_window.val ≤ W.val)
    (hsend : row.incarnation.send = { c.incarnation.send with
      una := ack,
      next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
      window := W,
      wl1 := irs,
      wl2 := ack,
      max_window := W }) :
    Fld.snd_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed]
  intro _ _
  rw [sndState_synAckInc hs hnp hact hackf hack hackw]
  rw [show row.send = _ from hsend]
  refine ⟨hs.iss, rfl, ?_, ?_, ?_, ?_⟩
  · show (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val
    rw [hs.nxt, hmax, ofNat_succ]
  · show true = decide (c.send.iss.val < ack.val)
    simp [hack]
  · show max c.send.max_window.val (peerWindow x.seg 0) = W.val
    rw [hw]; exact Nat.max_eq_right hmw0
  · intro _ wl1 wl2 wnd hwnd
    have hwnd' : (x.seg.header.seq, UInt32.ofNat ack.val, peerWindow x.seg 0) = (wl1, wl2, wnd) :=
      Option.some.inj hwnd
    simp only [Prod.mk.injEq] at hwnd'
    obtain ⟨rfl, rfl, rfl⟩ := hwnd'
    exact ⟨hseqw, rfl, hw⟩

/-- Nothing is outstanding on the ESTABLISHED row (`retrans_sync`). -/
theorem synAck_retrans_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (heq : row.send.una = row.send.max) :
    Fld.retrans_sync.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ hlt
  rw [heq] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- `retrans_timer_ge_lastSend`: nothing is outstanding. -/
theorem synAck_retrans_timer_ge_lastSend {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (heq : row.send.una = row.send.max) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hlt
  rw [heq] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- `last_send_rto`: no sequence position is outstanding in the log. -/
theorem synAck_last_send_rto {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) :
    Fld.last_send_rto.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed]
  intro _ _ y t0 r0 hout
  rw [sndState_synAckInc hs hnp hact hackf hack hackw, outstanding_of_una_eq_nxt] at hout
  · exact absurd hout Bool.false_ne_true
  · show UInt32.ofNat ack.val = (sndState inc.agreed inc.proto).nxt
    rw [hs.nxt, hack, ofNat_succ]

/-- `phase_eq`: the log is synchronized once the `<SYN,ACK>` establishes it. -/
theorem synAck_phase_eq {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hst : row.state = .Established ∨ row.state = .CloseWait)
    (hest : established a' (inc.proto ++ [.received x]) = true) :
    Fld.phase_eq.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  unfold phase rowPhase
  rw [hest]
  rcases hst with hst | hst <;> rw [hst] <;> simp

/-- The MSS this side announces leaves room for the IP and TCP headers. -/
theorem receive_mss_bound {c : conn.Conn Bf Rn} {ours : U64}
    (h : arrive.Conn.receive_mss bR bM eR eM c = ok ours) : ours.val + 20 ≤ 1480 := by
  unfold arrive.Conn.receive_mss at h
  cases hn : c.incarnation.ends.network <;> simp [hn, conn.MSS_V4, conn.MSS_V6] at h <;>
    subst h <;> simp

theorem synAckAgreed_receive_mss (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).receive_mss = a.receive_mss := by
  unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
  repeat' split
  all_goals rfl

/-- `receive_mss_ok` of the row `SynAckRowFacts` describes. -/
theorem synAck_receive_mss_ok {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc' : Inc Msg}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg rtt kact row) :
    Fld.receive_mss_ok.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _
  show row.incarnation.agreed.receive_mss.val + 20 ≤ 1480
  rw [h.agreed, synAckAgreed_receive_mss]
  exact receive_mss_bound h.receive_mss

/-- `recv_early_bytes`: no out-of-order run is held. -/
theorem synAck_recv_early_bytes {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h0 : row.early.len = 0#usize) :
    Fld.recv_early_bytes.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ r hr
  rw [h0] at hr
  simp [TcpLayerSackInv.boardOf] at hr

/-- `early_above_next`: no out-of-order run is held. -/
theorem synAck_early_above_next {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h0 : row.early.len = 0#usize) :
    Fld.early_above_next.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ r hr
  rw [h0] at hr
  simp [TcpLayerSackInv.boardOf] at hr

/-- `sent_before`: no octet past SND.MAX = SND.UNA has been sent. -/
theorem synAck_sent_before {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hmax : c.send.max.val = c.send.iss.val + 1)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x]))
    (huna : row.send.una = ack) (hmx : row.send.max = c.send.max)
    (hiss : row.send.iss = c.send.iss) :
    Fld.sent_before.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hsnd := sndState_synAckInc (a' := a') (m := m) (rtt := rtt) (cg := cg) (urg := urg) hs hnp
    hact hackf hack hackw
  rw [synAckInc_proto] at hsnd
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ y hy hlt
  have hts : textStart row = c.send.iss.val + 1 := by
    unfold textStart
    rw [huna, hiss, hack, Nat.max_self]
  have hfalse : sentBefore a' (inc.proto ++ [.received x]) (UInt32.ofNat y) = false := by
    refine TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hv
      (una := row.send.una.val) (max := row.send.max.val) (Or.inr ⟨?_, ?_, ?_, ?_⟩) ?_ ?_
    · rw [hsnd, huna]
    · rw [hsnd]
      show (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val
      rw [hs.nxt, hmx, hmax, ofNat_succ]
    · rw [huna, hmx]; omega
    · rw [huna, hmx]; omega
    · rw [hmx, hmax, ← hts]; exact hy
    · exact Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  rw [hfalse]
  have hge : row.send.max.val ≤ y := by rw [hmx, hmax, ← hts]; exact hy
  simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.not_lt]
  exact hge

/-- SEND's octets the `<SYN,ACK>` leaves untouched: the text starts at
ISS + 1 before and after it. -/
theorem textStart_synAck {c row : conn.Conn Bf Rn} {ack : U64}
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hiss : row.send.iss = c.send.iss) :
    textStart row = textStart c := by
  unfold textStart
  rw [huna, hiss, huna0, hack, Nat.max_self, Nat.max_eq_right (Nat.le_add_right _ 1)]

/-- `written_eq` of the ESTABLISHED row, from the SYN-SENT row's. -/
theorem synAck_written_eq {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent) (hnp : NoProc inc.proto)
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hmx : row.send.max = c.send.max)
    (hiss : row.send.iss = c.send.iss) (hbuf : row.send_buffer = c.send_buffer) :
    Fld.written_eq.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have h := rowMatchesInc_field hm .written_eq
  simp only [Fld.holds] at h ⊢
  intro _
  rw [synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.written_estBurst,
    TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst, synAckInc_agreed,
    textStart_synAck huna0 hack huna hiss, hbuf, hmx,
    ← TcpLayerTopHandshakeSynSentAgreedUserCommon.sentNew_noProc inc.agreed a'
      (tr := entries inc.log) hnp]
  exact h (by rw [hst]; trivial)

/-- `send_buf_bytes` of the ESTABLISHED row, from the SYN-SENT row's: no FIN
of ours has been sent, so the acknowledged FIN counts nothing. -/
theorem synAck_send_buf_bytes {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hfin : ourFinSeq inc.proto = none)
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hiss : row.send.iss = c.send.iss)
    (hfinr : row.send.fin = c.send.fin) (hbuf : row.send_buffer = c.send_buffer) :
    Fld.send_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnot : ∀ at', c.send.fin ≠ conn.Fin.Sent at' := by
    intro at' he
    have h := rowMatchesInc_field hm .fin_sent_iff
    simp only [Fld.holds] at h
    have h2 := (h hft).1 at' he
    rw [hfin] at h2
    cases h2
  have h := rowMatchesInc_field hm .send_buf_bytes
  simp only [Fld.holds] at h ⊢
  intro _
  have hc := h hft
  rw [synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.sendStream_estBurst,
    textStart_synAck huna0 hack huna hiss, hbuf, hiss, hfinr]
  revert hc
  cases hf : c.send.fin with
  | None => exact id
  | Queued => exact id
  | Sent at' => exact absurd hf (hnot at')

/-- `rx_ack_window_sync`: the `<SYN,ACK>` is the last processed ACK, and the
row keeps its window. -/
theorem synAck_rx_ack_window_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hhas : row.has_rx_ack_window = true)
    (hwin : UInt16.ofNat row.last_rx_ack_window.val = x.seg.header.window) :
    Fld.rx_ack_window_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx,
    List.filter_append, hhas, ↓reduceIte]
  intro _
  simp [hact, hackf, hwin]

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

/-- The replies owed after the `<SYN,ACK>`: those owed before and the one it
demands. -/
theorem owedReplies_synAck {a a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hact : x.d.action = .process) :
    owedReplies a' (p ++ [.received x]) =
      (match demandedReply a' p x with
       | some r => owedReplies a p ++ [r]
       | none => owedReplies a p) := by
  rw [TcpLayerTopHandshakePreEstRxTrace.owedReplies_snoc_rx,
    ← TcpLayerTopHandshakeSynSentAgreedEventCommon.owedReplies_agreed a a' hnp]
  unfold TcpProtoSpec.owedStep
  simp only [hact]
  cases demandedReply a' p x <;> simp

/-- `no_owed_rst`: the `<SYN,ACK>` adds no reset to the replies owed. -/
theorem synAck_no_owed_rst {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) :
    Fld.no_owed_rst.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have h0 := rowMatchesInc_field hm .no_owed_rst
  simp only [Fld.holds] at h0 ⊢
  intro o ho
  rw [synAckInc_agreed, synAckInc_proto, owedReplies_synAck hnp hact] at ho
  cases hd : demandedReply a' inc.proto x with
  | none => rw [hd] at ho; exact h0 o ho
  | some r =>
    rw [hd] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h0 o ho
    · simp only [List.mem_singleton] at ho
      exact demandedReply_process_ne_rst hact hd o ho.symm

/-- `owed_sync`: the `<SYN,ACK>` owes the ACK of its data (RFC 9293 section
3.10.7.3: "form an ACK segment <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send
it"), and the row owes an ACK. -/
theorem synAck_owed_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (hph : phase inc.agreed inc.proto = .synSent)
    (howed0 : owedReplies inc.agreed inc.proto = [])
    (hackf : x.seg.header.flags.ack = true)
    (hackOwed : row.ack_owed = true) :
    Fld.owed_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds]
  intro _ r hr
  rw [synAckInc_agreed, synAckInc_proto, owedReplies_synAck hnp hact, howed0] at hr
  have hph' : phase a' inc.proto = .synSent := by
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp, hph]
  cases hd : demandedReply a' inc.proto x with
  | none => rw [hd] at hr; cases hr
  | some q =>
    rw [hd] at hr
    simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    unfold demandedReply at hd
    rw [hact, hph', hackf] at hd
    simp only [↓reduceIte] at hd
    split at hd
    · cases hd
      exact Or.inr (Or.inl ⟨rfl, hackOwed⟩)
    · cases hd

theorem any_openCall_estBurst {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst M x m rtt cg urg).any Entry.openCall =
      tr.any Entry.openCall := by
  rw [List.any_append]
  cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estBurst, Entry.openCall]

/-- `live_sync`: the connection stays live, synchronized now. -/
theorem synAck_live_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hst' : row.state = .Established ∨ row.state = .CloseWait)
    (hact : x.d.action = .process)
    (hest : established a' (inc.proto ++ [.received x]) = true) :
    Fld.live_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have h := rowMatchesInc_field hm .live_sync
  have hne := rowMatchesInc_field hm .not_ended
  simp only [Fld.holds] at h hne ⊢
  intro _
  refine ⟨?_, fun hs => by rcases hst' with e | e <;> rw [e] at hs <;> cases hs⟩
  have hl := (h hft).1
  have hne' : ended (proj (entries inc.log)) = false := hne
  have hph : phase a' (proj (entries inc.log) ++ [.received x]) = .synchronized := by
    unfold phase
    rw [show proj (entries inc.log) = inc.proto from rfl, hest]
    rfl
  unfold connectionLive at hl ⊢
  rw [synAckInc_entries, synAckInc_agreed, TcpLayerTopHandshakeSynSentEstKept.synAckInc_start,
    any_openCall_estBurst, TcpLayerTopHandshakeEstRxTrace.estBurst_proj,
    TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hph, hne', hact]
  rw [hne'] at hl
  revert hl
  generalize (entries inc.log).any Entry.openCall = A
  generalize (phase inc.agreed (proj (entries inc.log)) != Phase.start) = P
  generalize inc.start.isReopened = R
  cases A <;> cases P <;> cases R <;> decide

/-- The ACK allowance after a received segment. -/
theorem ackAllowance_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    ackAllowance a (p ++ [.received x]) =
      (if (ackAllowance a p).2 then 1 else (ackAllowance a p).1 + 1, false) := by
  unfold ackAllowance
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> rfl

/-- `ack_allowance_sync`: the `<SYN,ACK>` is a segment to acknowledge, and the
SYN-SENT row has counted none unacknowledged. -/
theorem synAck_ack_allowance_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hunack : row.recv.unacknowledged = 0#u8) :
    Fld.ack_allowance_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, ackAllowance_snoc_rx]
  intro _ _
  refine ⟨?_, fun h => (by cases h), fun _ => Or.inl ?_⟩
  · rw [hunack]; exact Nat.zero_le _
  · split <;> omega

/-- `ack_timer_unacked`: the delayed-ACK timer the SYN-SENT row left is off. -/
theorem synAck_ack_timer_unacked {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hackt : row.timers.ack = seq.FAR) :
    Fld.ack_timer_unacked.holds lwB lwE l' nm row inc' := by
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
    Fld.rx_urgent_floor.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, rcvUpOffset_synAck_none hnp hurg]
  intro _ _ _
  exact ⟨hup, fun _ v hv => by cases hv⟩

/-- `rx_urgent_sync` without URG: no urgent pointer, none signaled. -/
theorem synAck_rx_urgent_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (hurg : x.seg.header.flags.urg = false)
    (hsig : row.recv_cold.urgent_signaled = false)
    (hup : row.recv.urgent.val ≤ row.recv.irs.val + 1) :
    Fld.rx_urgent_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, rcvUpOffset_synAck_none hnp hurg]
  intro _ _ _
  exact ⟨fun _ => ⟨hsig, hup⟩, fun v hv => by cases hv⟩

/-- `recv_buf_bytes` after a bare `<SYN,ACK>`: nothing received, nothing
buffered, RCV.NXT = IRS + 1. -/
theorem synAck_recv_buf_bytes {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hlen : x.seg.segLen = 1)
    (hrs : receivedStream (entries inc.log) = [])
    (hlen0 : row.recv_buffer.len = 0#usize) (hfin : row.recv.fin = false)
    (hnext : row.recv.next.val = row.recv.irs.val + 1)
    (hsig : row.recv_cold.urgent_signaled = false) :
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs, rcvdData_synAck_bare hnp htaken hlen,
    hlen0, hfin, hsig]
  intro _ _
  refine ⟨by simp, ?_, fun h => (by cases h), fun k hk => (by simp at hk)⟩
  simp [hnext]

/-- `kept_fin_backed` when the row keeps no peer FIN out of order. -/
theorem synAck_kept_fin_backed {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hkf : keptPeerFin row = none) :
    Fld.kept_fin_backed.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ h
  rw [hkf] at h
  cases h

end

/-- The window a connection opens with (RFC 5681 section 3.1, RFC 3390):
IW = min(4*SMSS, max(2*SMSS, 4380)) in segments of SMSS. -/
theorem opened_cwnd {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (hmss : mss.val ≤ 65535) (h : congestion.Congestion.opened mss iss repair = ok cg) :
    cg.mss = mss ∧ cg.cwnd.val = initialWindow mss.val := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  have hiw : ∃ iw : U64, congestion.initial_window mss = ok iw ∧ iw.val = initialWindow mss.val := by
    unfold congestion.initial_window initialWindow initialWindowSegments
    by_cases h1 : mss > 2190#u64
    · have h1v : mss.val > 2190 := h1
      obtain ⟨iw, hiw, hiwv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss)
        (by rw [hmax]; change 2 * mss.val ≤ _; omega))
      exact ⟨iw, by simp [h1, hiw], by simp [h1v, hiwv]⟩
    · have h1v : ¬ (mss.val > 2190) := h1
      by_cases h2 : mss > 1095#u64
      · have h2v : mss.val > 1095 := h2
        obtain ⟨iw, hiw, hiwv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.mul_spec (x := 3#u64)
          (y := mss) (by rw [hmax]; change 3 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
      · have h2v : ¬ (mss.val > 1095) := h2
        obtain ⟨iw, hiw, hiwv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.mul_spec (x := 4#u64)
          (y := mss) (by rw [hmax]; change 4 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
  obtain ⟨iw, hiw, hiwv⟩ := hiw
  unfold congestion.Congestion.opened congestion.Congestion.new at h
  rw [hiw, bind_ok, hlw, bind_ok, bind_ok] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact ⟨rfl, hiwv⟩

/-- The congestion values the `<SYN,ACK>` leaves meet the log side's window
inputs (`endpointTraceUntimed_and_noPending_est_rx`, RFC 5681 section 3.1:
IW at most, one segment after a lost SYN), given that a SYN-SENT row's
recovery is `Timeout` when its SYN was resent (`hrec`, the named input). -/
theorem synAck_cong_inputs {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn B E}
    {p : List Event} {v : CongestionVars}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg rtt kact row)
    (hmss : smss.val ≤ 65535)
    (hrec : synLost p = true → c.incarnation.congestion.recovery = .Timeout)
    (hv : v.cwnd = row.incarnation.congestion.cwnd.val ∧ v.smss = row.incarnation.congestion.mss.val) :
    v.cwnd ≤ initialWindow v.smss ∧ (synLost p = true → v.cwnd ≤ v.smss) := by
  obtain ⟨hm, hcw⟩ := opened_cwnd hmss h.opened
  rw [hv.1, hv.2, h.congestion]
  have hiw : smss.val ≤ initialWindow smss.val := by
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  cases hr : c.incarnation.congestion.recovery with
  | Timeout =>
    simp only
    rw [hm]
    exact ⟨hiw, fun _ => Nat.le_refl _⟩
  | _ =>
    simp only
    rw [hm, hcw]
    refine ⟨Nat.le_refl _, fun hl => ?_⟩
    have := hrec hl
    rw [hr] at this
    cases this

end TcpLayerTopHandshakeSynSentEstFields

#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_snd_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_retrans_timer_ge_lastSend
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_last_send_rto
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_phase_eq
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_receive_mss_ok
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_recv_early_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_early_above_next
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_sent_before
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_written_eq
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_send_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_ack_window_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_no_owed_rst
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_owed_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_live_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ack_allowance_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ack_timer_unacked
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_urgent_floor
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_urgent_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_kept_fin_backed
#print axioms TcpLayerTopHandshakeSynSentEstFields.opened_cwnd
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
