import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Tier1
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.PeerWsOffered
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
  refine ⟨hs.iss, rfl, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro _ _ _ hn
    cases hn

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
  have hps : peerSyn p = none := by
    unfold peerSyn
    rw [List.find?_eq_none]
    intro r hr
    simp [hnp r hr]
  unfold TcpProtoSpec.owedStep
  simp only [hact, settleOwed_of_peerSyn_none (a := a') x _ hps]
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

/-- The send facts of `owed_sync`'s `.ackData` arm on the row a `<SYN,ACK>` establishes: SEG.ACK is
ISS + 1 = SND.MAX, SND.UNA moves to it and SND.NXT is raised to it (`arrive_syn_sent`), and the
resend owed in SYN-SENT, none, is kept. -/
theorem synAck_send_arm {c row : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp}
    {kact : Bool}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cgN rttN kact row)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    row.send.next = row.send.max ∧ row.send.una = row.send.max ∧
      row.incarnation.resend = conn.Resend.No ∧ row.send.iss.val < row.send.una.val := by
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
  have hackmax : ack = c.send.max := UScalar.eq_of_val_eq (by omega)
  have hackv := congrArg UScalar.val hackmax
  have hsend := h.send
  have huna : row.send.una = ack := by show row.incarnation.send.una = ack; rw [hsend]
  have hmx : row.send.max = c.send.max := by
    show row.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : row.send.iss = c.send.iss := by
    show row.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hnx : row.send.next =
      (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) := by
    show row.incarnation.send.next = _; rw [hsend]
  refine ⟨?_, by rw [huna, hmx, hackmax], h.resend.trans hres0, by rw [hiss, huna]; exact h1⟩
  rw [hnx, hmx]
  split
  · exact hackmax
  · rename_i hge
    have hge' : ¬ c.incarnation.send.next.val < ack.val := hge
    have hn' : c.incarnation.send.next.val ≤ c.incarnation.send.max.val := hnext0
    have hav : ack.val = c.incarnation.send.max.val := hackv
    show c.incarnation.send.next = c.incarnation.send.max
    exact UScalar.eq_of_val_eq (by omega)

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
    (hackOwed : row.ack_owed = true)
    (hsend : row.send.next = row.send.max ∧ row.send.una = row.send.max ∧
      row.incarnation.resend = conn.Resend.No ∧ row.send.iss.val < row.send.una.val) :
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
      exact Or.inr (Or.inl ⟨rfl, hackOwed, hsend⟩)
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

/-- `ack_owed_read`: the `<SYN,ACK>` leaves ACK credit. -/
theorem synAck_ack_owed_read {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} :
    Fld.ack_owed_read.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _ _ h0
  have := ackAllowance_snoc_received_pos a' inc.proto x
  omega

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

/-- `crossing_offers` once the SYN,ACK establishes the connection: it asks nothing. -/
theorem synAck_crossing_offers {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hest : established a' (inc.proto ++ [.received x]) = true) :
    Fld.crossing_offers.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ e
  rw [hest] at e
  cases e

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

/-- A SYN-SENT row keeps no peer FIN out of order (`early_fin_below_edge`). -/
theorem synAck_early_fin_far {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hrfin0 : c.recv.fin = false) : c.recv_cold.early_fin = seq.FAR :=
  (hm.early_fin_below_edge (by rw [hst]; trivial) hrfin0).resolve_right (fun h => h.1 hst)

/-- `early_fin_below_edge` when the row keeps no peer FIN marker. -/
theorem synAck_early_fin_below_edge {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfar : row.recv_cold.early_fin = seq.FAR) :
    Fld.early_fin_below_edge.holds lwB lwE l' nm row inc' :=
  fun _ _ => Or.inl hfar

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
theorem keepAlivesUnanswered_noProc_zero (a : Agreed) {p : List Event} (hnp : NoProc p) :
    keepAlivesUnanswered a p = 0 := by
  unfold keepAlivesUnanswered
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq : NoProc q :=
    TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hnp hpe
  have hqe : NoProc (q ++ [e]) :=
    TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  cases e with
  | sent s =>
    have hf : keepAliveForm (sndState a q) s.seg = false := by
      unfold keepAliveForm
      simp [(wnd_synAcked_noProc a q hq).2]
    simp [hf]
  | received r =>
    have hb : (r.d.action == .process) = false := beq_false_of_ne (noProc_snoc_received hqe)
    simp [hb]
  | _ => rfl

theorem keepAlivesUnanswered_snoc_proc (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) : keepAlivesUnanswered a (p ++ [.received x]) = 0 := by
  unfold keepAlivesUnanswered
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp [hact]

theorem lastKeepAliveTime_snoc_proc (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) : lastKeepAliveTime a (p ++ [.received x]) = none := by
  unfold lastKeepAliveTime
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp [hact]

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
    (h4 : ∀ t c, e = .congestion t c → congestionNow tr = none) :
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
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hcr : congestionNow (tr ++ [.received x m]) = none := by
    rw [congestionNow_snoc_ne _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h), hcn]
  have hrep : ∀ (q : List (Entry M)) (n : Nat),
      lastReductionOffset a (q ++ [.report x.t (.urgent n)]) = lastReductionOffset a q :=
    fun q _ => lastReductionOffset_snoc_keep a q _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  cases rtt with
  | none =>
    have hc : lastReductionOffset a (tr ++ [.received x m] ++ [.congestion x.t cg]) =
        lastReductionOffset a tr := by
      rw [lastReductionOffset_snoc_keep a _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ => hcr), hr]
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
        (fun _ _ h => by cases h) (fun _ _ h => by cases h), hr]
    have hcrt : congestionNow (tr ++ [.received x m] ++ [.rtt x.t r]) = none := by
      rw [congestionNow_snoc_ne _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h), hcr]
    have hc : lastReductionOffset a (tr ++ [.received x m] ++ [.rtt x.t r] ++
        [.congestion x.t cg]) = lastReductionOffset a tr := by
      rw [lastReductionOffset_snoc_keep a _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ => hcrt), hrt]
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

/-- `no_pending_obl`: the log side's obligations after the `<SYN,ACK>` and its
reactions (`endpointTraceUntimed_and_noPending_est_rx`). -/
theorem synAck_no_pending_obl {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hno : NoPendingEndpointObligations tcpEndpointConfig a'
      (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg)
      inc.start.isReopened) :
    Fld.no_pending_obl.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries,
    TcpLayerTopHandshakeSynSentEstKept.synAckInc_start]
  exact hno

/-- `agreed_scaling_sync`: scaling is on exactly when the `<SYN,ACK>`, the one
peer SYN, carries Window Scale (RFC 7323 section 2.2; we always offer it). -/
theorem synAck_agreed_scaling_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hws : OptionChoice x.seg.wsValues (ws.map (·.val)))
    (hts : seg.stamps.isSome = true → x.seg.tsValues ≠ []) :
    Fld.agreed_scaling_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_proto]
  intro _ _
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn]
  refine ⟨?_, fun hon => ?_, fun hst => ?_⟩
  rotate_left
  · change row.incarnation.agreed.scaling = conn.Scaling.On at hon
    rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.1] at hon
    cases hw : ws with
    | none => rw [hw] at hon; cases hon
    | some sh =>
      rw [hw] at hws
      refine ⟨x.seg, List.mem_singleton_self _, sh.val, hws, ?_⟩
      change row.incarnation.agreed.send_shift.val = _
      rw [h.agreed, (synAckAgreed_fields _ _ _).2.1]
      show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1.val = _
      rw [hw]
      unfold TcpLayerTopHandshakeSynSentEstFacts.agreeWs effectiveShift
      dsimp only
      split
      · rename_i hgt
        have : (14 : Nat) < sh.val := hgt
        have h14 : (14#u8 : U8).val = 14 := rfl
        rw [h14]; simp [maxShift]; omega
      · rename_i hle
        have : ¬ (14 : Nat) < sh.val := hle
        simp [maxShift]; omega
  · change row.incarnation.agreed.stamps = conn.Stamps.On at hst
    rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.2] at hst
    have hsb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true := by
      cases hb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
      · rw [hb] at hst; cases hst
      · rfl
    unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy at hsb
    have hne := hts (Bool.and_eq_true _ _ |>.mp hsb).2
    cases hv : x.seg.tsValues with
    | nil => exact absurd hv hne
    | cons _ _ => simp [hv]
  show row.incarnation.agreed.scaling = conn.Scaling.On ↔ _
  rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.1]
  cases hw : ws with
  | none =>
    rw [hw] at hws
    have hv : x.seg.wsValues = [] := hws
    simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs, hv,
      TcpLayerTopPeerWsOffered.peerWsOffered_singleton]
  | some sh =>
    rw [hw] at hws
    have hv : sh.val ∈ x.seg.wsValues := hws
    have hne : x.seg.wsValues.isEmpty = false := by
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hv; cases hv
      | cons _ _ => rfl
    simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs, hne,
      TcpLayerTopPeerWsOffered.peerWsOffered_singleton]

/-- `agreed_sack_sync`: SACK is on exactly when the `<SYN,ACK>`, the one peer
SYN, permits it (RFC 2018 section 2); every SYN of ours sent in SYN-SENT
permitted it (`hours`, from `syn_sent_syns`). -/
theorem synAck_agreed_sack_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hsp : TcpSegmentRfc.isYes sack = x.seg.hasSackPermitted)
    (hours : ∀ s ∈ ourSyns inc.proto, s.hasSackPermitted = true) :
    Fld.agreed_sack_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_proto]
  intro _ _ _
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn hnp hact hsyn,
    TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h)]
  have hsack : row.agreed.sack = TcpLayerTopHandshakeSynSentEstFacts.sackOf sack := by
    have keep : ∀ (a : conn.Agreed) (e : conn.Ecn) (f : U8),
        (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed a e f).sack = a.sack := by
      intro a e f
      unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
      exact (apply_ite conn.Agreed.sack _ _ _).trans (ite_self _)
    show row.incarnation.agreed.sack = _
    rw [h.agreed]
    exact (keep _ _ _).trans rfl
  rw [hsack]
  refine ⟨?_, fun _ hne => ?_⟩
  · show _ ↔ x.seg.hasSackPermitted = true
    rw [← hsp]
    cases sack <;> simp [TcpLayerTopHandshakeSynSentEstFacts.sackOf, TcpSegmentRfc.isYes]
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨s, hs, hours s hs⟩

/-- The effective send MSS `agree` sets is at most SendMSS capped by this
end's MSS, less the Timestamps option when it is on (RFC 9293 section 3.7.1:
Eff.snd.MSS = min(SendMSS + 20, MMS_S) - TCPhdrsize - IPoptionsize). -/
theorem synAck_smss_le {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row) :
    smss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (match row.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0) := by
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss _ smss h.send_mss
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).2.2.2.2
  have hends : row.incarnation.ends = c.incarnation.ends := h.ends
  have h4 : conn.MSS_V4.val = 1460 := by simp [conn.MSS_V4]
  have h6 : conn.MSS_V6.val = 1220 := by simp [conn.MSS_V6]
  show smss.val ≤
    min (TcpLayerTier1.peerSendMss c.incarnation.ends.network mss)
      (match row.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
    (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
  rw [hstp, hends, hv]
  unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy TcpLayerTier1.ownMss
  cases hn : c.incarnation.ends.network <;>
    cases hb : (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;>
    simp only [hb, h4, h6, ↓reduceIte, Bool.false_eq_true] <;>
    exact sub_min_le _ _ _ _

/-- `agreed_sync` under the `Agreed` the `<SYN,ACK>` fixes
(`synAckSpecAgreed`): the effective send MSS is at most SendMSS capped by
this end's MSS, less the Timestamps option (RFC 9293 section 3.7.1), the
shifts and Timestamps are the row's, and no SYNs crossed. -/
theorem synAck_agreed_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hnp : NoProc inc.proto) (hackf : x.seg.header.flags.ack = true) :
    Fld.agreed_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  subst ha
  have hag := h.agreed
  have hsm : row.incarnation.agreed.send_mss = smss := by rw [hag]; exact (synAckAgreed_fields _ _ _).1
  have hss : row.incarnation.agreed.send_shift =
      (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1 := by rw [hag]; exact (synAckAgreed_fields _ _ _).2.1
  have hrs : row.incarnation.agreed.receive_shift =
      (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1 := by rw [hag]; exact (synAckAgreed_fields _ _ _).2.2.1
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [hag]; exact (synAckAgreed_fields _ _ _).2.2.2.2
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨?_, ?_, ?_, ?_, rfl, fun _ hc => ?_⟩
  · show row.incarnation.agreed.send_mss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (match row.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [hsm]
    exact synAck_smss_le h
  · show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1.val =
      row.incarnation.agreed.receive_shift.val
    rw [hrs]
  · show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1.val =
      row.incarnation.agreed.send_shift.val
    rw [hss]
  · show TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg =
      (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
    rw [hstp]
    cases TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg <;> rfl
  · rw [crossingSyns_snoc_synAck hnp hackf] at hc
    cases hc

/-- `alive_sync`: the `<SYN,ACK>` answers every keep-alive (none was sent in
SYN-SENT), `heard` set the heard and keep-alive clocks to now when idle is
on, and no zero-window probe was sent or answered (RFC 9293 sections 3.8.4,
3.8.6.1). -/
theorem synAck_alive_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (huna0 : c.send.una = c.send.iss) (hxt : x.t = c.now.val) :
    Fld.alive_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hold := rowMatchesInc_field hm .alive_sync
  have hpu := rowMatchesInc_field hm .syn_probe_unanswered
  simp only [Fld.holds] at hold hpu
  have hp0 : c.probe_answered = conn.Answered.No := hpu hft huna0
  have hk0 := keepAlivesUnanswered_noProc_zero inc.agreed hnp
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _
  refine ⟨?_, fun hon => ?_, fun _ => ?_,
    fun _ t0 h0 => by rw [lastKeepAliveTime_snoc_proc _ _ _ hact] at h0; cases h0⟩
  · rw [keepAlivesUnanswered_snoc_proc _ _ _ hact]
    show row.incarnation.probes_unanswered.val ≤ 0
    cases hi : c.incarnation.idle with
    | Off =>
      obtain ⟨-, hpr, -⟩ := h.idle_off hi
      have hc0 : c.incarnation.probes_unanswered.val ≤ 0 := by
        have := (hold hft).1
        rw [hk0] at this
        exact this
      rw [hpr]
      exact hc0
    | On =>
      obtain ⟨-, hpr, -⟩ := h.idle_on hi
      rw [hpr]
      simp
  · have hi : c.incarnation.idle = .On := by rw [← h.idle]; exact hon
    obtain ⟨hlh, -, -, hkf, -⟩ := h.idle_on hi
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, lastKeepAliveTime_snoc_proc _ _ _ hact]
    have hmem : ∀ r ∈ (rxs inc.proto ++ [x]).filter (fun r => r.d.action == .process), r = x := by
      intro r hr
      rw [List.filter_append, List.mem_append] at hr
      rcases hr with hr | hr
      · have hp := (List.mem_filter.mp hr).2
        simp only [beq_iff_eq] at hp
        exact absurd hp (hnp r (List.mem_filter.mp hr).1)
      · exact List.mem_singleton.mp (List.mem_of_mem_filter hr)
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ h0 => by cases h0⟩
    · rw [hmem r hr, hxt]
      exact Nat.le_of_eq (by
        show c.now.val = row.incarnation.last_heard.val
        rw [hlh])
    · rw [hmem r hr, hxt]
      exact Nat.le_of_eq (by
        show c.now.val = row.incarnation.keep_alive_from.val
        rw [hkf])
  · rw [probesAnswered_synAck _ hnp]
    have hpa : row.incarnation.probe_answered = conn.Answered.No := by
      rw [h.probe_answered]; exact hp0
    constructor
    · rintro ⟨-, hy⟩
      cases (hpa.symm.trans hy)
    · intro hf
      cases hf

/-- Karn's marker is off on the ESTABLISHED row: it was on only for our SYN,
which SEG.ACK acknowledges (RFC 6298 section 3), so `sample_from_ack`
cleared it. -/
theorem synAck_karn_off {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hmax : c.send.max.val = c.send.iss.val + 1) (hack : ack.val = c.send.iss.val + 1) :
    row.karn.active = false := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hk := rowMatchesInc_field hm .karn_sync
  simp only [Fld.holds] at hk
  have hka : kact = false := by
    cases hkt : kact
    · rfl
    · obtain ⟨h1, h2⟩ := h.karn_kept hkt
      obtain ⟨-, h3, -⟩ := (hk hft).1 h1
      have h3' : c.incarnation.karn.seq.val ≤ c.incarnation.send.max.val := h3
      have hmax' : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1 := hmax
      have hack' : ack.val = c.incarnation.send.iss.val + 1 := hack
      omega
  show row.incarnation.karn.active = false
  rw [h.karn]
  exact hka

/-- `karn_sync`: the marker is off and nothing is outstanding. -/
theorem synAck_karn_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hk : row.karn.active = false) (heq : row.send.una = row.send.max) :
    Fld.karn_sync.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _
  refine ⟨fun ha => (by rw [hk] at ha; cases ha), fun _ _ => ?_,
    fun ha => (by rw [hk] at ha; cases ha)⟩
  intro _ _ _ _ _ _ _ y hy hlt _
  rw [heq] at hy
  exact absurd (Nat.lt_of_le_of_lt hy hlt) (Nat.lt_irrefl _)

/-- `rcv_sync` after a bare `<SYN,ACK>`: RCV.NXT = SEG.SEQ + 1, no FIN, no
ACK sent yet, nothing queued (RFC 9293 section 3.10.7.3). -/
theorem synAck_rcv_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hlen : x.seg.segLen = 1)
    (hq : x.d.queued = []) (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hseqw : x.seg.header.seq = UInt32.ofNat row.recv.irs.val)
    (hnext : row.recv.next.val = row.recv.irs.val + 1)
    (hfin : row.recv.fin = false) (hkf : keptPeerFin row = none) :
    Fld.rcv_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hrs := receiveState_synAck_bare (a' := a') hnp htaken hlen
  have hsa' := sentAcks_synAck (a' := a') (x := x) hnp hsa0
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨_, hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x.seg.header.seq + 1 = UInt32.ofNat row.recv.next.val
    rw [hnext, ofNat_succ, hseqw]
  · show false = row.recv.fin
    rw [hfin]
  · intro _
    show (none : Option UInt32) = keptPeerFin row
    rw [hkf]
  · unfold peerFinSeq
    rw [hrs, hfin]
    rfl
  · intro w hw
    rw [hsa'] at hw
    cases hw
  · intro sa hsa
    rw [hsa'] at hsa
    cases hsa
  · intro y hy
    have hy' : y ∈ x.d.queued := hy
    rw [hq] at hy'
    cases hy'

/-- `ts_sync` of the row: with Timestamps on, the timestamp state starts at
the `<SYN,ACK>`'s TSval, TS.Recent recorded now (RFC 7323 sections 3.2, 4.3),
and no data octet was sent in SYN-SENT. -/
theorem synAck_ts_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (htsv : x.d.tsVal = seg.stamps.map (fun p => UInt32.ofNat p.1.val))
    (hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1)
    (hxt : x.t = c.now.val)
    (hbytes : ∀ t, bytesSent inc.proto t = 0)
    (htsb : c.send_cold.ts_bytes.val < 2147483648)
    (htsat : c.send_cold.ts_bytes_at.val ≤ c.now.val)
    (hle : nxt.val ≤ row.recv.next.val)
    (hedge : row.recv.edge.val - nxt.val ≤ 1073741824) :
    Fld.ts_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [h.agreed]
    exact (synAckAgreed_fields _ _ _).2.2.2.2
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ hon
  have hsb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true := by
    cases hs : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
    · have h2 : row.incarnation.agreed.stamps = .On := hon
      simp [hstp, hs] at h2
    · rfl
  have hsome : seg.stamps.isSome = true := by
    have := hsb
    unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy at this
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨⟨v, _⟩, hsv⟩ := Option.isSome_iff_exists.mp hsome
  have hts : tsState a' (inc.proto ++ [.received x]) = some
      { st := { tsRecent := UInt32.ofNat v.val, tsRecentValid := true,
                lastAckSent := x.seg.header.seq + 1 },
        lastSegmentMs := x.t, lastRecordMs := x.t } := by
    rw [tsState_synAck hnp hact hsyn]
    unfold tsInitFrom
    simp only [htsv, hsv, Option.map_some]
  have hb' : ∀ t, bytesSent (inc.proto ++ [.received x]) t = 0 := by
    intro t
    rw [TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx, hbytes]
  have hsc : row.incarnation.send_cold = c.incarnation.send_cold := h.send_cold
  refine ⟨fun _ => (by simp [hts]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show row.incarnation.send_cold.ts_bytes.val < 2147483648
    rw [hsc]; exact htsb
  · show row.incarnation.send_cold.ts_bytes_at.val ≤ row.now.val
    rw [hsc, h.now]; exact htsat
  · intro t
    simp [hb']
  · simp [hb']
  · intro t _
    simp [hb']
  · intro tc htc
    rw [hts] at htc
    obtain rfl := Option.some.inj htc
    refine ⟨?_, ?_, ?_, fun hv => (by cases hv), ?_, ?_⟩
    · show UInt32.ofNat v.val = UInt32.ofNat row.incarnation.ts_recent.val
      rw [h.ts_recent]
      simp [hsb, hsv]
    · show x.seg.header.seq + 1 = UInt32.ofNat row.incarnation.last_ack_sent.val
      rw [h.last_ack_sent, hlas]
    · show x.t = row.incarnation.recv_cold.ts_recent_at.val
      rw [h.ts_recent_at]
      simp [hsb, hxt]
    · show row.incarnation.last_ack_sent.val ≤ row.recv.next.val
      rw [h.last_ack_sent]; exact hle
    · show row.recv.edge.val - row.incarnation.last_ack_sent.val ≤ 1073741824
      rw [h.last_ack_sent]; exact hedge


theorem opened_fields {mss iss : U64} {repair : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss repair = ok cg) :
    cg.duplicate_acks = 0#u64 ∧ cg.recovery = .None ∧ cg.mss = mss := by
  unfold congestion.Congestion.opened congestion.Congestion.new at h
  obtain ⟨out, hout, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
  obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
  obtain rfl := TcpLayerArrive.ok_inj hout
  obtain rfl := TcpLayerArrive.ok_inj h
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

/-- `cong_sync` after the `<SYN,ACK>`: the congestion state `opened` set
(IW, no duplicate ACK, no recovery, RFC 5681 section 3.1), logged by the
reaction's congestion record; no loss episode, no post-RTO RecoveryPoint, and
the `<SYN,ACK>` is the last processed ACK. -/
theorem synAck_cong_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hacks : acksNew a' inc.proto x = true)
    (hno_loss : ∀ e ∈ entries inc.log, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hrp : ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1))
    (hcgv : cg.cwnd = row.congestion.cwnd.val ∧ cg.ssthresh = row.congestion.ssthresh.val ∧
      cg.smss = row.congestion.mss.val)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hwin : x.seg.header.window.toNat = seg.window.val)
    (heq : row.send.una = row.send.max) :
    Fld.cong_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hnoloss' : ∀ e ∈ entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg,
      ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases List.mem_append.mp he with he | he
    · exact hno_loss e he ti y
    · rintro rfl
      exact (TcpLayerTopHandshakeEstRxTrace.estBurst_not_mem_misc x m rtt cg urg).2.2.2.2.2.1 ti y he
  have hle := lossEpisode_none_none a' _ hnoloss'
  have hrpn := rtoRecoveryPoint_synAck (rtt := rtt) (cg := cg) (urg := urg) (m := m) hs hnp hact
    hackf hack hackw hacks hrp
  have hcong : row.incarnation.congestion.duplicate_acks = 0#u64 ∧
      row.incarnation.congestion.recovery = .None ∧ row.incarnation.congestion.mss = smss := by
    obtain ⟨h1, h2, h3⟩ := opened_fields h.opened
    rw [h.congestion]
    cases c.incarnation.congestion.recovery <;> exact ⟨h1, h2, h3⟩
  have hsm : row.incarnation.agreed.send_mss = smss := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).1
  have hfilt : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.filter_append]
    have h0 : (rxs inc.proto).filter
        (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact hnp r hr hp.1
    rw [h0]
    simp [hact, hackf]
  subst ha
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries, synAckInc_proto]
  intro _ _
  refine ⟨⟨cg, TcpLayerTopHandshakeEstRxTrace.congestionNow_estBurst _ _ _ _ _ _, hcgv⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show row.incarnation.agreed.send_mss.val ≤ row.incarnation.congestion.mss.val
    exact Nat.le_of_eq (by rw [hsm, hcong.2.2])
  · show row.incarnation.congestion.mss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (match row.incarnation.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [hcong.2.2]
    exact synAck_smss_le h
  · show row.incarnation.congestion.duplicate_acks.val ≥ 3 ↔ _
    rw [hcong.1, TcpLayerTopHandshakeEstRxTrace.dupAcks_estBurst _ _ x m rtt cg urg hacks]
    simp
  · intro _
    show row.incarnation.congestion.duplicate_acks.val = _
    rw [hcong.1, TcpLayerTopHandshakeEstRxTrace.dupAcks_estBurst _ _ x m rtt cg urg hacks]; simp
  · show row.incarnation.congestion.recovery = .Fast ↔ _
    rw [hcong.2.1, TcpLayerTopHandshakeEstRxTrace.inRecovery_estBurst _ _ x m rtt cg urg hacks, hle]
    simp
  · intro hr
    rw [TcpLayerTopHandshakeEstRxTrace.inRecovery_estBurst _ _ x m rtt cg urg hacks] at hr
    cases hr
  · intro ep hep
    rw [hle] at hep
    cases hep
  · refine ⟨fun hne => absurd hrpn hne, fun rp hrp' => ?_⟩
    rw [hrpn] at hrp'
    cases hrp'
  · show row.incarnation.has_rx_ack_window = true ↔ _
    rw [h.has_rx_ack_window, hfilt]
    simp
  · intro r hr
    rw [hfilt] at hr
    simp only [List.getLast?_singleton, Option.some.injEq] at hr
    subst hr
    show row.incarnation.last_rx_ack_window.val = _
    rw [h.last_rx_ack_window]
    exact hwin.symm
  · refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss
      simp only [synAckInc_agreed, synAckInc_entries]
      rw [hle]
      show row.incarnation.send_cold.prev_loss_end = 0#u64
      rw [h.send_cold]
      exact hprev
    · dsimp only [rowAvoidanceHistory]
      intro _ _ _ _ _ _ y hy hlt
      rw [heq] at hy
      exact absurd (Nat.lt_of_le_of_lt hy hlt) (Nat.lt_irrefl _)
    · dsimp only [rowRepairHistory]
      intro i x0 _ _ _ hrep
      exfalso
      simp only [synAckInc_agreed, synAckInc_entries] at hrep
      unfold repairs at hrep
      rw [lossEpisode_none_none _ _ (fun e he => hnoloss' e (List.mem_of_mem_take he))] at hrep
      cases hrep

/-- `ecn_sync` after the `<SYN,ACK>` (RFC 3168 sections 6.1.1, 6.1.2): ECN is
on once our ECN-setup SYN met an ECN-setup SYN-ACK; no ECE is owed (the
`<SYN,ACK>` carries no honored CE, and none was owed in SYN-SENT); CWR and the
"reduced this window" test are the SYN-SENT log's; no ECE hold runs. -/
theorem synAck_ecn_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true)
    (hmax : c.send.max.val = c.send.iss.val + 1)
    (hack : ack.val = c.send.iss.val + 1) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hcn : congestionNow (entries inc.log) = none)
    (hce : x.d.ceHonored = false)
    (hece : c.ecn.ece_owed = false) (_hhold : c.ecn.timer_hold = false)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8))) :
    Fld.ecn_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hold := rowMatchesInc_field hm .ecn_sync
  have hsyns := rowMatchesInc_field hm .syn_sent_syns
  simp only [Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o10, o11, o12⟩ := hold hft
  have hecn : row.incarnation.ecn = c.incarnation.ecn := h.ecn
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row.incarnation.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true := isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : c.ecn.enabled = .On := by
      revert hen
      cases c.ecn.enabled <;> simp
    rw [h.agreed]
    exact synAckAgreed_ecn_on _ _ _
      (Or.inr ⟨hen', by rw [← hflags]; exact isEcnSetupSynAck_of hxe hackf⟩)
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := o4.mp hh
      rw [hece] at this
      cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred := reducedThisWindow_synAck (a' := a') (m := m) (rtt := rtt) (cg := cg) (urg := urg)
    hnp hact hackf (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una])
    (by rw [hackw, hs.una, hack, ofNat_succ]) hcn
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ⟨fun hr => ?_, ?_, ?_⟩⟩
  · rw [hect] at he
    have h1 := o1 he
    show row.incarnation.agreed.ecn = .On
    rw [h.agreed]
    exact synAckAgreed_ecn_on _ _ _ (Or.inl h1)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2
      simpa using h2
    exact hon t ht hte hxe
  · rw [he1]
    show false = true ↔ row.incarnation.ecn.ece_owed = true
    rw [hecn]
    have h0 : c.incarnation.ecn.ece_owed = false := hece
    simp [h0]
  · rw [hcwr] at hp
    show row.incarnation.ecn.cwr_owed = true
    rw [hecn]
    exact o5 hp
  · rw [hect] at he
    rw [hcwr]
    have h2 : row.incarnation.ecn.cwr_owed = true := hco
    rw [hecn] at h2
    exact o6 h2 he
  · have hu : row.incarnation.send.una = ack := by simp [h.send]
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hr' : row.incarnation.send.una.val < row.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.incarnation.send).val ≤ row.incarnation.ecn.reduced_until.val := hr
    rw [hu, hde, hecn] at hr'
    have hmax' : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1 := hmax
    have hack' : ack.val = c.incarnation.send.iss.val + 1 := hack
    have hle := TcpLayerTier1.eceDataEnd_le_max c.incarnation.send
    have hru : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤
        c.incarnation.ecn.reduced_until.val := by
      rcases hr' with h1 | h1
      · omega
      · exact h1
    rw [hred]
    exact o7 (Or.inr hru)
  · intro i x0 m0 hi hp _ _ _ cc hcc _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp
    · by_cases hieq : i = (entries inc.log).length
      · subst hieq
        rw [show (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg).take
            (entries inc.log).length = entries inc.log by simp, hcn] at hcc
        cases hcc
      · rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons,
          List.getElem?_append_right (by omega)] at hi
        obtain ⟨k, hk⟩ : ∃ k, i - (entries inc.log).length = k + 1 :=
          ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [hk, List.getElem?_cons_succ] at hi
        have hre := TcpLayerTopHandshakeEstRxTrace.estTail_all_reaction (M := Msg) x.t rtt cg urg _
          (List.mem_of_getElem? hi)
        cases hre
  · -- the reduction window's offsets: the `<SYN,ACK>` records no reduction and sends nothing
    have hu : row.incarnation.send.una = ack := by simp [h.send]
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hr' : row.incarnation.send.una.val < row.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.incarnation.send).val ≤ row.incarnation.ecn.reduced_until.val := hr
    rw [hu, hde, hecn] at hr'
    have hmax' : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1 := hmax
    have hack' : ack.val = c.incarnation.send.iss.val + 1 := hack
    have hle := TcpLayerTier1.eceDataEnd_le_max c.incarnation.send
    have hru : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤
        c.incarnation.ecn.reduced_until.val := by
      rcases hr' with h1 | h1
      · omega
      · exact h1
    obtain ⟨off, hl, -, h3⟩ := o10 (Or.inr hru)
    have hlro : lastReductionOffset a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = some off := by
      rw [lastReductionOffset_estBurst a' _ x m rtt cg urg hcn,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
      exact hl
    have hsn : sentNew a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) =
        sentNew inc.agreed (entries inc.log) := by
      rw [TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
    exact ⟨off, hlro, fun _ => Or.inl (by rw [hsn]; exact h3 hru), fun _ => by rw [hsn]; exact h3 hru⟩
  · -- The SYN acknowledgment preserves the reduction ceiling.
    have hmx : row.incarnation.send.max = c.incarnation.send.max := by simp [h.send]
    have hiss : row.send.iss = c.send.iss := by simp [h.send]
    change row.incarnation.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send
    rw [TcpLayerTier1.ecnReductionCeiling_congr hiss hmx, hecn]
    exact o11
  · -- the marker's cover: the `<SYN,ACK>` records no reduction, sends nothing and keeps the
    -- data end, ISS and `reduced_until`; the old row was SYN-SENT, so the old guard holds
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hiss : row.incarnation.send.iss = c.incarnation.send.iss := by simp [h.send]
    intro _ off hoff
    rw [lastReductionOffset_estBurst a' _ x m rtt cg urg hcn,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp'] at hoff
    rw [TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
    have hcov := o12 (Or.inr hst) off hoff
    show off + (max (TcpLayerTier1.eceDataEnd row.incarnation.send).val
      (row.incarnation.send.iss.val + 1) - row.incarnation.ecn.reduced_until.val) ≤ _
    rw [hde, hiss, hecn]
    exact hcov


/-- `rto_sync` after the `<SYN,ACK>`, with the estimator containment carried
for the new log. The native estimator runs `begin_data` (RFC 6298 section
5.7) and then takes the ACK's sample if any (`hobs`: none logged and the
estimator unchanged, or the logged sample is the one it observed, RFC 6298
sections 2 and 3). -/
theorem synAck_rto_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c row : conn.Conn Bf Rn} {dataRtt : fictionet_core.rtt.Tcp}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hnp : NoProc inc.proto)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (hcfg : c.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (hcont : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.incarnation.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hobs : (rtt = none ∧ row.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) :
    Fld.rto_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto a' (entries (synAckInc inc a' x m rtt cg urg).log)).estimate := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hold := rowMatchesInc_field hm .rto_sync
  simp only [Fld.holds] at hold
  obtain ⟨hrto0, hss0⟩ := hold hft
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hA := TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a'
    tcpEndpointConfig.rto hnp'
  have hnest : established a' (proj (entries inc.log)) = false :=
    TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false a' hnp
  obtain ⟨r1, r2, r3⟩ :=
    rtoAfter_snoc_establish tcpEndpointConfig.rto a' (entries inc.log) x m hnest hest
  rw [← hA] at r1 r2
  obtain ⟨d, hd1, hdv⟩ :=
    TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
  rw [hdata] at hd1
  obtain rfl := TcpLayerArrive.ok_inj hd1
  have hdrto : (RttProofs.tcp dataRtt).rto =
      (if c.incarnation.rtt.short_syn_timeout then 3000 else c.incarnation.rtt.rto.val) :=
    (congrArg (fun s => s.rto) hdv).trans rfl
  have hdss : (RttProofs.tcp dataRtt).shortSynTimeout = false :=
    (congrArg (fun s => s.shortSynTimeout) hdv).trans rfl
  have hdest : (RttProofs.tcp dataRtt).estimate = (RttProofs.tcp c.incarnation.rtt).estimate :=
    (congrArg (fun s => s.estimate) hdv).trans rfl
  have hestR : established a' (proj (entries inc.log ++ [.received x m])) = true := by
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact hest
  have hpc : ∀ (q : List (Entry Msg)) (t : Nat) (cv : CongestionVars),
      proj (q ++ [Entry.congestion t cv]) = proj q := by
    intro q t cv
    rw [TcpProtoSpec.SendStream.proj_append]; simp [proj, Entry.event?]
  have hpt : ∀ (q : List (Entry Msg)) (t r : Nat), proj (q ++ [Entry.rtt t r]) = proj q := by
    intro q t r
    rw [TcpProtoSpec.SendStream.proj_append]; simp [proj, Entry.event?]
  have hent : entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg =
      (entries inc.log ++ [.received x m] ++ (rtt.map fun r => Entry.rtt x.t r).toList) ++
        [Entry.congestion x.t cg] ++ (urg.map fun n => Entry.report x.t (.urgent n)).toList := by
    cases rtt <;> cases urg <;> simp [TcpLayerTopHandshakeEstRxTrace.estBurst]
  have htail : ∀ q : List (Entry Msg), established a' (proj q) = true →
      rtoAfter tcpEndpointConfig.rto a' (q ++ [Entry.congestion x.t cg] ++
        (urg.map fun n => Entry.report x.t (.urgent n)).toList) =
        rtoAfter tcpEndpointConfig.rto a' q := by
    intro q hq
    have hc : rtoAfter tcpEndpointConfig.rto a' (q ++ [Entry.congestion x.t cg]) =
        rtoAfter tcpEndpointConfig.rto a' q :=
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ q _ hq trivial
    cases urg with
    | none =>
      show rtoAfter tcpEndpointConfig.rto a' (q ++ [Entry.congestion x.t cg] ++ []) = _
      rw [List.append_nil, hc]
    | some n =>
      show rtoAfter tcpEndpointConfig.rto a'
        (q ++ [Entry.congestion x.t cg] ++ [Entry.report x.t (.urgent n)]) = _
      rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _
        (by rw [hpc]; exact hq) trivial, hc]
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries]
  rw [hent]
  rcases hobs with ⟨rfl, hrow⟩ | ⟨r, obs, valid, rfl, helig, hdelta, hrow⟩
  · have e0 : entries inc.log ++ [Entry.received x m] ++
        ((none : Option Nat).map fun r => Entry.rtt x.t r).toList =
        entries inc.log ++ [Entry.received x m] := by simp
    rw [e0, htail _ hestR, r1, r2, r3, hrow]
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_⟩
    · have hd : (dataRtt.rto.val : Rat) =
          ((if c.incarnation.rtt.short_syn_timeout then 3000 else c.incarnation.rtt.rto.val : Nat) :
            Rat) := by
        rw [← hdrto]; rfl
      show (if (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn then (3000 : Rat)
          else (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto) ≤
        (dataRtt.rto.val : Rat)
      rw [hd]
      have hss : c.incarnation.rtt.short_syn_timeout =
          (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn := hss0
      rw [← hss]
      cases c.incarnation.rtt.short_syn_timeout
      · simpa using hrto0
      · simp
    · exact hdss
    · rw [hdest]
      exact hcont
  · have hq : established a' (proj (entries inc.log ++ [.received x m] ++ [Entry.rtt x.t r])) =
        true := by rw [hpt]; exact hestR
    have e1 : entries inc.log ++ [Entry.received x m] ++
        ((some r).map fun r => Entry.rtt x.t r).toList =
        entries inc.log ++ [Entry.received x m] ++ [Entry.rtt x.t r] := rfl
    rw [e1, htail _ hq]
    have horizon : (rtoAfter tcpEndpointConfig.rto a'
        (entries inc.log ++ [.received x m] ++ [.rtt x.t r])).rto ≤ (RttSpec.clockLimit : Rat) := by
      rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_rtt_est _ _ _ _ _ hestR]
      dsimp only
      change min (60000 : Rat) _ ≤ _
      exact le_trans (min_le_left _ _) (by decide)
    have hshort : (RttProofs.tcp dataRtt).shortSynTimeout =
        (rtoAfter tcpEndpointConfig.rto a' (entries inc.log ++ [.received x m])).shortSyn := by
      rw [r3]; exact hdss
    have hcont' : RttSpec.Precision.ContainsEstimate (RttProofs.tcp dataRtt).estimate
        (rtoAfter tcpEndpointConfig.rto a' (entries inc.log ++ [.received x m])).estimate := by
      rw [r2, hdest]; exact hcont
    generalize hR : entries inc.log ++ [Entry.received x m] = R at hshort hcont' hestR horizon ⊢
    obtain ⟨estimate, short, conservative⟩ :=
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_rtt_observe (Message := Msg) tcpEndpointConfig.rto a'
        R x.t r ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp dataRtt) (RttProofs.tcp row.rtt) obs hestR rfl rfl
        (by dsimp; rw [hcfg]; rfl) (by dsimp; rw [hcfg]; rfl) (by dsimp; rw [hcfg]; rfl)
        hcont' hshort helig hdelta hrow horizon
    exact ⟨fun _ => ⟨conservative, short⟩, estimate⟩

end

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
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_crossing_offers
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_urgent_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_kept_fin_backed
#print axioms TcpLayerTopHandshakeSynSentEstFields.opened_cwnd
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
#print axioms TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc
#print axioms TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_noProc_zero
#print axioms TcpLayerTopHandshakeSynSentEstFields.probesAnswered_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.crossingSyns_snoc_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.tsState_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.sentAcks_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_no_pending_obl
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_scaling_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_sack_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_alive_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_karn_off
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_karn_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rcv_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ts_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none
#print axioms TcpLayerTopHandshakeSynSentEstFields.rtoRecoveryPoint_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.reducedThisWindow_synAck
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_ecn_on
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_smss_le
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_cong_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ecn_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.rtoAfter_snoc_establish
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync
