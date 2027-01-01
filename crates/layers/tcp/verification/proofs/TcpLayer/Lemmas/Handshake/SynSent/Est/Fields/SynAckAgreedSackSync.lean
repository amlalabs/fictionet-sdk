import TcpLayer.Lemmas.Cookie.NoRebuilt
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.EstRxTrace.WrittenEstBurst
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Row.Edge.Handshake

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

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `SynSentSnd` from the old row's match. -/
theorem synSentSnd_of_match {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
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
      max_window := W,
      taken := W,
      edge := core.num.U64.saturating_add ack W }) :
    Fld.snd_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- The first window is that of the `<SYN,ACK>`, and its right edge is the highest one offered
(`edge_sync`). -/
theorem synAck_edge_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack irs W : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1) (maxLim : c.send.iss.val < seq.LIMIT.val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hw : peerWindow x.seg 0 = W.val) (width : W.val ≤ 65535)
    (hsend : row.incarnation.send = { c.incarnation.send with
      una := ack,
      next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
      window := W,
      wl1 := irs,
      wl2 := ack,
      max_window := W,
      taken := W,
      edge := core.num.U64.saturating_add ack W }) :
    Fld.edge_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed]
  intro _ _
  have sameSnd := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc a' inc.agreed _ hnp
  have next : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hack, ofNat_succ]
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have right : (core.num.U64.saturating_add ack W).val = ack.val + W.val := by
    rw [core.num.U64.saturating_add_val_eq]
    scalar_tac
  rw [sndState_synAckInc hs hnp hact hackf hack hackw, synAckInc_proto,
    TcpLayerEdge.maxOfferedEdge_synAck hnp hact hackf (by rw [sameSnd, hs.iss]; rfl)
      (by rw [sameSnd, next, TcpProtoSpec.SendStream.le32_iff]
          simp only [TcpProtoSpec.SendStream.u32_sub_toNat, UInt32.toNat_add, UInt32.toNat_one]
          omega)
      (by rw [sameSnd, next, hs.nxt, hs.una, TcpProtoSpec.SendStream.le32_iff]
          simp),
    hackw, hw, show row.send = _ from hsend]
  exact .of_first right (show W.val ≤ 1073725440 by omega) (fun _ => ⟨rfl, rfl⟩)

/-- `last_send_rto`: no sequence position is outstanding in the log. -/
theorem synAck_last_send_rto {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) :
    Fld.last_send_rto.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.phase_eq.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  unfold phase rowPhase
  rw [hest]
  rcases hst with hst | hst <;> rw [hst] <;> simp

/-- `receive_mss_ok` of the row `SynAckRowFacts` describes. -/
theorem synAck_receive_mss_ok {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc' : Inc Msg}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg rtt kact row)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss c.incarnation.ends.network deviceMtu) :
    Fld.receive_mss_ok.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _
  show row.incarnation.agreed.receive_mss = TcpEffect.deviceMss row.incarnation.ends.network deviceMtu
  rw [h.agreed, synAckAgreed_receive_mss, receive_mss_bound h.receive_mss, h.ends]
  exact hrm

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
    Fld.sent_before.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- `written_eq` of the ESTABLISHED row, from the SYN-SENT row's. -/
theorem synAck_written_eq {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {ack : U64}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent) (hnp : NoProc inc.proto)
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hmx : row.send.max = c.send.max)
    (hiss : row.send.iss = c.send.iss) (hbuf : row.send_buffer = c.send_buffer) :
    Fld.written_eq.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hfin : ourFinSeq inc.proto = none)
    (huna0 : c.send.una = c.send.iss) (hack : ack.val = c.send.iss.val + 1)
    (huna : row.send.una = ack) (hiss : row.send.iss = c.send.iss)
    (hfinr : row.send.fin = c.send.fin) (hbuf : row.send_buffer = c.send_buffer) :
    Fld.send_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.rx_ack_window_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx,
    List.filter_append, hhas, ↓reduceIte]
  intro _
  simp [hact, hackf, hwin]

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
  cases demandedReply a' p x <;> simp [queueDemand_ordinary]

/-- `no_owed_rst`: the `<SYN,ACK>` adds no reset to the replies owed. -/
theorem synAck_no_owed_rst {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) :
    Fld.no_owed_rst.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    (hackOwed : row.ack_owed = true)
    (hsend : row.send.next = row.send.max ∧ row.send.una = row.send.max ∧
      row.incarnation.resend = conn.Resend.No ∧ row.send.iss.val < row.send.una.val) :
    Fld.owed_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- `live_sync`: the connection stays live, synchronized now. -/
theorem synAck_live_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hst' : row.state = .Established ∨ row.state = .CloseWait)
    (hact : x.d.action = .process)
    (hest : established a' (inc.proto ++ [.received x]) = true) :
    Fld.live_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- `ack_allowance_sync`: the `<SYN,ACK>` is a segment to acknowledge, and the
SYN-SENT row has counted none unacknowledged. -/
theorem synAck_ack_allowance_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hunack : row.recv.unacknowledged = 0#u8) (answered : x.replyWithheld = false) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, ackAllowance_snoc_rx _ _ _ answered]
  intro _ _
  refine ⟨?_, fun h => (by cases h), fun _ => Or.inl ?_⟩
  · rw [hunack]; exact Nat.zero_le _
  · split <;> omega

/-- `crossing_offers` once the SYN,ACK establishes the connection: it asks nothing. -/
theorem synAck_crossing_offers {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hest : established a' (inc.proto ++ [.received x]) = true) :
    Fld.crossing_offers.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.rx_urgent_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs, rcvdData_synAck_bare hnp htaken hlen,
    hlen0, hfin, hsig]
  intro _ _
  refine ⟨by simp, ?_, fun h => (by cases h), fun _ k hk => (by simp at hk)⟩
  simp [hnext]

/-- A SYN-SENT row keeps no peer FIN out of order (`early_fin_below_edge`). -/
theorem synAck_early_fin_far {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hrfin0 : c.recv.fin = false) : c.recv_cold.early_fin = seq.FAR :=
  (hm.early_fin_below_edge (by rw [hst]; trivial) hrfin0).resolve_right (fun h => h.1 hst)

end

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
    (hrec : synLost p = true → c.incarnation.congestion.recovery = .Timeout)
    (hv : v.cwnd = row.incarnation.congestion.cwnd.val ∧ v.smss = row.incarnation.congestion.mss.val) :
    v.cwnd ≤ initialWindow v.smss ∧ (synLost p = true → v.cwnd ≤ v.smss) := by
  obtain ⟨hm, hcw⟩ := opened_cwnd h.opened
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
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    Fld.no_pending_obl.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries,
    TcpLayerTopHandshakeSynSentEstKept.synAckInc_start]
  exact (by exact_flag hno)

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
    Fld.agreed_sack_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- Karn's marker is off on the ESTABLISHED row: it was on only for our SYN,
which SEG.ACK acknowledges (RFC 6298 section 3), so `sample_from_ack`
cleared it. -/
theorem synAck_karn_off {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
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
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _
  refine ⟨fun ha => (by rw [hk] at ha; cases ha), fun _ _ => ?_⟩
  intro _ _ _ _ _ _ _ _ y hy hlt _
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
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- `rto_sync` after the `<SYN,ACK>`, with the estimator containment carried
for the new log. The native estimator runs `begin_data` (RFC 6298 section
5.7) and then takes the ACK's sample if any (`hobs`: none logged and the
estimator unchanged, or the logged sample is the one it observed, RFC 6298
sections 2 and 3). -/
theorem synAck_rto_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c row : conn.Conn Bf Rn} {dataRtt : fictionet_core.rtt.Tcp}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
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
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto a' (entries (synAckInc inc a' x m rtt cg urg).log)).estimate := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hold := rowMatchesInc_field hm .rto_sync
  simp only [Fld.holds] at hold
  obtain ⟨hrto0, hss0, whole0⟩ := hold hft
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
  have wholeTail : ∀ q : List (Entry Msg), established a' (proj q) = true →
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto a' (q ++ [Entry.congestion x.t cg] ++
        (urg.map fun n => Entry.report x.t (.urgent n)).toList) =
        TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto a' q := by
    intro q hq
    have kept := htail q hq
    rw [List.append_assoc] at kept ⊢
    exact TcpLayerRtoWhole.wholeRto_same kept (by cases urg <;> simp [Entry.isRtt])
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries]
  rw [hent]
  rcases hobs with ⟨rfl, hrow⟩ | ⟨r, obs, valid, rfl, helig, hdelta, hrow⟩
  · have e0 : entries inc.log ++ [Entry.received x m] ++
        ((none : Option Nat).map fun r => Entry.rtt x.t r).toList =
        entries inc.log ++ [Entry.received x m] := by simp
    rw [e0, htail _ hestR, wholeTail _ hestR, r1, r2, r3, hrow]
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, ?_⟩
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
    · rw [hA] at r1 hrto0 hss0
      rw [TcpLayerTopHandshakeSynSentAgreedRttFns.wholeRto_noProc inc.agreed a' _ hnp'] at whole0
      refine TcpLayerRtoWhole.below_of_data r1 hrto0 whole0 ?_
      rw [← hss0]
      change (((RttProofs.tcp dataRtt).rto : Nat) : Rat) = _
      rw [hdrto]
      change _ = if c.incarnation.rtt.short_syn_timeout then _ else _
      cases c.incarnation.rtt.short_syn_timeout <;> rfl
    · rw [hdest]
      exact hcont
  · have hq : established a' (proj (entries inc.log ++ [.received x m] ++ [Entry.rtt x.t r])) =
        true := by rw [hpt]; exact hestR
    have e1 : entries inc.log ++ [Entry.received x m] ++
        ((some r).map fun r => Entry.rtt x.t r).toList =
        entries inc.log ++ [Entry.received x m] ++ [Entry.rtt x.t r] := rfl
    rw [e1, htail _ hq, wholeTail _ hq]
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
    obtain ⟨estimate, short, conservative, whole⟩ :=
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_rtt_observe (Message := Msg) tcpEndpointConfig.rto a'
        R x.t r ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp dataRtt) (RttProofs.tcp row.rtt) obs hestR rfl rfl
        (by dsimp; rw [hcfg]; rfl) (by dsimp; rw [hcfg]; rfl) (by dsimp; rw [hcfg]; rfl)
        hcont' hshort helig hdelta hrow horizon
    exact ⟨fun _ => ⟨conservative, short, whole⟩, estimate⟩

end

end TcpLayerTopHandshakeSynSentEstFields

#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_snd_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_last_send_rto
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_phase_eq
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_receive_mss_ok
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_sent_before
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_written_eq
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_send_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_ack_window_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_no_owed_rst
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_owed_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_live_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ack_allowance_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_crossing_offers
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rx_urgent_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_no_pending_obl
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_sack_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_karn_off
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_karn_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rcv_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync
