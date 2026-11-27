import TcpLayerTopHandshakeSynRecvUnsentRun
import TcpLayerTopCloseHelpers
import TcpSerialEquivalence

/-! # The fifth check before this end's SYN,ACK has gone, in `rfc/tcp` (`TcpLayerTopHandshakeSynRecvUnsentRfc`)

A SYN-RECEIVED log with no SYN of ours (`ourSyns p = []`, which
`RowMatchesInc.unsent_syn_no_syns` gives while SND.MAX = ISS) has
`sndState a p = SndState.init`: SND.UNA = SND.NXT = 0 and MAX.SND.WND = 0
(`TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil`). Against those,
RFC 9293 section 3.10.7.4's fifth check in SYN-RECEIVED with the RFC 5961
section 5.2 ACK test (`ackAction`) answers SEG.ACK = 0 with
`<SEQ=SEG.ACK><CTL=RST>` and every other SEG.ACK with an ACK
(`ackAction_unsent`), as the native `ack_before_syn_ack` does
(`TcpLayerTopHandshakeSynRecvUnsentRun.ack_before_syn_ack_eq`).
`syncedActionOk_unsent_ack` is that decision for an `<ACK>` with no RST and
no SYN.
-/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvUnsentRfc

/-- The fifth check against SND.UNA = SND.NXT = 0 and MAX.SND.WND = 0, in
SYN-RECEIVED with the RFC 5961 ACK test: SEG.ACK = 0 is answered with
`<SEQ=SEG.ACK><CTL=RST>`, every other SEG.ACK with an ACK. -/
theorem ackAction_unsent (ack : UInt32) :
    ackAction true true 0 0 0 ack = if ack = 0 then .replyRst else .replyAck := by
  have key : ∀ s t : UInt32, lt32 s t =
      (decide (0 < (t - s).toNat) && decide ((t - s).toNat < 2 ^ 31)) := by
    intro s t
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    rfl
  by_cases h0 : ack = 0
  · subst h0
    decide
  · have hs := ack.toNat_lt
    have hn : ack.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    have d1 := UInt32.toNat_sub ack (0 - UInt32.ofNat 0)
    have d2 := UInt32.toNat_sub (0 : UInt32) ack
    have z1 : (0 - UInt32.ofNat 0 : UInt32).toNat = 0 := by decide
    have z2 : (0 : UInt32).toNat = 0 := rfl
    have notBoth : ¬ (le32 (0 - UInt32.ofNat 0) ack = true ∧ le32 ack 0 = true) := by
      unfold le32
      rw [key, key]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1 | ⟨_, h1⟩, h2 | ⟨_, h2⟩⟩
      all_goals first
        | (have e := congrArg UInt32.toNat h1; omega)
        | (have e := congrArg UInt32.toNat h2; omega)
        | omega
    unfold ackAction
    rw [ite_eq_left ⟨rfl, notBoth⟩, ite_eq_right h0]

/-- An `<ACK>` with no RST and no SYN on a SYN-RECEIVED log with no SYN of
ours: the decision is `<SEQ=SEG.ACK><CTL=RST>` for SEG.ACK = 0 and an ACK
otherwise. -/
theorem syncedActionOk_unsent_ack (rb : Aeneas.Std.Usize) (key : Aeneas.Std.Array Aeneas.Std.U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived) (hsyns : ourSyns p = [])
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true) :
    SyncedActionOk (tcpLocalConfigOf rb key) a p x act ↔
      act = if x.seg.header.ack = 0 then .replyRst else .replyAck := by
  have hst := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a p hsyns
  have e : ackAction (tcpLocalConfigOf rb key).rfc5961Ack (phase a p == .synReceived)
      (sndState a p).una (sndState a p).nxt
      ((tcpLocalConfigOf rb key).maxSndWndCap.getD (sndState a p).maxWnd) x.seg.header.ack =
      if x.seg.header.ack = 0 then .replyRst else .replyAck := by
    rw [hst, hph]
    exact ackAction_unsent _
  unfold SyncedActionOk
  simp only [hrst, hsyn, hack, Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte]
  rw [e]

#print axioms ackAction_unsent
#print axioms syncedActionOk_unsent_ack

end TcpLayerTopHandshakeSynRecvUnsentRfc
