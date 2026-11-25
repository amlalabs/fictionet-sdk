import TcpLayerTopHandshakeSynSentDropRow

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: `RecvOk` of a segment that is not processed

Before the peer's SYN was processed (`peerSyn p = none`: phases `start` and
`synSent`), a received segment whose action is not `.process` (RFC 9293
§3.10.7.3: the unacceptable-ACK reset, the drop, and the reset that closes the
connection) has a fixed receive decision: no timestamp is used (timestamps
are not in force before the handshake, RFC 7323 §3.2), the PAWS verdict is
`outsideWindow` (`rxEffect`'s pre-handshake branch), nothing is invalidated
or queued, no RTT sample is taken, CE is not honored, and the acceptability
bit is the segment's SYN bit (`RecvOk`'s unsynchronized clause).

`recvOk_preSync_np`: such a decision meets `RecvOk` given the decoded
segment's `Received`, the RST echo choice, and the action rule (`ActionOk`,
or the silent drop of a discarded SYN).
-/

open Aeneas Aeneas.Std
open TcpProtoSpec
open TcpLayerTopHandshakeSynSentDropRow (tsState_none_of_peerSyn_none)
open TcpLayerTopHandshakeSynSentDropSpec (crossingSynAck_false_of_peerSyn_none)
open TcpLayerTopHandshakeSynSentOwed (phase_ne_synced_of_peerSyn_none)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentRecv

theorem synced_false_of_peerSyn_none {a : Agreed} {p : List Event} (hps : peerSyn p = none) :
    synced a p = false := by
  unfold synced
  rcases phase_ne_synced_of_peerSyn_none (a := a) hps with h | h <;> rw [h]

theorem tsOkNow_false_of_peerSyn_none (a : Agreed) {p : List Event} (hps : peerSyn p = none) :
    tsOkNow a p = false := by
  unfold tsOkNow handshakeSeen
  simp [hps]

theorem isHandshakeSyn_false_of_np {p : List Event} {x : Rx} (hps : peerSyn p = none)
    (hne : x.d.action ≠ .process) : isHandshakeSyn p x = false := by
  unfold isHandshakeSyn
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  rw [h1, crossingSynAck_false_of_peerSyn_none hps]
  simp

theorem rxEffect_np (a : Agreed) (c : Option TsConn) {p : List Event} {x : Rx}
    (hps : peerSyn p = none) (hne : x.d.action ≠ .process) :
    (rxEffect a c p x).1 = .outsideWindow := by
  unfold rxEffect
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [hps, h1]

theorem receiveQueueOk_nil (a : Agreed) (p : List Event) (x : Rx) (hq : x.d.queued = []) :
    ReceiveQueueOk a p x := by
  unfold ReceiveQueueOk
  split
  · exact hq
  · intro y hy; rw [hq] at hy; cases hy

theorem invalidateOk_none (a : Agreed) {p : List Event} (x : Rx) (hps : peerSyn p = none)
    (hinv : x.d.invalidate = false) : InvalidateOk a p x := by
  unfold InvalidateOk
  rw [tsState_none_of_peerSyn_none a p hps]
  exact hinv

theorem rttmOk_none (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hrtt : x.d.rttSampleTicks = none) : RttmOk net cfg a p x := by
  unfold RttmOk
  rw [hrtt]
  trivial

/-- The layer applies no stricter RST echo test (RFC 7323 §5.2 makes it optional). -/
theorem rstEchoAccepted_tcp (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) :
    rstEchoAccepted (tcpLocalConfigOf rb key) a p x = true := by
  unfold rstEchoAccepted
  split
  · rfl
  · split <;> rfl

/-- `RecvOk` of a segment that is not processed, before the peer's SYN. -/
theorem recvOk_preSync_np (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hps : peerSyn p = none) (hne : x.d.action ≠ .process)
    (hrec : Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrtt : x.d.rttSampleTicks = none)
    (hact : if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk cfg a p x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn) :
    RecvOk net cfg a p x := by
  have hsy := synced_false_of_peerSyn_none (a := a) hps
  unfold RecvOk
  dsimp only
  refine ⟨hrec, hecho, ?_, ?_, invalidateOk_none a x hps hinv, receiveQueueOk_nil a p x hq,
    rttmOk_none net cfg a p x hrtt, hact, ?_, ?_, ?_⟩
  · rw [isHandshakeSyn_false_of_np hps hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold PawsTsInput
    rw [tsOkNow_false_of_peerSyn_none a hps]
    exact hts
  · exact Or.inl (by rw [hverd, rxEffect_np a _ hps hne])
  · intro h; rw [hce] at h; cases h
  · intro _; exact hiw
  · intro h; rw [hsy] at h; cases h

end TcpLayerTopHandshakeSynSentRecv
