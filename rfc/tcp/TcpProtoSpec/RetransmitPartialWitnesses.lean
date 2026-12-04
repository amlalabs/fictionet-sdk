import TcpProtoSpec.TcpAuditClaudeWitnesses
import TcpProtoSpec.EndpointSatisfiable

/-! # The first unacknowledged segment after every partial ACK (RFC 6582 §3.2 step 3)

RFC 6582 §3.2 step 3: "If this ACK does *not* acknowledge all of the data up to and including
recover, then this is a partial ACK. In this case, retransmit the first unacknowledged
segment." Here two octets and our FIN go in one segment and are lost. Three duplicate ACKs
open the loss episode and the fast retransmit carries the two octets and the FIN again. The
peer then acknowledges the octets and not the FIN: a partial ACK, and the first
unacknowledged segment is the FIN alone, at a position the episode already retransmitted.
Its retransmission satisfies `RetransmitTimingOk`: nothing was retransmitted since that
partial ACK. -/

set_option autoImplicit false

namespace TcpProtoSpec.RetransmitPartialWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses
open TcpProtoSpec.TcpAuditClaudeWitnesses
open TcpProtoSpec.EndpointSatisfiable (retransmits_none forall_occupies inRange32_some)

def partSyn : Tx := mkTx 1 1000 0 fSyn (opts := [.sackPermitted])
def partData : Tx := mkTx 12 1001 5001 fAckFin (data := [1, 2])
def partDup (t : Nat) : Rx := mkRx t 5001 1001 fAck 5001
def partRetx : Tx := mkTx 23 1001 5001 fAckFin (data := [1, 2])
def partAck : Rx := mkRx 24 5001 1003 fAck 5001
def partFin : Tx := mkTx 25 1003 5001 fAckFin

def partTr : List (Entry Unit) :=
  [.sent partSyn (sMore), .received c2PeerSynAck (rMore), .sent synAckAck (sMore),
   .sent partData (sMore),
   .received (partDup 20) (rMore), .received (partDup 21) (rMore), .received (partDup 22) (rMore),
   .lossDetected 22 1001, .sent partRetx (sMore), .received partAck (rMore),
   .sent partFin (sMore)]

/-- When the FIN goes alone, the episode is open, its position 1003 was already retransmitted
in the episode (by the fast retransmit), SND.UNA is at it, and the send is no fast retransmit:
"not retransmitted in the episode" does not hold for it. -/
theorem partial_fin_resent_in_episode :
    (lossEpisode agreed (partTr.take 10)).1.isSome = true ∧
    episodeRetransmitted agreed (partTr.take 10) 1003 = true ∧
    (sndState agreed (proj (partTr.take 10))).una = 1003 ∧
    fastRetransmit agreed (partTr.take 10) partFin = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The FIN's retransmission after the partial ACK satisfies `RetransmitTimingOk`.** -/
theorem partial_fin_resend_ok : RetransmitTimingOk rtoStd agreed partTr := by
  unfold RetransmitTimingOk
  have hpre : prefixes partTr =
      [([], .sent partSyn (sMore)),
       (partTr.take 1, .received c2PeerSynAck (rMore)),
       (partTr.take 2, .sent synAckAck (sMore)),
       (partTr.take 3, .sent partData (sMore)),
       (partTr.take 4, .received (partDup 20) (rMore)),
       (partTr.take 5, .received (partDup 21) (rMore)),
       (partTr.take 6, .received (partDup 22) (rMore)),
       (partTr.take 7, .lossDetected 22 1001),
       (partTr.take 8, .sent partRetx (sMore)),
       (partTr.take 9, .received partAck (rMore)),
       (partTr.take 10, .sent partFin (sMore))] := rfl
  rw [hpre]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, trivial, ?_, ?_, trivial, trivial, trivial, trivial, ?_, trivial, ?_⟩
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy
    have hocc : occupies partData.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    have hnot := forall_occupies partData.seg
      (fun y => outstanding (sndState agreed (proj (partTr.take 3))) y = false)
      (by decide +kernel) y hocc
    unfold retransmits at hy; rw [hnot] at hy; simp at hy
  · intro _ y hy
    have hocc : occupies partRetx.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
    have hk3 : k < 3 := hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      exact Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
        Or.inr ⟨by decide +kernel, Or.inl (by decide +kernel)⟩⟩⟩
  · intro _ y hy
    have hocc : occupies partFin.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
    have hk1 : k < 1 := hk
    obtain rfl : k = 0 := by omega
    refine Or.inl ⟨by decide +kernel, Or.inr ⟨by decide +kernel, 9, partAck, rMore,
      by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      fun i s n h1 h2 _ => ?_⟩⟩
    have h2' : i < 10 := h2
    omega

end TcpProtoSpec.RetransmitPartialWitnesses
