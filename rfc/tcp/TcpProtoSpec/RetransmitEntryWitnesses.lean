import TcpProtoSpec.TcpAuditClaudeWitnesses
import TcpProtoSpec.EndpointSatisfiable

/-! # The first resend on the evidence that opened the loss episode (RFC 6675 §5 step (4.3))

RFC 6675 §5, step (4.3), on entering loss recovery: "Retransmit the first data segment
presumed dropped -- the segment starting with sequence number HighACK + 1." The segment is
presumed dropped when recovery is entered. Here one duplicate ACK carries three discontiguous
SACK blocks above SND.UNA (`IsLost(1001)` by their count), the loss is detected, and a second
duplicate ACK fills the gaps before the resend goes: one SACKed run of five octets, so
`IsLost(1001)` no longer holds and only two duplicate ACKs have arrived. The resend of 1001
still satisfies `RetransmitTimingOk`, on the entry evidence. -/

set_option autoImplicit false

namespace TcpProtoSpec.RetransmitEntryWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses
open TcpProtoSpec.TcpAuditClaudeWitnesses
open TcpProtoSpec.EndpointSatisfiable (retransmits_none forall_occupies inRange32_some)

def entryDup1 : Rx :=
  mkRx 20 5001 1001 fAck 5001 (opts := [.sack [⟨1003, 1004⟩, ⟨1005, 1006⟩, ⟨1007, 1008⟩]])
def entryDup2 : Rx := mkRx 21 5001 1001 fAck 5001 (opts := [.sack [⟨1003, 1008⟩]])
def entryRetx : Tx := mkTx 22 1001 5001 fAck (data := [1, 2])

def entryTr : List (Entry Unit) :=
  c2Base ++
  [.received entryDup1 (rMore), .lossDetected 20 1001, .received entryDup2 (rMore),
   .sent entryRetx (sMore)]

/-- At the loss detection 1001 is lost on the SACK evidence; when the resend goes it is not,
and fewer than three duplicate ACKs have arrived. -/
theorem entry_evidence_only :
    sackIsLost agreed (entryTr.take 8) 1001 = true ∧
    sackIsLost agreed (entryTr.take 10) 1001 = false ∧
    dupAcks agreed (entryTr.take 10) < 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The resend of SND.UNA on the entry evidence satisfies `RetransmitTimingOk`.** -/
theorem entry_first_resend_ok : RetransmitTimingOk rtoStd agreed entryTr := by
  unfold RetransmitTimingOk
  have hpre : prefixes entryTr =
      [([], .sent (mkTx 1 1000 0 fSyn (opts := [.sackPermitted])) (sMore)),
       (entryTr.take 1, .received c2PeerSynAck (rMore)),
       (entryTr.take 2, .sent synAckAck (sMore)),
       (entryTr.take 3, .sent c2D1 (sMore)),
       (entryTr.take 4, .sent c2D2 (sMore)),
       (entryTr.take 5, .sent c2D3 (sMore)),
       (entryTr.take 6, .sent c2D4 (sMore)),
       (entryTr.take 7, .received entryDup1 (rMore)),
       (entryTr.take 8, .lossDetected 20 1001),
       (entryTr.take 9, .received entryDup2 (rMore)),
       (entryTr.take 10, .sent entryRetx (sMore))] := rfl
  rw [hpre]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, ?_⟩
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy
    have hocc : occupies c2D2.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    have hnot := forall_occupies c2D2.seg
      (fun y => outstanding (sndState agreed (proj (entryTr.take 4))) y = false)
      (by decide +kernel) y hocc
    unfold retransmits at hy; rw [hnot] at hy; simp at hy
  · intro _ y hy
    have hocc : occupies c2D3.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    have hnot := forall_occupies c2D3.seg
      (fun y => outstanding (sndState agreed (proj (entryTr.take 5))) y = false)
      (by decide +kernel) y hocc
    unfold retransmits at hy; rw [hnot] at hy; simp at hy
  · intro _ y hy
    have hocc : occupies c2D4.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    have hnot := forall_occupies c2D4.seg
      (fun y => outstanding (sndState agreed (proj (entryTr.take 6))) y = false)
      (by decide +kernel) y hocc
    unfold retransmits at hy; rw [hnot] at hy; simp at hy
  · intro _ y hy
    have hocc : occupies entryRetx.seg y = true := by
      unfold retransmits at hy; simp only [Bool.and_eq_true] at hy; exact hy.1.2
    obtain ⟨k, hk, rfl⟩ := inRange32_some hocc
    have hk2 : k < 2 := hk
    have open_since : ∀ j, 8 < j → j ≤ (entryTr.take 10).length →
        (lossEpisode agreed ((entryTr.take 10).take j)).1.isSome = true := by
      intro j h1 h2
      have h2' : j ≤ 10 := h2
      rcases (show j = 9 ∨ j = 10 by omega) with rfl | rfl <;> decide +kernel
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      exact Or.inl ⟨by decide +kernel, Or.inl ⟨by decide +kernel,
        Or.inr ⟨by decide +kernel, Or.inr (Or.inr ⟨8, 20, 1001, by decide +kernel, rfl,
          by decide +kernel, open_since, by decide +kernel, by decide +kernel⟩)⟩⟩⟩

end TcpProtoSpec.RetransmitEntryWitnesses
