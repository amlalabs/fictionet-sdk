import TcpLayerTopRowEmitRecordsReads

/-! # The peer SYNs of a log with no SYN and no FIN of ours

A valid log with no SYN of ours and no FIN of ours holds no processed `<SYN,ACK>` of the peer
(in LISTEN an ACK-bearing segment is reset or dropped; in SYN-RECEIVED with SND.UNA = SND.NXT
the fifth check accepts no ACK, RFC 9293 section 3.10.7.4) and no crossing `<SYN,ACK>`
(`crossingSynAck_unsent`). So its peer SYNs are the peer's first processed initial SYN alone. -/

open TcpProtoSpec
open TcpLayerTopRowEmitRecords (ourSyns_nil_of_append ourFinSeq_none_of_append phase_unsent
  actionOk_synAck_unsent_ne_process)

set_option autoImplicit false

namespace TcpLayerTopTsSynAckUnsent

theorem peerSyns_unsent {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (hsyns : ourSyns p = [])
    (hfin : ourFinSeq p = none) :
    peerSyns p = (peerInitialSyn p).toList := by
  have heq : peerSyns p =
      (((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)).toList := by
    unfold peerSyns
    dsimp only
    rw [List.findSome?_eq_none_iff.mpr ?_]
    · cases ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)) <;> rfl
    · intro ⟨pre, e⟩ hpe
      obtain ⟨rest, shape⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split hpe
      dsimp only at shape
      have hs0 : ourSyns pre = [] := ourSyns_nil_of_append (q := e :: rest) (by rw [← shape]; exact hsyns)
      have hf0 : ourFinSeq pre = none :=
        ourFinSeq_none_of_append (q := e :: rest) (by rw [← shape]; exact hfin)
      cases e with
      | received r =>
        have hrecv : RecvOk net cfg a pre r := (hEvs _ hpe).2.2.2.2.2.2
        have hnc := TcpLayerTopHandshakeSynRecvUnsentRfc.crossingSynAck_unsent pre r hs0
        show (if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pre r) then some r.seg
          else none) = none
        cases hsa : r.seg.isSynAck
        · simp
        · have hact : r.d.action ≠ .process := by
            have h8 := hrecv.2.2.2.2.2.2.2.1
            split at h8
            · rw [h8]; intro h; cases h
            · exact actionOk_synAck_unsent_ne_process h8 (phase_unsent hs0 hf0) hs0 hsa
          simp [hnc, hact]
      | _ => rfl
  rw [heq]
  rfl

end TcpLayerTopTsSynAckUnsent
