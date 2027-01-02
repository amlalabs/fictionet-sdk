import TcpProtoSpec.HandshakeDebt

/-! # The ACK of the peer's SYN,ACK goes with the first segment after it

RFC 9293 section 3.10.7.3: "form an ACK segment <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send it". Once any segment
that is no SYN and no reset went, that ACK is no longer owed. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopEmitSendHOwedReply

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}

private theorem peerSyn_kept (heard : (peerSyn p).isSome = true) (more : List Event) :
    (peerSyn (p ++ more)).isSome = true := by
  obtain ⟨syn, found⟩ := Option.isSome_iff_exists.mp heard
  rw [Handshake.peerSyn_append found]
  rfl

private theorem answered_by {x : Tx} (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (rules : SendRules net cfg a p x)
    (reset : x.seg.header.flags.rst = false) : .ackData ∉ owedReplies a (p ++ [.sent x]) := by
  rw [ResetProgress.owedReplies_append]
  have answers := rules.2.2.1
  have alone := (Replies.owedHandshakeReplies_disjoint p valid).2
  cases queue : owedReplies a p with
  | nil => simp [owedStep, reset]
  | cons head rest =>
    rw [queue] at answers alone
    simp only [owedStep, reset, Bool.false_eq_true, ↓reduceIte]
    split
    · exact fun pending => Bool.false_ne_true (List.mem_filter.mp pending).2
    · rw [List.mem_filter]
      rintro ⟨pending, kept⟩
      cases head with
      | synAck => exact alone List.mem_cons_self (List.mem_cons_of_mem _ pending)
      | rst orig => simp [reset, ReplyOk, RstFormOk, retryAckForm] at answers
      | ack | ackData => exact Bool.false_ne_true kept

theorem ackData_answered (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (went : ∃ x, .sent x ∈ p ∧ x.seg.header.flags.syn = false ∧ x.seg.header.flags.rst = false) :
    (peerSyn p).isSome = true ∧ .ackData ∉ owedReplies a p := by
  induction p using List.reverseRecOn with
  | nil => simp at went
  | append_singleton before e ih =>
    have past : ∀ pe ∈ withPrefix before, EventOk net cfg a pe := fun pe member =>
      valid pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ member)
    have last := valid (before, e) (by rw [Progress.withPrefix_append]; simp)
    obtain ⟨x, sent, syn, reset⟩ := went
    rcases List.mem_append.mp sent with old | new
    · obtain ⟨heard, paid⟩ := ih past ⟨x, old, syn, reset⟩
      refine ⟨peerSyn_kept heard _, fun pending => ?_⟩
      rw [ResetProgress.owedReplies_append] at pending
      rcases Replies.owedStep_handshake_mem (.inr rfl) pending with old | ⟨_, rfl, demand⟩
      · exact paid old
      · rw [(Replies.demandedHandshake_firstPeerSyn last.recv_ok (.inr rfl) demand fun act => by
          unfold demandedReply at demand
          rw [act] at demand
          dsimp only at demand
          split at demand <;> cases demand).1] at heard
        cases heard
    · obtain rfl := List.mem_singleton.mp new
      have rules : SendRules net cfg a before x := last.sent_ok.2.1
      have synced_ := (rules.2.2.2.2.2.2.1 syn reset).1
      exact ⟨peerSyn_kept (SendStream.synced_peerSyn synced_) _, answered_by past rules reset⟩

end TcpLayerTopEmitSendHOwedReply
