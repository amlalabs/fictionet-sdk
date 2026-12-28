import TcpTwoEnds.Receiver.Walk

/-! # Where the octets of a read, and its end, come from -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream TcpProtoSpec.Received Receiver

variable {M : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry M)} {peer : Rx}

/-- An event of the protocol log that is an arrival is an entry of the endpoint's log. -/
private theorem entry_of_split {before after : List Event} {r : Rx} (shape : ShapeOk tr)
    (split_ : proj tr = before ++ .received r :: after) :
    ∃ early m late, tr = early ++ .received r m :: late ∧ proj early = before := by
  obtain ⟨early, rest, rfl, rfl, tail⟩ := List.filterMap_eq_append_iff.mp split_
  obtain ⟨skipped, e, late, rfl, none_, is, -⟩ := List.filterMap_eq_cons_iff.mp tail
  obtain ⟨m, rfl⟩ := received_of_event (shape e (by simp)) is
  cases is
  exact ⟨early ++ skipped, m, late, by simp, by rw [proj_append]; simp [proj, List.filterMap_eq_nil_iff.mpr none_]⟩

/-- What came in order stays, and more goes behind it. -/
theorem passed_mono (a : Agreed) (before after : List (Entry M)) :
    peerOctets a (proj before) <+: peerOctets a (proj (before ++ after)) := by
  rw [proj_append]
  exact peerOctets_append a _ _

/-- After the peer's FIN nothing more goes behind it. -/
theorem passed_after_fin {before after : List (Entry M)} (done : (peerFinSeq a (proj before)).isSome = true) :
    peerOctets a (proj (before ++ after)) = peerOctets a (proj before) ∧
      peerFinSeq a (proj (before ++ after)) = peerFinSeq a (proj before) := by
  induction after using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨rfl, rfl⟩
  | append_singleton after e ih =>
    rw [← List.append_assoc, proj_snoc]
    cases e.event? with
    | none => rw [Option.toList_none, List.append_nil]; exact ih
    | some e =>
      obtain ⟨f, is⟩ := Option.isSome_iff_exists.mp done
      have now_ := ih.2.trans is
      exact ⟨(peerOctets_snoc_of_fin e (by rw [now_]; rfl)).trans ih.1, (peerFinSeq_snoc_of_some a _ e now_).trans is.symm⟩

/-- RCV.NXT stands after the SYN, the octets it has passed, and the FIN. -/
theorem next_at (ok : EndOk net cfg a tr) (syn : peerSyn (proj tr) = some peer) :
    ∃ q, receiveState a (proj tr) = some q ∧
      q.next = peer.seg.header.seq + 1 + UInt32.ofNat (passed a tr + (peerFinSeq a (proj tr)).isSome.toNat) := by
  have walked := walk _ ok.events
  unfold Walked at walked
  rw [syn] at walked
  obtain ⟨q, state, at_, -⟩ := walked
  exact ⟨q, state, by rw [at_.passed_fin state]; exact at_.next⟩

/-- The octet `k` of the peer's stream is the one that a segment it took has at that sequence number, and it was in the
window then. -/
theorem octet_from (ok : EndOk net cfg a tr) {k : Nat} (inside : k < passed a tr) :
    ∃ peer before r m after i, peerSyn (proj tr) = some peer ∧ tr = before ++ .received r m :: after ∧ r.taken = true ∧
      i < r.seg.data.length ∧ r.seg.firstDataSeq + UInt32.ofNat i = peer.seg.header.seq + 1 + UInt32.ofNat k ∧
      (peerOctets a (proj tr))[k]? = some (some (r.seg.data.getD i 0)) ∧
      passed a before ≤ k ∧ k < passed a before + 2 ^ 30 := by
  have walked := walk _ ok.events
  unfold Walked at walked
  cases syn : peerSyn (proj tr) with
  | none =>
    rw [syn] at walked
    unfold passed peerOctets at inside
    rw [walked.2.1] at inside
    exact absurd inside (Nat.not_lt_zero _)
  | some peer =>
    rw [syn] at walked
    obtain ⟨q, state, at_, -⟩ := walked
    obtain ⟨v, is, early, r, late, split, taken, has, near⟩ := at_.stream k inside
    obtain ⟨before, m, after, rfl, rfl⟩ := entry_of_split ok.shape split
    obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp has
    refine ⟨peer, before, r, m, after, _, rfl, rfl, taken, lt, (pos_of _ _).symm, ?_, near⟩
    rw [List.getD_eq_getElem _ _ lt, value]
    exact is

/-- The end of the stream is the FIN of a segment it took. -/
theorem fin_from (ok : EndOk net cfg a tr) (done : (peerFinSeq a (proj tr)).isSome = true) :
    ∃ peer before r m after, peerSyn (proj tr) = some peer ∧ tr = before ++ .received r m :: after ∧ r.taken = true ∧
      r.seg.header.flags.fin = true ∧ finSeqOf r.seg = peer.seg.header.seq + 1 + UInt32.ofNat (passed a tr) ∧
      passed a before ≤ passed a tr ∧ passed a tr < passed a before + 2 ^ 30 := by
  have walked := walk _ ok.events
  unfold Walked at walked
  cases syn : peerSyn (proj tr) with
  | none =>
    rw [syn] at walked
    unfold peerFinSeq at done
    rw [walked.1] at done
    cases done
  | some peer =>
    rw [syn] at walked
    obtain ⟨q, state, at_, -⟩ := walked
    rw [at_.passed_fin state] at done
    obtain ⟨f, is⟩ := Option.isSome_iff_exists.mp (at_.ended done)
    obtain ⟨k, ⟨place, -, -⟩, last, early, r, late, split, taken, ⟨flag, seq⟩, near⟩ := at_.fin f is
    obtain rfl := last done
    obtain ⟨before, m, after, rfl, rfl⟩ := entry_of_split ok.shape split
    exact ⟨peer, before, r, m, after, rfl, rfl, taken, flag, seq.trans place, near⟩

end TcpProtoSpec.TwoEnds
