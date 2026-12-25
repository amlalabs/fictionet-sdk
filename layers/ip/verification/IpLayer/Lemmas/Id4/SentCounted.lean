import Endpoints.Ipv4Id
import IpLayer.Lemmas.Id4.SentAligned

/-! `Ipv4IdentificationCounted` of the datagrams sent themselves, each one its own draw, for the
counters of one key (`SentCounted4`): what a host that draws from those counters keeps of its
history (`Ipv4IdCountedHistory.sentCounted`). -/

open FictionetSpec.Ip.Host

namespace FictionetSpec.Ip

/-- Each datagram of the list is its own draw, at its own place. -/
theorem sentAligned_self (sent : List (Nat × Nat × Ipv4Datagram)) :
    Whole.SentAligned (sent.map (·.2.2)) (sent.zipIdx.map fun x => (x.1.1, x.1.2.1, x.2)) sent := by
  have at_ {i t l p : Nat} (h : (sent.zipIdx.map fun x => (x.1.1, x.1.2.1, x.2))[i]? = some (t, l, p)) :
      p = i ∧ ∃ d, sent[i]? = some (t, l, d) := by
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
    obtain ⟨⟨t', l', d⟩, is, eq⟩ := h
    simp only [Function.comp_apply, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨by omega, d, is⟩
  refine ⟨by simp, fun i t l p h => ?_, fun t l p h => ?_, fun i j t1 l1 p1 t2 l2 p2 _ _ lt hi hj _ _ _ _ => ?_⟩
  · obtain ⟨rfl, d, is⟩ := at_ h
    exact ⟨d, by simp [is], is⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨rfl, d, is⟩ := at_ hi
    simpa using (List.getElem?_eq_some_iff.mp is).1
  · have a := (at_ hi).1
    have b := (at_ hj).1
    omega

/-- The rule on the Identification over the datagrams sent, for the 64 counters of the key `key`. -/
abbrev SentCounted4 (key : Aeneas.Std.U64 × Aeneas.Std.U64) (sent : List (Nat × Nat × Ipv4Datagram)) : Prop :=
  Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter key 64) (sent.map (·.2.2))
    (sent.zipIdx.map fun x => (x.1.1, x.1.2.1, x.2))

theorem Ipv4IdCountedHistory.sentCounted {cap now : Nat} {key : Aeneas.Std.U64 × Aeneas.Std.U64}
    {counters : Nat → Nat × Nat} {sent : List (Nat × Nat × Ipv4Datagram)}
    (h : Ipv4IdCountedHistory cap (EndpointsProofs.ipv4IdCounter key 64) now counters sent) :
    SentCounted4 key sent :=
  Whole.counted_of_sent h.counted h.ordered (sentAligned_self sent)

/-- The same under the name `key'` of the key. -/
theorem Ipv4IdCountedHistory.sentCountedAs {cap now : Nat} {key key' : Aeneas.Std.U64 × Aeneas.Std.U64}
    {counters : Nat → Nat × Nat} {sent : List (Nat × Nat × Ipv4Datagram)}
    (h : Ipv4IdCountedHistory cap (EndpointsProofs.ipv4IdCounter key 64) now counters sent)
    (same : key = key') : SentCounted4 key' sent := same ▸ h.sentCounted

#print axioms Ipv4IdCountedHistory.sentCounted

end FictionetSpec.Ip
