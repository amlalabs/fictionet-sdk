import DnsEngine.Lemmas.Resolver.Answers
import DnsEngine.Top.Resolver.LookupRuns

/-! # Wrong replies that `LookupsOk` refuses

The resolver sends the query of `LookupRuns.lean`, one message comes, and the lookup ends with the
data of it. A wrong resolver uses a message

* from another address or another port of the server, or to another port of this host
  (`other_address_refuted`, `other_port_refuted`, `other_host_port_refuted`);
* with another ID (`other_id_refuted`);
* to another question (`other_question_refuted`);
* with a loop of CNAMEs (`loop_refuted`). -/

set_option autoImplicit false

open Dns Dns.Resolver Dns.ClientWitnesses Dns.Satisfiable Dns.Run

namespace DnsResolver.Witness

/-- A reply with the ID `id` to the question `asked`. -/
def replyTo (id : Fin (2 ^ 16)) (asked : Question) (answer : List RR) : Message :=
  ⟨hdr id true 0 false false 0, [asked], answer, [], []⟩

/-- The message `m` comes on `way`, and the program is given its records. -/
def usedReply (way : Route) (m : Message) : List Event :=
  [.asked 1 request, .sent 1 route (query qN), .drained, .clock 10, .received way m 60,
    .ended 1 (some m) (.data m.answer)]

variable {way : Route} {m : Message}

private theorem used {path : Path} {j : Nat} {r : Message}
    (uses : Uses (usedReply way m) 1 0 path j r) :
    j = 4 ∧ way = route ∧ Answers (query qN) route m 60 := by
  obtain ⟨-, -, p, way', s, -, -, -, sent, ⟨octets, came, answers⟩, -⟩ := uses
  obtain ⟨rfl, rfl, rfl⟩ : p = 1 ∧ way' = route ∧ s = query qN := by
    rcases p with _ | _ | _ | _ | _ | _ | p <;> simp_all [usedReply]
  obtain ⟨rfl, rfl, rfl, rfl⟩ : j = 4 ∧ way = route ∧ m = r ∧ octets = 60 := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> simp_all [usedReply]
  exact ⟨rfl, rfl, answers⟩

/-- Such a run is refused unless the message answers the query and has no loop. -/
private theorem right_reply (ok_ : LookupsOk settings (usedReply way m)) :
    way = route ∧ Answers (query qN) route m 60 ∧ ¬ FollowedCnameLoop loopQ m.answer := by
  obtain ⟨path, path_, -, -, places⟩ := (ok_.1 0 1 _ rfl).1
  have live : Live (usedReply way m) 1 0 5 := by
    refine ⟨by decide, fun k e after before at_ => ?_⟩
    obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals cases at_; simp [Frees]
  obtain ⟨⟨j, since, -, uses⟩, -, -, loop⟩ := (places 5 live).2.2.2 m _ rfl
  obtain ⟨rfl, same, answers⟩ := used uses
  have start : path.last 5 = none := by
    cases last : path.last 5 with
    | none => rfl
    | some step =>
      have mem := List.mem_of_mem_filter (List.mem_of_getLast? last)
      have := (used (path_.2 step mem).1).1
      simp [Path.since, last, this] at since
  simp only [Path.name, start] at loop
  exact ⟨same, answers, fun looped => loop looped _ rfl⟩

private theorem other_way_refuted (other : way ≠ route) (m : Message) :
    ¬ LookupsOk settings (usedReply way m) := fun ok_ => other (right_reply ok_).1

theorem other_address_refuted : ¬ LookupsOk settings
    (usedReply (.udp own { server with addr := [192, 0, 2, 54] }) (replyTo 30 loopQ [bA])) :=
  other_way_refuted (by simp [route, server]) _

theorem other_port_refuted : ¬ LookupsOk settings
    (usedReply (.udp own { server with port := 54 }) (replyTo 30 loopQ [bA])) :=
  other_way_refuted (by simp [route, server]) _

theorem other_host_port_refuted : ¬ LookupsOk settings
    (usedReply (.udp { own with port := 54 } server) (replyTo 30 loopQ [bA])) :=
  other_way_refuted (by simp [route, own]) _

theorem other_id_refuted : ¬ LookupsOk settings (usedReply route (replyTo 31 loopQ [bA])) :=
  fun ok_ => absurd ((answers_iff (n := qN) rfl).1 (right_reply ok_).2.1).2.2.1 (by decide)

theorem other_question_refuted : ¬ LookupsOk settings
    (usedReply route (replyTo 30 { loopQ with qname := bN } [bA])) := fun ok_ => by
  obtain ⟨-, -, -, -, ⟨none_, -⟩ | ⟨q, one, same, -⟩⟩ :=
    (answers_iff (n := qN) rfl).1 (right_reply ok_).2.1
  · cases none_
  · cases one; revert same; decide

/-- `q.ex` as its own alias. -/
def qToQ : RR := { qToB with rdata := .cname qN }

theorem loop_refuted : ¬ LookupsOk settings (usedReply route (replyTo 30 loopQ [qToQ])) :=
  fun ok_ => (right_reply ok_).2.2 ⟨by decide, by decide, [], qToQ, qN, by simp [replyTo],
    ⟨rfl, rfl, by decide, qN, rfl, trivial⟩, rfl, qToQ, by simp, by decide⟩

end DnsResolver.Witness
