import TcpProtoSpec.Received
import TcpProtoSpec.SendStream

/-! # The octets RECEIVE gives, along one connection log

* `received_prefix`: the octets given are the first of the peer's stream (RFC 9293 3.10.3).
* `rest_grows`: what is left to give is, later, a prefix of what was given since and what is left then.
* `next_receive`: a RECEIVE gives the first octets of what is left. -/

open TcpProtoSpec.SendStream

set_option autoImplicit false

namespace TcpProtoSpec.Received

variable {M : Type} {a : Agreed}

/-- What RECEIVE has not given yet of the peer's stream. -/
abbrev rest (a : Agreed) (tr : List (Entry M)) : List (Option UInt8) :=
  (peerOctets a (proj tr)).drop (receivedStream tr).length

/-- A RECEIVE gives the first octets of what is left. -/
theorem next_receive {tr before after : List (Entry M)} (ok : ReceiveDataOk a tr) {t : Nat} {d : Bytes}
    (split : tr = before ++ .user t (.receive d) :: after) : d.map some <+: rest a before := by
  obtain ⟨-, octets⟩ := ok (before, .user t (.receive d))
    (by rw [split, List.append_cons]; exact prefixes_append _ _ (EndpointSatisfiable.mem_prefixes_last _ _))
  refine List.prefix_iff_getElem?.mpr fun i inside => ?_
  rw [List.length_map] at inside
  rw [List.getElem?_drop, (octets i inside).1]
  rw [List.getD_eq_getElem _ _ inside, List.getElem_map]

theorem received_prefix {tr : List (Entry M)} (ok : ReceiveDataOk a tr) :
    ∀ before after, tr = before ++ after → (receivedStream before).map some <+: peerOctets a (proj before) := by
  intro before
  induction before using List.reverseRecOn with
  | nil => intro _ _; exact List.nil_prefix
  | append_singleton before e ih =>
    intro after split
    rw [List.append_assoc] at split
    have old := ih _ split
    rw [receivedStream_append, List.map_append]
    by_cases receive : ∃ t d, e = .user t (.receive d)
    · obtain ⟨t, d, rfl⟩ := receive
      obtain ⟨more, eq⟩ := old
      have next := next_receive ok split
      rw [rest, ← eq, List.drop_left' (List.length_map _)] at next
      rw [show proj (before ++ [Entry.user t (.receive d)]) = proj before by simp [proj, Entry.event?], ← eq]
      simpa [receivedStream] using next
    · have none_ : receivedStream [e] = [] := by
        unfold receivedStream
        cases e with
        | user t call => cases call <;> first | rfl | exact (receive ⟨_, _, rfl⟩).elim
        | _ => rfl
      rw [none_, List.map_nil, List.append_nil, proj_append]
      exact old.trans (peerOctets_append ..)

theorem rest_grows {before after : List (Entry M)} (ok : ReceiveDataOk a (before ++ after)) :
    rest a before <+: (receivedStream after).map some ++ rest a (before ++ after) := by
  obtain ⟨more, eq⟩ := received_prefix ok (before ++ after) [] (List.append_nil _).symm
  have grown := peerOctets_append a (proj before) (proj after)
  rw [← proj_append] at grown
  have all : (receivedStream after).map some ++ rest a (before ++ after) =
      (peerOctets a (proj (before ++ after))).drop (receivedStream before).length := by
    unfold rest
    rw [← eq, List.drop_left' (by rw [List.length_map]), receivedStream_append, List.map_append,
      List.append_assoc, List.drop_left' (by rw [List.length_map])]
  rw [all]
  exact grown.drop _

theorem prefix_of_map_some {α : Type} {d r : List α} (h : d.map some <+: r.map some) : d <+: r := by
  rw [List.prefix_iff_eq_take, ← List.map_take, List.length_map] at h
  rw [List.prefix_iff_eq_take]
  exact List.map_injective_iff.mpr (Option.some_injective α) h

end TcpProtoSpec.Received
