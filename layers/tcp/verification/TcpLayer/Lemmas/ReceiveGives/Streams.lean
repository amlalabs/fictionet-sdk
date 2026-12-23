import RfcFormTcpHeldCalls
import TcpLayer.Lemmas.RowAsLog.PeerOctets

/-! # The octets RECEIVE gives, along one connection log

* `received_prefix`: the octets given are the first of the peer's stream (RFC 9293 3.10.3).
* `peerOctets_append`: the peer's stream only grows at its end.
* `rest_grows`: what is left to give is, later, a prefix of what was given since and what is left then.
* `next_receive`: a RECEIVE gives the first octets of what is left. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {M : Type} {a : Agreed}

/-- What RECEIVE has not given yet of the peer's stream. -/
abbrev rest (a : Agreed) (tr : List (Entry M)) : List (Option UInt8) :=
  (peerOctets a (proj tr)).drop (receivedStream tr).length

theorem peerOctets_append (a : Agreed) (p : List Event) :
    ∀ q, peerOctets a p <+: peerOctets a (p ++ q) := by
  intro q
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q e ih =>
    refine ih.trans ?_
    rw [← List.append_assoc]
    unfold peerOctets
    rw [TcpLayerRowAsLog.recvOctets_snoc]
    unfold recvOctetStep
    cases e <;> dsimp only <;> (try split) <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl

/-- A RECEIVE gives the first octets of what is left. -/
theorem next_receive {tr before after : List (Entry M)} (ok : ReceiveDataOk a tr) {t : Nat} {d : Bytes}
    (split : tr = before ++ .user t (.receive d) :: after) : d.map some <+: rest a before := by
  obtain ⟨-, octets⟩ := ok (before, .user t (.receive d))
    (by rw [split]; exact mem_prefixes_split before _ _)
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
    have grown := peerOctets_append a (proj before) (proj [e])
    rw [proj_append, receivedStream_append, List.map_append]
    by_cases receive : ∃ t d, e = .user t (.receive d)
    · obtain ⟨t, d, rfl⟩ := receive
      have next := next_receive ok split
      have one : receivedStream [Entry.user (Message := M) t (.receive d)] = d := by simp [receivedStream]
      have none_ : proj [Entry.user (Message := M) t (.receive d)] = [] := rfl
      rw [one, none_, List.append_nil]
      obtain ⟨more, eq⟩ := old
      unfold rest at next
      rw [← eq, List.drop_left' (by rw [List.length_map])] at next
      rw [← eq]
      exact (List.prefix_append_right_inj _).mpr next
    · have none_ : receivedStream [e] = [] := by
        refine receivedStream_nil fun t d member => ?_
        exact (receive ⟨t, d, (List.mem_singleton.mp member).symm⟩).elim
      rw [none_, List.map_nil, List.append_nil]
      exact old.trans grown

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

end TcpLayerReceiveGives
