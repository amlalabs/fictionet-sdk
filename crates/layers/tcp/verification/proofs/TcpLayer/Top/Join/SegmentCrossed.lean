import RfcFormTcpCalls.Bridge
import RfcFormTcpSettle.Form

/-! # The segments that a stretch of TCP's log took from IP

`segment_below`: the segments that the calls took are those of the events of the host's log. `first_segment`: when a
stretch took one segment and nothing else, one event of it has the segment and no event before that one has any.
`icmp_below`: an ICMP error on a record is one that the calls took. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type} {es : List (CallsEv Message)} {src dst : Address} {s : SegmentIn}

private theorem hostBelow_segment {b : HostForm.Below Message} :
    hostBelowToCalls b = .host (.segment src dst s) ↔ b = .segment src dst s := by
  cases b with
  | segment => simp [hostBelowToCalls]
  | conn _ x => cases x <;> simp [hostBelowToCalls]

theorem segment_below :
    .host (.segment src dst s) ∈ es.flatMap CallsEv.below ↔ ∃ e ∈ toHostLog es, .segment src dst s ∈ e.below := by
  induction es with
  | nil => simp [toHostLog]
  | cons e rest ih =>
    rw [List.flatMap_cons, List.mem_append, ih]
    cases e with
    | host => simp [toHostLog, CallsEv.below, hostBelow_segment]
    | unsentReply _ _ _ _ _ why | unsentConnReply _ _ _ _ _ why =>
      cases why <;> simp [toHostLog, CallsEv.below, IpRefusal.below, HostEv.below, Tagged.below, Ev.below]
    | unsentSeg _ _ _ _ why lost =>
      cases why <;> cases lost <;>
        simp [toHostLog, CallsEv.below, IpRefusal.below, HostEv.below, Tagged.below, Ev.below]
    | pathLimited _ _ _ _ _ _ lost | release _ _ lost =>
      cases lost <;> simp [toHostLog, CallsEv.below, HostEv.below, Tagged.below, Ev.below]
    | resolution x => cases x <;> simp [toHostLog, CallsEv.below, ResolutionEvent.input]
    | _ => simp [toHostLog, CallsEv.below, HostEv.below, Tagged.below, Ev.below, Rx.input]

/-- An ICMP error on a record is one that the calls took. -/
theorem icmp_below {nm t : Nat} {x : Tagged Message} {e : IcmpError Message} (there : .conn nm x ∈ toHostLog es)
    (is : x.ev = .entry (.icmp t e)) : .icmp e ∈ es.flatMap CallsEv.below := by
  obtain ⟨pair, opens, _⟩ := x
  obtain rfl := is
  induction es with
  | nil => simp [toHostLog] at there
  | cons ev rest ih =>
    rw [List.flatMap_cons, List.mem_append]
    cases ev with
    | host ev =>
      rcases List.mem_cons.mp (by simpa [toHostLog] using there) with rfl | later
      · exact .inl (by simp [CallsEv.below, HostEv.below, Tagged.below, Ev.below, hostBelowToCalls])
      · exact .inr (ih later)
    | _ => exact .inr (ih (by grind [toHostLog]))

theorem first_segment (took : es.flatMap CallsEv.below = [.host (.segment src dst s)]) :
    ∃ k e, (toHostLog es)[k]? = some e ∧ .segment src dst s ∈ e.below ∧
      ∀ e' ∈ (toHostLog es).take k, ∀ src' dst' s', .segment src' dst' s' ∉ e'.below := by
  classical
  obtain ⟨e, member, inside⟩ := segment_below.mp (took ▸ List.mem_singleton_self _)
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp member
  have some_ : ∃ k, ∃ e : HostEv Message, (toHostLog es)[k]? = some e ∧
      ∃ src' dst' s', .segment src' dst' s' ∈ e.below := ⟨n, e, at_, _, _, _, inside⟩
  obtain ⟨e, at_, src', dst', s', inside⟩ := Nat.find_spec some_
  have same := segment_below.mpr ⟨e, List.mem_of_getElem? at_, inside⟩
  rw [took, List.mem_singleton] at same
  cases same
  refine ⟨_, e, at_, inside, fun e' early _ _ _ other => ?_⟩
  obtain ⟨j, below, is⟩ := List.mem_take_iff_getElem.mp early
  exact Nat.find_min some_ (lt_of_lt_of_le below (min_le_left _ _))
    ⟨e', by rw [← is]; exact List.getElem?_eq_getElem _, _, _, _, other⟩

#print axioms first_segment

end TcpLayerTopJoin
