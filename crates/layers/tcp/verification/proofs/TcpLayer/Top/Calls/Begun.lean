import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.ReceiveGives.InOneCall
import TcpLayer.Top.Join.RecordOpened

/-! # What begins a connection

A connection begins by an active OPEN or by the peer's SYN that it processes (RFC 9293 3.10.1, 3.10.7.2, 3.10.7.3). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq (proj_append)
open TcpLayerTopJoin TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {a : Agreed}
  {net : Network} {reopened handedOff cookie : Bool} {staleOffer : Nat → List (Option Bool)} {pre post : List (Entry Message)}

/-- The entries have an active OPEN, or a SYN without an ACK that the connection processed. -/
def HasBegun (es : List (Entry Message)) : Prop :=
  (∃ t here b route, .user t (.openActive here b route) ∈ es) ∨
    ∃ x m, .received x m ∈ es ∧ x.seg.isInitialSyn = true ∧ x.d.action = .process

theorem HasBegun.append {es : List (Entry Message)} (begun : HasBegun es) (more : List (Entry Message)) : HasBegun (es ++ more) :=
  begun.imp (fun ⟨t, here, b, route, inside⟩ => ⟨t, here, b, route, List.mem_append_left _ inside⟩)
    fun ⟨x, m, inside, is⟩ => ⟨x, m, List.mem_append_left _ inside, is⟩

/-- A connection that left the start has begun. -/
theorem begun_of_left (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (pre ++ post) reopened staleOffer
    handedOff cookie) (left : Uniq.isStartPhase (proj pre) = false) : HasBegun pre := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => cases left
  | append_singleton pre e ih =>
    rw [List.append_assoc] at trace
    by_contra none_
    have start := Bool.of_not_eq_false (mt (ih trace) fun begun => none_ (begun.append _))
    refine Bool.false_ne_true (left.symm.trans (start_step trace start (Bool.of_not_eq_true fun active => ?_) fun x m is syn => none_ ?_))
    · exact none_ (.append (.inl (active_mem active)) _)
    · exact .inr ⟨x, m, List.mem_append_right _ (is ▸ List.mem_singleton_self _), syn⟩

end TcpTop
