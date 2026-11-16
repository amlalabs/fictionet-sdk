import Spec
import FictionetEngines

namespace QuicEndpointSpec

theorem fresh_binding_preserves_owner (s : State) (b : Binding)
    (owners : UniqueOwner s.issued) (fresh : Fresh s b) :
    UniqueOwner (s.issued ++ [(b.id, b.conn)]) := by
  intro identifier a c ha hc
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha hc
  rcases ha with ha | ha
  · rcases hc with hc | hc
    · exact owners identifier a c ha hc
    · exact False.elim ((fresh.1 (identifier, a) ha).1 hc.1)
  · rcases hc with hc | hc
    · exact False.elim ((fresh.1 (identifier, c) hc).1 ha.1)
    · exact ha.2.trans hc.2.symm

end QuicEndpointSpec

open Aeneas Aeneas.Std Result
open fictionet_engines.quic_endpoint

namespace QuicEndpointProofs

/- The complete datagram operation is a remaining refinement target. This
statement uses the translated operation, including parsing and table updates. -/
def ReceiveRefinement {B A H R T O : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (aead : fictionet_engines.fictionet_crypto.aead.Aead A)
    (hash : fictionet_engines.fictionet_crypto.hash.Hash H O)
    (random : fictionet_engines.fictionet_crypto.random.Random R)
    (timers : fictionet_engines.fictionet_core.timers.Timers T Usize)
    (abstractEndpoint : Endpoint B A H R T O → QuicEndpointSpec.State)
    (abstractPacket : Datagram B → QuicEndpointSpec.Packet)
    (crypto : QuicEndpointSpec.Crypto) : Prop :=
  ∀ before packet result after,
    Endpoint.receive buffer aead hash random timers before packet = ok (result, after) →
    QuicEndpointSpec.MachineStep crypto (abstractEndpoint before)
      (.datagram (abstractPacket packet))
      (match result with | .Ok _ => .consumed | .Err _ => .dropped)
      (abstractEndpoint after)

def abstractPhase : State → QuicEndpointSpec.Phase
  | .Vacant => .vacant
  | .Retry => .retryReady
  | .Retrying => .awaitingToken
  | .Pending => .awaitingDecision
  | .Active => .active
  | .Draining => .draining
  | .Negotiation => .negotiationReady
  | .Reset => .resetReady

def abstractMessage : Signal → QuicEndpointSpec.Message
  | .Incoming => .incoming
  | .Negotiate => .negotiate
  | .StatelessReset => .statelessReset
  | .Open => .open
  | .Challenge => .challenge
  | .Sent => .controlPulled
  | .Validated => .validToken
  | .Accept => .accept
  | .Reject => .reject
  | .PeerReset => .peerReset
  | .Expire => .timeout
  | .Close => .close

theorem phase_refines (before : State) (message : Signal) :
    ∃ after, transition before message = ok after ∧
      QuicEndpointSpec.PhaseStep (abstractPhase before) (abstractMessage message) (abstractPhase after) := by
  cases before <;> cases message <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [abstractPhase, abstractMessage] <;>
    solve
    | exact .incoming
    | exact .negotiate
    | exact .statelessReset
    | exact .opened
    | exact .challenge
    | exact .retrySent
    | exact .validated
    | exact .accepted
    | exact .rejected
    | exact .reset
    | exact .timeoutRetry
    | exact .timeoutToken
    | exact .timeoutDecision
    | exact .timeoutDraining
    | exact .closed
    | exact .drained
    | exact .negotiationSent
    | exact .resetSent
    | exact .abandonNegotiation
    | exact .abandonReset
    | apply QuicEndpointSpec.PhaseStep.unchanged; simp

theorem draining_never_reactivates (message : Signal) :
    ∃ after, transition .Draining message = ok after ∧ (after = .Draining ∨ after = .Vacant) := by
  cases message <;> simp [transition]

theorem reservation_total (n : U64) :
    ∃ result, reserve n = ok result ∧
      match result with
      | .Ok (conn, after) => conn = n ∧ after.val = n.val + 1
      | .Err error => error = .Exhausted ∧ n.val = 2^64 - 1 := by
  have bound := U64.checked_add_bv_spec n 1#u64
  cases addition : U64.checked_add n 1#u64 with
  | none =>
    refine ⟨.Err .Exhausted, ?_, rfl, ?_⟩
    · simp [reserve, addition, lift]
    · simp only [addition] at bound
      scalar_tac
  | some after =>
    refine ⟨.Ok (n, after), ?_, rfl, ?_⟩
    · simp [reserve, addition, lift]
    · simp only [addition] at bound
      simpa using bound.2.1

theorem reservation_success (n conn after : U64)
    (success : reserve n = ok (.Ok (conn, after))) :
    conn = n ∧ after.val = n.val + 1 := by
  obtain ⟨result, computed, property⟩ := reservation_total n
  rw [success] at computed
  simp only [ok.injEq] at computed
  cases computed
  exact property

inductive Reservations : U64 → List U64 → U64 → Prop where
  | empty : Reservations n [] n
  | next : reserve n = ok (.Ok (conn, after)) → Reservations after rest last →
      Reservations n (conn :: rest) last

theorem cursor_monotone (run : Reservations first names last) : first.val ≤ last.val := by
  induction run with
  | empty => omega
  | next edge _ ih =>
    obtain ⟨rfl, advance⟩ := reservation_success _ _ _ edge
    omega

theorem reservation_history (run : Reservations first names last) :
    names.Pairwise (fun a b => a.val < b.val) ∧
    (∀ n ∈ names, first.val ≤ n.val ∧ n.val < last.val) := by
  induction run with
  | empty => simp
  | @next n conn after rest last edge tail ih =>
    obtain ⟨rfl, advance⟩ := reservation_success _ _ _ edge
    obtain ⟨ordered, bounds⟩ := ih
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ordered⟩
      intro item member
      have := bounds item member
      omega
    · intro item member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · have := cursor_monotone tail
        omega
      · have := bounds item member
        omega

theorem reservation_history_no_reuse (run : Reservations first names last) :
    names.Pairwise (· ≠ ·) := by
  apply (reservation_history run).1.imp
  intro a b increasing equal
  subst b
  omega

end QuicEndpointProofs
