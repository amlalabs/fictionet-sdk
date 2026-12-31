import RfcFormIpHost
import IpLayer.Top.Fragment.Rule

/-! # Named views of `Whole.Step`: arrival events

One view per clause of `Whole.Step` for `recv4`, `recv6`, `reject6`, `icmp4`,
`icmp6`, `handBack4`, `handBack6` and `errorBack`: `Step<Event>Facts`, with
`step_<event>_facts` and `Step<Event>Facts.step`. Each view is a structure
with one named field per conjunct of the spec's definition, in the spec's
order and with the spec's text, and the two theorems between them; proofs read
the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationCounted Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- The facts of a `recv4` step (RFC 791 3.3, RFC 1122 3.4), by name. -/
structure StepRecv4Facts (cfg : HostConfig) (ch : Choices) (q : State) (p : List UInt8)
    (link : StackBoundary.LinkCast) (out : Upward) (q' : State) : Prop where
  receive : (SourceRouteAllowed4 ch p ∧
    Recv4WithAcquiring cfg q.acquiring4 p link out ch.timestampOption ∧
    ¬ (FictionetSpec.Ip.v4Protocol p = 1 ∧ Accepted4 cfg p link ch.timestampOption) ∧
    (Frag4Input cfg p link ch.timestampOption → FragDrop4 cfg q p)) ∨
    (¬ SourceRouteAllowed4 ch p ∧ out = .none)
  state_eq : q' = q

/-- `Step` on `.recv4`, read by name. -/
theorem step_recv4_facts {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8}
    {link : StackBoundary.LinkCast} {out : Upward} {q' : State}
    (hview : Step cfg ch q (.recv4 p link out) q') :
    StepRecv4Facts cfg ch q p link out q' :=
  { receive := hview.left, state_eq := hview.right }

/-- `Step` on `.recv4`, from its named facts. -/
theorem StepRecv4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8}
    {link : StackBoundary.LinkCast} {out : Upward} {q' : State}
    (hview : StepRecv4Facts cfg ch q p link out q') :
    Step cfg ch q (.recv4 p link out) q' :=
  ⟨hview.receive, hview.state_eq⟩

/-- The facts of a `recv6` step (RFC 8200 4), by name. -/
structure StepRecv6Facts (cfg : HostConfig) (ch : Choices) (q : State) (p : List UInt8)
    (group : Bool) (out : Upward) (q' : State) : Prop where
  recv : ((Recv6 cfg p group out ∧ (¬ ∃ position, Accepted6 cfg p 58 position) ∧
             ∀ position, Frag6Input cfg p position → FragDrop6 cfg ch q p position) ∨
           (ch.jumbograms6 = false ∧ out = .none ∧ 2 ^ 32 ≤ limit6 p))
  state_eq : q' = q

/-- `Step` on `.recv6`, read by name. -/
theorem step_recv6_facts {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8}
    {group : Bool} {out : Upward} {q' : State}
    (hview : Step cfg ch q (.recv6 p group out) q') :
    StepRecv6Facts cfg ch q p group out q' := by
  obtain ⟨x_recv, x_state_eq⟩ := hview
  exact ⟨x_recv, x_state_eq⟩

/-- `Step` on `.recv6`, from its named facts. -/
theorem StepRecv6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {p : List UInt8}
    {group : Bool} {out : Upward} {q' : State}
    (hview : StepRecv6Facts cfg ch q p group out q') :
    Step cfg ch q (.recv6 p group out) q' := by
  obtain ⟨x_recv, x_state_eq⟩ := hview
  exact ⟨x_recv, x_state_eq⟩

/-- The facts of a `reject6` step (RFC 8200 4, RFC 4443 2.4), by name. -/
structure StepReject6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (q' : State) : Prop where
  rejected : (Reject6 cfg ch now q.errors6 p group e owe ∨
               (owe = none ∧ Addressed6 cfg p ∧
                 ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
                  (∃ f, Reject6 cfg ch now q.errors6 p group e (some f) ∧
                    ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop))))
  state_eq : q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }

/-- `Step` on `.reject6`, read by name. -/
theorem step_reject6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.reject6 now p group e owe) q') :
    StepReject6Facts cfg ch q now p group e owe q' := by
  obtain ⟨x_rejected, x_state_eq⟩ := hview
  exact ⟨x_rejected, x_state_eq⟩

/-- `Step` on `.reject6`, from its named facts. -/
theorem StepReject6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} {q' : State}
    (hview : StepReject6Facts cfg ch q now p group e owe q') :
    Step cfg ch q (.reject6 now p group e owe) q' := by
  obtain ⟨x_rejected, x_state_eq⟩ := hview
  exact ⟨x_rejected, x_state_eq⟩

/-- The facts of an `icmp4` step (RFC 792, RFC 1122 3.2.2), by name. -/
structure StepIcmp4Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action)
    (owe : List StackBoundary.Frame) (q' : State) (paths : HostPaths)
    (owed' : List StackBoundary.Frame) : Prop where
  icmp_protocol : FictionetSpec.Ip.v4Protocol p = 1
  accepted : Accepted4 cfg p link ch.timestampOption ∧ SourceRouteAllowed4 ch p
  recv_icmp : RecvIcmp4 cfg p link out ch.timestampOption
  answer : Answer4 cfg ch now q.paths q.pmtu4 (emtu4Of cfg q.reassembly_data4 - 20) p link act owe paths
  rerouted : Rerouted cfg paths q.owed owed'
  state_eq : q' = { q with paths := paths, owed := owed' ++ owe,
                           pmtu4 := if ch.restrictPmtuToTransportOrEchoReply then q.pmtu4 else q.pmtu4.observeIcmp cfg now p link }

/-- `Step` on `.icmp4`, read by name. -/
theorem step_icmp4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {out : Upward} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.icmp4 now p link out act owe) q') :
    ∃ (paths : HostPaths) (owed' : List StackBoundary.Frame),
        StepIcmp4Facts cfg ch q now p link out act owe q' paths owed' := by
  obtain ⟨x_icmp_protocol, x_accepted, x_recv_icmp, x_paths, x_owed', x_answer, x_rerouted,
      x_state_eq⟩ := hview
  exact ⟨x_paths, x_owed', x_icmp_protocol, x_accepted, x_recv_icmp, x_answer, x_rerouted,
      x_state_eq⟩

/-- `Step` on `.icmp4`, from its named facts. -/
theorem StepIcmp4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {out : Upward} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} {q' : State} {paths : HostPaths}
    {owed' : List StackBoundary.Frame}
    (hview : StepIcmp4Facts cfg ch q now p link out act owe q' paths owed') :
    Step cfg ch q (.icmp4 now p link out act owe) q' := by
  obtain ⟨x_icmp_protocol, x_accepted, x_recv_icmp, x_answer, x_rerouted, x_state_eq⟩ := hview
  exact ⟨x_icmp_protocol, x_accepted, x_recv_icmp, paths, owed', x_answer, x_rerouted, x_state_eq⟩

/-- The facts of an `icmp6` step (RFC 4443 2.4, 4; RFC 8201 4), by name. -/
structure StepIcmp6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (q' : State) (position : Nat) (paths : HostPaths)
    (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)) : Prop where
  upward : (match act with
            | .toUpperLayer _ _ => RecvIcmp6 cfg p out
            | _ => out = .none)
  accepted : Accepted6 cfg p 58 position
  answer : Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag (room6 cfg q) p position act owe sent6Frag' paths (cacheSlots := q.pmtu6Slots)
    (heldSource := fun src => q.six.held.any (fun a => src == a.1))
  state_eq : q' = { q with paths := paths, owed := q.owed ++ owe, sent6Frag := sent6Frag' }

/-- `Step` on `.icmp6`, read by name. -/
theorem step_icmp6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {out : Upward} {act : Icmp6Action}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.icmp6 now p group out act owe) q') :
    ∃ (position : Nat) (paths : HostPaths)
        (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)),
        StepIcmp6Facts cfg ch q now p out act owe q' position paths sent6Frag' := by
  obtain ⟨x_upward, x_position, x_paths, x_sent6Frag', x_accepted, x_answer, x_state_eq⟩ := hview
  exact ⟨x_position, x_paths, x_sent6Frag', x_upward, x_accepted, x_answer, x_state_eq⟩

/-- `Step` on `.icmp6`, from its named facts. -/
theorem StepIcmp6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {out : Upward} {act : Icmp6Action}
    {owe : List StackBoundary.Frame} {q' : State} {position : Nat} {paths : HostPaths}
    {sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    (hview : StepIcmp6Facts cfg ch q now p out act owe q' position paths sent6Frag') :
    Step cfg ch q (.icmp6 now p group out act owe) q' := by
  obtain ⟨x_upward, x_accepted, x_answer, x_state_eq⟩ := hview
  exact ⟨x_upward, position, paths, sent6Frag', x_accepted, x_answer, x_state_eq⟩

/-- The facts of a `handBack4` step (RFC 1122 3.2.2), by name. -/
structure StepHandBack4Facts (cfg : HostConfig) (q : State) (p : List UInt8)
    (link : StackBoundary.LinkCast) (why : HandBack) (owe : List StackBoundary.Frame)
    (q' : State) : Prop where
  hand_back : HandBack4 cfg q.paths p link why owe
  state_eq : q' = { q with owed := q.owed ++ owe }

/-- `Step` on `.handBack4`, read by name. -/
theorem step_hand_back4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.handBack4 now p link why owe) q') :
    StepHandBack4Facts cfg q p link why owe q' := by
  obtain ⟨x_hand_back, x_state_eq⟩ := hview
  exact ⟨x_hand_back, x_state_eq⟩

/-- `Step` on `.handBack4`, from its named facts. -/
theorem StepHandBack4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : StepHandBack4Facts cfg q p link why owe q') :
    Step cfg ch q (.handBack4 now p link why owe) q' := by
  obtain ⟨x_hand_back, x_state_eq⟩ := hview
  exact ⟨x_hand_back, x_state_eq⟩

/-- The facts of a `handBack6` step (RFC 4443 2.4), by name. -/
structure StepHandBack6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
    (owe : Option StackBoundary.Frame) (q' : State) : Prop where
  hand_back : (HandBack6 cfg ch now q.errors6 p (link != .unicast) why owe ∨
                (owe = none ∧
                  ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
                   (∃ f, HandBack6 cfg ch now q.errors6 p (link != .unicast) why (some f) ∧
                     ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop))))
  state_eq : q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }

/-- `Step` on `.handBack6`, read by name. -/
theorem step_hand_back6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : Option StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.handBack6 now p link why owe) q') :
    StepHandBack6Facts cfg ch q now p link why owe q' := by
  obtain ⟨x_hand_back, x_state_eq⟩ := hview
  exact ⟨x_hand_back, x_state_eq⟩

/-- `Step` on `.handBack6`, from its named facts. -/
theorem StepHandBack6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack}
    {owe : Option StackBoundary.Frame} {q' : State}
    (hview : StepHandBack6Facts cfg ch q now p link why owe q') :
    Step cfg ch q (.handBack6 now p link why owe) q' := by
  obtain ⟨x_hand_back, x_state_eq⟩ := hview
  exact ⟨x_hand_back, x_state_eq⟩

/-- The facts of an `errorBack` step (RFC 1122 3.2.2), by name. -/
structure StepErrorBackFacts (q q' : State) : Prop where
  state_eq : q' = q

/-- `Step` on `.errorBack`, read by name. -/
theorem step_error_back_facts {cfg : HostConfig} {ch : Choices} {q : State} {protocol : Nat}
    {e : Error} {q' : State}
    (hview : Step cfg ch q (.errorBack protocol e) q') :
    StepErrorBackFacts q q' :=
  ⟨hview⟩

/-- `Step` on `.errorBack`, from its named facts. -/
theorem StepErrorBackFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {protocol : Nat}
    {e : Error} {q' : State}
    (hview : StepErrorBackFacts q q') :
    Step cfg ch q (.errorBack protocol e) q' :=
  hview.state_eq

end FictionetSpec.Ip.Host.Whole
