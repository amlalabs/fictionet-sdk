import IpLayer.Lemmas.SpecFields.StepReasm

/-! # Named views of `Whole.Step`: IPv4 reassembly events

One view per clause of `Whole.Step` for `frag4`, `completeReasm4`,
`completeReasmIcmp4`, `dropReasm4` and `expireReasm4`: `Step<Event>Facts`,
with `step_<event>_facts` and `Step<Event>Facts.step`. Each view is a
structure with one named field per conjunct of the spec's definition, in the
spec's order and with the spec's text, and the two theorems between them;
proofs read the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationUnique Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- The facts of a `frag4` step (RFC 791 3.2, RFC 1122 3.3.2), by name. -/
structure StepFrag4Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (link : StackBoundary.LinkCast) (q' : State) (r' : Reassembly) : Prop where
  held_none : q.held = none
  well_formed : WellFormed4 p
  clean : Clean4 p ch.timestampOption ∧ SourceRouteAllowed4 ch p
  addressed : Addressed4 cfg p link
  not_whole : ¬ Whole4 p
  aligned :
    let g := piece4 p
    Aligned g
  entry :
    let k := Host.key4 p
    let g := piece4 p
    let z := zeroIf4 cfg p link g
    (((∀ r, (k, r) ∉ q.reasm) ∧
      r' = { first := now, deadline := now + timeout cfg k, fragments := [g], last := if g.more then none else some g.finish,
             zero := z, abandoned := false }) ∨
     (∃ r, (k, r) ∈ q.reasm ∧ now < r.deadline ∧
      (ch.dropPartialOverlap4 = true → ¬ g.PartialOverlap r.fragments) ∧
      r' = { r with fragments := r.fragments ++ [g],
                    last := if g.more then r.last else some g.finish,
                    zero := match r.zero with | some z0 => some z0 | none => z }))
  next_state :
    let k := Host.key4 p
    let rest := q.reasm.filter (fun e => decide (e.1 ≠ k))
    (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
     ((∃ n z', Finished r' n z') ∧
      q' = { q with reasm := rest ++ [(k, r')], held := some k }))

/-- `Step` on `.frag4`, read by name. -/
theorem step_frag4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {q' : State}
    (hview : Step cfg ch q (.frag4 now p link) q') :
    ∃ (r' : Reassembly), StepFrag4Facts cfg ch q now p link q' r' := by
  obtain ⟨x_held_none, x_well_formed, x_clean, x_addressed, x_not_whole, x_aligned, x_r', x_entry,
      x_next_state⟩ := hview
  exact ⟨x_r', x_held_none, x_well_formed, x_clean, x_addressed, x_not_whole, x_aligned, x_entry,
      x_next_state⟩

/-- `Step` on `.frag4`, from its named facts. -/
theorem StepFrag4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {link : StackBoundary.LinkCast} {q' : State} {r' : Reassembly}
    (hview : StepFrag4Facts cfg ch q now p link q' r') :
    Step cfg ch q (.frag4 now p link) q' := by
  obtain ⟨x_held_none, x_well_formed, x_clean, x_addressed, x_not_whole, x_aligned, x_entry,
      x_next_state⟩ := hview
  exact ⟨x_held_none, x_well_formed, x_clean, x_addressed, x_not_whole, x_aligned, r', x_entry,
      x_next_state⟩

/-- The matched reassembly is discarded on a partial overlap. -/
structure StepDiscardOverlap4Facts (cfg : HostConfig) (ch : Choices) (q : State)
    (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (q' : State) where
  held_none : q.held = none
  enabled : ch.dropPartialOverlap4 = true
  input : Frag4Input cfg p link ch.timestampOption
  source_route_allowed : SourceRouteAllowed4 ch p
  aligned : Aligned (piece4 p)
  reassembly : Reassembly
  mem : (Host.key4 p, reassembly) ∈ q.reasm
  before_deadline : now < reassembly.deadline
  overlaps : (piece4 p).PartialOverlap reassembly.fragments
  state_eq : q' = { q with reasm := q.reasm.filter (fun entry => decide (entry.1 ≠ Host.key4 p)) }

theorem step_discard_overlap4_facts {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    (step : Step cfg ch q (.discardOverlap4 now p link) q') :
    Nonempty (StepDiscardOverlap4Facts cfg ch q now p link q') := by
  obtain ⟨held, enabled, input, allowed, aligned, reassembly, mem, before, overlap, state⟩ := step
  exact ⟨{ held_none := held, enabled := enabled, input := input,
           source_route_allowed := allowed, aligned := aligned
           reassembly, mem, before_deadline := before, overlaps := overlap, state_eq := state }⟩

theorem StepDiscardOverlap4Facts.step {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    (facts : StepDiscardOverlap4Facts cfg ch q now p link q') :
    Step cfg ch q (.discardOverlap4 now p link) q' :=
  ⟨facts.held_none, facts.enabled, facts.input, facts.source_route_allowed, facts.aligned,
    facts.reassembly, facts.mem, facts.before_deadline, facts.overlaps, facts.state_eq⟩

/-- A fragment of a new datagram is dropped at a full table; everything there stays: reassemblies of
other datagrams before their deadline. -/
structure StepDropFull4Facts (cfg : HostConfig) (ch : Choices) (q : State)
    (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (q' : State) : Prop where
  held_none : q.held = none
  source_route_allowed : SourceRouteAllowed4 ch p
  input : Frag4Input cfg p link ch.timestampOption
  full : q.slots ≤ q.reasm.length
  in_use : ∀ e ∈ q.reasm, e.1 ≠ Host.key4 p ∧ now < e.2.deadline
  state_eq : q' = q

theorem step_drop_full4_facts {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    (step : Step cfg ch q (.dropFull4 now p link) q') : StepDropFull4Facts cfg ch q now p link q' := by
  obtain ⟨held, allowed, input, full, in_use, state⟩ := step
  exact { held_none := held, source_route_allowed := allowed, input, full, in_use, state_eq := state }

theorem StepDropFull4Facts.step {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    (facts : StepDropFull4Facts cfg ch q now p link q') : Step cfg ch q (.dropFull4 now p link) q' :=
  ⟨facts.held_none, facts.source_route_allowed, facts.input, facts.full, facts.in_use, facts.state_eq⟩

/-- The facts of a `completeReasm4` step (RFC 1122 3.3.2, RFC 3168 5.3), with its witnesses, by name. -/
structure StepCompleteReasm4Facts (cfg : HostConfig) (ch : Choices) (q : State) (k : Key)
    (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v4 : (∃ s d pr i, k = .v4 s d pr i)
  finished : Finished r n z
  fits : FitsReassembly4 cfg q.reassembly_data4 z.header.length n
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = reassembledEcn4 z.header n code ++ body
  link_group : (link != .unicast) = z.linkGroup
  recv : Recv4 cfg full link out ch.timestampOption
  not_accepted_icmp : ¬ (FictionetSpec.Ip.v4Protocol full = 1 ∧ Accepted4 cfg full link ch.timestampOption)
  state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.completeReasm4`, read by name. -/
theorem step_complete_reasm4_facts {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {full : List UInt8} {link : StackBoundary.LinkCast} {out : Upward} {q' : State}
    (hview : Step cfg ch q (.completeReasm4 k full link out) q') :
    Nonempty (StepCompleteReasm4Facts cfg ch q k full link out q') := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_recv, x_not_accepted_icmp, x_state_eq⟩ := hview
  exact ⟨{
    r := x_r
    n := x_n
    z := x_z
    body := x_body
    code := x_code
    mem := x_mem
    key_v4 := x_key_v4
    finished := x_finished
    fits := x_fits
    reassembles := x_reassembles
    ecn := x_ecn
    full_eq := x_full_eq
    link_group := x_link_group
    recv := x_recv
    not_accepted_icmp := x_not_accepted_icmp
    state_eq := x_state_eq }⟩

/-- `Step` on `.completeReasm4`, from its named facts. -/
theorem StepCompleteReasm4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {full : List UInt8} {link : StackBoundary.LinkCast} {out : Upward} {q' : State}
    (hview : StepCompleteReasm4Facts cfg ch q k full link out q') :
    Step cfg ch q (.completeReasm4 k full link out) q' := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_recv, x_not_accepted_icmp, x_state_eq⟩ := hview
  exact ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_recv, x_not_accepted_icmp, x_state_eq⟩

/-- The facts of a `completeReasmIcmp4` step (RFC 1122 3.3.2, 3.2.2), with its witnesses, by name. -/
structure StepCompleteReasmIcmp4Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (act : Icmp4Action) (owe : List StackBoundary.Frame) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v4 : (∃ s d pr i, k = .v4 s d pr i)
  finished : Finished r n z
  fits : FitsReassembly4 cfg q.reassembly_data4 z.header.length n
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = reassembledEcn4 z.header n code ++ body
  link_group : (link != .unicast) = z.linkGroup
  icmp_protocol : FictionetSpec.Ip.v4Protocol full = 1
  accepted : Accepted4 cfg full link ch.timestampOption
  recv_icmp : RecvIcmp4 cfg full link out ch.timestampOption
  paths : HostPaths
  owed' : List StackBoundary.Frame
  answer : Answer4 cfg ch now q.paths full link act owe paths
  rerouted : Rerouted cfg paths q.owed owed'
  state_eq : q' = { q with paths := paths, owed := owed' ++ owe,
                           pmtu4 := if ch.transportValidatedPmtu then q.pmtu4 else q.pmtu4.observeIcmp cfg now full link,
                           reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.completeReasmIcmp4`, read by name. -/
theorem step_complete_reasm_icmp4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {full : List UInt8} {link : StackBoundary.LinkCast} {out : Upward}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.completeReasmIcmp4 now k full link out act owe) q') :
    Nonempty (StepCompleteReasmIcmp4Facts cfg ch q now k full link out act owe q') := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_icmp_protocol, x_accepted, x_recv_icmp, x_paths, x_owed',
      x_answer, x_rerouted, x_state_eq⟩ := hview
  exact ⟨{
    r := x_r
    n := x_n
    z := x_z
    body := x_body
    code := x_code
    mem := x_mem
    key_v4 := x_key_v4
    finished := x_finished
    fits := x_fits
    reassembles := x_reassembles
    ecn := x_ecn
    full_eq := x_full_eq
    link_group := x_link_group
    icmp_protocol := x_icmp_protocol
    accepted := x_accepted
    recv_icmp := x_recv_icmp
    paths := x_paths
    owed' := x_owed'
    answer := x_answer
    rerouted := x_rerouted
    state_eq := x_state_eq }⟩

/-- `Step` on `.completeReasmIcmp4`, from its named facts. -/
theorem StepCompleteReasmIcmp4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {full : List UInt8} {link : StackBoundary.LinkCast} {out : Upward}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} {q' : State}
    (hview : StepCompleteReasmIcmp4Facts cfg ch q now k full link out act owe q') :
    Step cfg ch q (.completeReasmIcmp4 now k full link out act owe) q' := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_icmp_protocol, x_accepted, x_recv_icmp, x_paths, x_owed',
      x_answer, x_rerouted, x_state_eq⟩ := hview
  exact ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v4, x_finished, x_fits, x_reassembles, x_ecn,
      x_full_eq, x_link_group, x_icmp_protocol, x_accepted, x_recv_icmp, x_paths, x_owed',
      x_answer, x_rerouted, x_state_eq⟩

/-- A reassembled ICMP packet cannot be processed while its reply queue is full. -/
structure Reasm4IcmpQueueFull (cfg : HostConfig) (q : State) (r : Reassembly) (length : Nat) (zero : Zero) where
  body : List UInt8
  code : Nat
  queue_full : q.ring ≤ q.owed.length
  fits : FitsReassembly4 cfg q.reassembly_data4 zero.header.length length
  reassembles : Reassembles r.fragments length body
  ecn : ReassemblyEcn r.fragments code
  icmp_protocol : FictionetSpec.Ip.v4Protocol (reassembledEcn4 zero.header length code ++ body) = 1

/-- A finished reassembly is too large or cannot be processed as ICMP. -/
structure Reasm4FinishedDrop (cfg : HostConfig) (q : State) (r : Reassembly) where
  length : Nat
  zero : Zero
  finished : Finished r length zero
  reason : ¬ FitsReassembly4 cfg q.reassembly_data4 zero.header.length length ∨ Nonempty (Reasm4IcmpQueueFull cfg q r length zero)

/-- The reason an IPv4 reassembly was dropped. -/
inductive Reasm4DropReason (cfg : HostConfig) (q : State) (r : Reassembly) where
  | finished (facts : Reasm4FinishedDrop cfg q r)
  | conflictingEcn (no_code : ¬ ∃ code, ReassemblyEcn r.fragments code)
  | beyondLast (fragment : Fragment) (last : Nat) (facts : FragmentPastLast r fragment last)
  | pastLastFragment (last extra : Fragment) (facts : FragmentPastFinal r last extra)

/-- The facts of a `dropReasm4` step (RFC 1122 3.3.2, RFC 3168 5.3), by name. -/
structure StepDropReasm4Facts (cfg : HostConfig) (q : State) (k : Key) (q' : State) where
  reassembly : Reassembly
  mem : (k, reassembly) ∈ q.reasm
  key_v4 : (∃ s d pr i, k = .v4 s d pr i)
  reason : Reasm4DropReason cfg q reassembly
  state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.dropReasm4`, read by name. -/
theorem step_drop_reasm4_facts {cfg : HostConfig} {ch : Choices} {q : State} {k : Key} {q' : State}
    (hview : Step cfg ch q (.dropReasm4 k) q') :
    Nonempty (StepDropReasm4Facts cfg q k q') := by
  obtain ⟨r, mem, key_v4, reason, state_eq⟩ := hview
  have reasons : Nonempty (Reasm4DropReason cfg q r) := by
    rcases reason with finished | conflictingEcn | beyondLast | pastLastFragment
    · obtain ⟨length, zero, complete, why⟩ := finished
      refine ⟨.finished { length := length, zero := zero, finished := complete, reason := ?_ }⟩
      rcases why with exceeds | ⟨full, fits, body, code, reassembles, ecn, protocol⟩
      · exact Or.inl exceeds
      · exact Or.inr ⟨{
          body := body, code := code, queue_full := full, fits := fits
          reassembles := reassembles, ecn := ecn, icmp_protocol := protocol }⟩
    · exact ⟨.conflictingEcn conflictingEcn⟩
    · obtain ⟨fragment, last, facts⟩ := fragment_past_last beyondLast
      exact ⟨.beyondLast fragment last facts⟩
    · obtain ⟨last, extra, facts⟩ := fragment_past_final pastLastFragment
      exact ⟨.pastLastFragment last extra facts⟩
  obtain ⟨reason⟩ := reasons
  exact ⟨{ reassembly := r, mem := mem, key_v4 := key_v4, reason := reason, state_eq := state_eq }⟩

/-- `Step` on `.dropReasm4`, from its named facts. -/
theorem StepDropReasm4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {q' : State} (hview : StepDropReasm4Facts cfg q k q') :
    Step cfg ch q (.dropReasm4 k) q' := by
  refine ⟨hview.reassembly, hview.mem, hview.key_v4, ?_, hview.state_eq⟩
  cases hview.reason with
  | finished facts =>
    refine Or.inl ⟨facts.length, facts.zero, facts.finished, ?_⟩
    rcases facts.reason with too_big | queue_full
    · exact Or.inl too_big
    · obtain ⟨full⟩ := queue_full
      exact Or.inr ⟨full.queue_full, full.fits, full.body, full.code, full.reassembles,
        full.ecn, full.icmp_protocol⟩
  | conflictingEcn no_code => exact Or.inr (Or.inl no_code)
  | beyondLast fragment last facts =>
    exact Or.inr (Or.inr (Or.inl ⟨fragment, facts.mem, last, facts.last_eq, facts.past⟩))
  | pastLastFragment last extra facts =>
    exact Or.inr (Or.inr (Or.inr ⟨last, facts.final_mem, facts.final, extra, facts.mem, facts.past⟩))

/-- `Step` on `.dropReasm4` from the entry `r` under `k`, some reason to drop it, and the next
state. -/
theorem StepDropReasm4Facts.step_of {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {q' : State} {r : Reassembly} (mem : (k, r) ∈ q.reasm) (key_v4 : ∃ s d pr i, k = .v4 s d pr i)
    (reason : Nonempty (Reasm4DropReason cfg q r))
    (state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                              held := if q.held = some k then none else q.held }) :
    Step cfg ch q (.dropReasm4 k) q' := by
  obtain ⟨reason⟩ := reason
  exact StepDropReasm4Facts.step
    { reassembly := r, mem := mem, key_v4 := key_v4, reason := reason, state_eq := state_eq }

/-- The facts of an `expireReasm4` step (RFC 1122 3.3.2, RFC 792), by name. -/
structure StepExpireReasm4Facts (cfg : HostConfig) (q : State) (now : Nat) (k : Key)
    (owe : List StackBoundary.Frame) (q' : State) (r : Reassembly) : Prop where
  mem : (k, r) ∈ q.reasm
  key_v4 : (∃ s d p i, k = .v4 s d p i)
  timed_out : r.deadline ≤ now
  unfinished : (¬ ∃ n z, Finished r n z)
  reply : ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
              ∃ z, r.zero = some z ∧
                expireReasm4QuoteSilent cfg q.paths z)) ∨
           (owe ≠ [] ∧ ∃ z full out x, r.zero = some z ∧ r.abandoned = false ∧ ¬ zeroNoErrorAbout4 z ∧
              let limit := min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram full))
              (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out owe ∧
              Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
                ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
                  broadcastTo4 cfg (destination4 z.header)⟩
                .reassemblyTimeout full x))
  state_eq : q' = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.expireReasm4`, read by name. -/
theorem step_expire_reasm4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.expireReasm4 now k owe) q') :
    ∃ (r : Reassembly), StepExpireReasm4Facts cfg q now k owe q' r := by
  obtain ⟨x_r, x_mem, x_key_v4, x_timed_out, x_unfinished, x_reply, x_state_eq⟩ := hview
  exact ⟨x_r, x_mem, x_key_v4, x_timed_out, x_unfinished, x_reply, x_state_eq⟩

/-- `Step` on `.expireReasm4`, from its named facts. -/
theorem StepExpireReasm4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {owe : List StackBoundary.Frame} {q' : State} {r : Reassembly}
    (hview : StepExpireReasm4Facts cfg q now k owe q' r) :
    Step cfg ch q (.expireReasm4 now k owe) q' := by
  obtain ⟨x_mem, x_key_v4, x_timed_out, x_unfinished, x_reply, x_state_eq⟩ := hview
  exact ⟨r, x_mem, x_key_v4, x_timed_out, x_unfinished, x_reply, x_state_eq⟩

end FictionetSpec.Ip.Host.Whole
