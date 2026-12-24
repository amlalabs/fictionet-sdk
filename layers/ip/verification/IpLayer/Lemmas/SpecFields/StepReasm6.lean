import IpLayer.Lemmas.SpecFields.StepReasm

/-! # Named views of `Whole.Step`: IPv6 reassembly events

One view per clause of `Whole.Step` for `frag6`, `dropFull6`, `completeReasm6`,
`completeReasmIcmp6`, `completeReasmReject6`, `dropReasm6`, `releaseHeld` and
`expireReasm6`: `Step<Event>Facts`, with `step_<event>_facts` and
`Step<Event>Facts.step`. Each view is a structure with one named field per
conjunct of the spec's definition, in the spec's order and with the spec's
text, and the two theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationUnique Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- The facts of a `frag6` step (RFC 8200 4.5, RFC 5722 4), by name. -/
structure StepFrag6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (p : List UInt8) (group : Bool) (position field : Nat) (q' : State)
    (r' : Reassembly) : Prop where
  held_none : q.held = none
  well_formed : WellFormed6 p
  addressed : Addressed6 cfg p
  walk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field
  queueable : Queueable cfg p (limit6 p) position
  entry :
    let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
    let g := piece6 p (limit6 p) position
    let z := zeroIf6 cfg p (limit6 p) position field group g
    (((∀ r, (k, r) ∉ q.reasm) ∧
      r' = { first := now, deadline := now + timeout cfg k, fragments := [g], last := if g.more then none else some g.finish,
             zero := z, abandoned := false }) ∨
     (∃ r, (k, r) ∈ q.reasm ∧ now < r.deadline ∧
      let bad := r.abandoned = true ∨ ∃ h ∈ r.fragments, Overlap g h ∧ (ch.dropDuplicates6 = true ∨ ¬ SameFragment g h)
      (bad ∧ r' = { r with abandoned := true }) ∨
      (¬ bad ∧ r' = { r with fragments := r.fragments ++ [g],
                             last := if g.more then r.last else some g.finish,
                             zero := match r.zero with | some z0 => some z0 | none => z })))
  next_state :
    let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
    let rest := q.reasm.filter (fun e => decide (e.1 ≠ k))
    (((¬ ∃ n z', Finished r' n z') ∧ q' = { q with reasm := rest ++ [(k, r')] }) ∨
     ((∃ n z', Finished r' n z') ∧
      q' = { q with reasm := rest ++ [(k, r')], held := some k }))

/-- `Step` on `.frag6`, read by name. -/
theorem step_frag6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {position field : Nat} {q' : State}
    (hview : Step cfg ch q (.frag6 now p group position field) q') :
    ∃ (r' : Reassembly), StepFrag6Facts cfg ch q now p group position field q' r' := by
  obtain ⟨x_held_none, x_well_formed, x_addressed, x_walk, x_queueable, x_r', x_entry,
      x_next_state⟩ := hview
  exact ⟨x_r', x_held_none, x_well_formed, x_addressed, x_walk, x_queueable, x_entry, x_next_state⟩

/-- `Step` on `.frag6`, from its named facts. -/
theorem StepFrag6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {p : List UInt8} {group : Bool} {position field : Nat} {q' : State} {r' : Reassembly}
    (hview : StepFrag6Facts cfg ch q now p group position field q' r') :
    Step cfg ch q (.frag6 now p group position field) q' := by
  obtain ⟨x_held_none, x_well_formed, x_addressed, x_walk, x_queueable, x_entry,
      x_next_state⟩ := hview
  exact ⟨x_held_none, x_well_formed, x_addressed, x_walk, x_queueable, r', x_entry, x_next_state⟩

/-- A fragment of a new datagram is dropped at a full table; everything there stays: reassemblies of
other datagrams before their deadline. -/
structure StepDropFull6Facts (cfg : HostConfig) (q : State) (now : Nat) (p : List UInt8) (q' : State)
    (position : Nat) : Prop where
  held_none : q.held = none
  input : Frag6Input cfg p position
  full : q.slots ≤ q.reasm.length
  in_use : ∀ e ∈ q.reasm, e.1 ≠ .v6 (source6 p) (destination6 p) (fragId p position) ∧ now < e.2.deadline
  state_eq : q' = q

theorem step_drop_full6_facts {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {group : Bool}
    (step : Step cfg ch q (.dropFull6 now p group) q') : ∃ position, StepDropFull6Facts cfg q now p q' position := by
  obtain ⟨held, ⟨position, input, full, in_use⟩, state⟩ := step
  exact ⟨position, { held_none := held, input, full, in_use, state_eq := state }⟩

theorem StepDropFull6Facts.step {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now : Nat} {p : List UInt8} {group : Bool} {position : Nat}
    (facts : StepDropFull6Facts cfg q now p q' position) : Step cfg ch q (.dropFull6 now p group) q' :=
  ⟨facts.held_none, ⟨position, facts.input, facts.full, facts.in_use⟩, facts.state_eq⟩

/-- The facts of a `completeReasm6` step (RFC 8200 4.5), with its witnesses, by name. -/
structure StepCompleteReasm6Facts (cfg : HostConfig) (ch : Choices) (q : State) (k : Key) (full : List UInt8)
    (group : Bool) (out : Upward) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  not_abandoned : r.abandoned = false
  not_too_long : ¬ r.TooLong
  finished : Finished r n z
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = rebuildEcn6 z body code
  group_eq : group = z.linkGroup
  recv : Recv6 cfg full group out
  not_accepted_icmp : (¬ ∃ position, Accepted6 cfg full 58 position)
  /-- A packet that is a fragment itself has a reason to be dropped. -/
  fragment : ∀ position, Frag6Input cfg full position → FragDrop6 cfg ch full position
  state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.completeReasm6`, read by name. -/
theorem step_complete_reasm6_facts {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {full : List UInt8} {group : Bool} {out : Upward} {q' : State}
    (hview : Step cfg ch q (.completeReasm6 k full group out) q') :
    Nonempty (StepCompleteReasm6Facts cfg ch q k full group out q') := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_recv, x_not_accepted_icmp,
      x_fragment, x_state_eq⟩ := hview
  exact ⟨{
    r := x_r
    n := x_n
    z := x_z
    body := x_body
    code := x_code
    mem := x_mem
    key_v6 := x_key_v6
    not_abandoned := x_not_abandoned
    not_too_long := x_not_too_long
    finished := x_finished
    reassembles := x_reassembles
    ecn := x_ecn
    full_eq := x_full_eq
    group_eq := x_group_eq
    recv := x_recv
    not_accepted_icmp := x_not_accepted_icmp
    fragment := x_fragment
    state_eq := x_state_eq }⟩

/-- `Step` on `.completeReasm6`, from its named facts. -/
theorem StepCompleteReasm6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {full : List UInt8} {group : Bool} {out : Upward} {q' : State}
    (hview : StepCompleteReasm6Facts cfg ch q k full group out q') :
    Step cfg ch q (.completeReasm6 k full group out) q' := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_recv, x_not_accepted_icmp,
      x_fragment, x_state_eq⟩ := hview
  exact ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_recv, x_not_accepted_icmp,
      x_fragment, x_state_eq⟩

/-- The facts of a `completeReasmFrag6` step (RFC 8200 4.1, 4.5), with its witnesses, by name: the packet made is kept as
a fragment by the state without its reassembly. -/
structure StepCompleteReasmFrag6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat) (k : Key)
    (full : List UInt8) (group : Bool) (position field : Nat) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  not_abandoned : r.abandoned = false
  not_too_long : ¬ r.TooLong
  finished : Finished r n z
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = rebuildEcn6 z body code
  group_eq : group = z.linkGroup
  kept : Step cfg ch { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                              held := if q.held = some k then none else q.held }
    (.frag6 now full group position field) q'

/-- `Step` on `.completeReasmFrag6`, read by name. -/
theorem step_complete_reasm_frag6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {k : Key}
    {full : List UInt8} {group : Bool} {position field : Nat} {q' : State}
    (step : Step cfg ch q (.completeReasmFrag6 now k full group position field) q') :
    Nonempty (StepCompleteReasmFrag6Facts cfg ch q now k full group position field q') := by
  obtain ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, made, cast, kept⟩ := step
  exact ⟨{
    r := r
    n := n
    z := z
    body := body
    code := code
    mem := mem
    key_v6 := key
    not_abandoned := live
    not_too_long := short
    finished := finished
    reassembles := bytes
    ecn := ecn
    full_eq := made
    group_eq := cast
    kept := kept }⟩

/-- `Step` on `.completeReasmFrag6`, from its named facts. -/
theorem StepCompleteReasmFrag6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {k : Key}
    {full : List UInt8} {group : Bool} {position field : Nat} {q' : State}
    (facts : StepCompleteReasmFrag6Facts cfg ch q now k full group position field q') :
    Step cfg ch q (.completeReasmFrag6 now k full group position field) q' :=
  ⟨facts.r, facts.n, facts.z, facts.body, facts.code, facts.mem, facts.key_v6, facts.not_abandoned, facts.not_too_long,
    facts.finished, facts.reassembles, facts.ecn, facts.full_eq, facts.group_eq, facts.kept⟩

/-- The facts of a `completeReasmIcmp6` step (RFC 8200 4.5, RFC 4443, RFC 8201 4), with its witnesses, by name. -/
structure StepCompleteReasmIcmp6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (k : Key) (full : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  not_abandoned : r.abandoned = false
  not_too_long : ¬ r.TooLong
  finished : Finished r n z
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = rebuildEcn6 z body code
  group_eq : group = z.linkGroup
  upward : (match act with
            | .toUpperLayer _ _ => RecvIcmp6 cfg full out true
            | _ => out = .none)
  position : Nat
  paths : HostPaths
  sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)
  accepted : Accepted6 cfg full 58 position
  answer : Answer6 (q.cfg6 cfg) ch now q.paths q.sent6 q.sent6Frag full position act owe sent6Frag' paths true q.pmtu6Slots
  state_eq : q' = { q with paths := paths, owed := q.owed ++ owe, sent6Frag := sent6Frag',
                           reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.completeReasmIcmp6`, read by name. -/
theorem step_complete_reasm_icmp6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {full : List UInt8} {group : Bool} {out : Upward} {act : Icmp6Action}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.completeReasmIcmp6 now k full group out act owe) q') :
    Nonempty (StepCompleteReasmIcmp6Facts cfg ch q now k full group out act owe q') := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_upward, x_position, x_paths,
      x_sent6Frag', x_accepted, x_answer, x_state_eq⟩ := hview
  exact ⟨{
    r := x_r
    n := x_n
    z := x_z
    body := x_body
    code := x_code
    mem := x_mem
    key_v6 := x_key_v6
    not_abandoned := x_not_abandoned
    not_too_long := x_not_too_long
    finished := x_finished
    reassembles := x_reassembles
    ecn := x_ecn
    full_eq := x_full_eq
    group_eq := x_group_eq
    upward := x_upward
    position := x_position
    paths := x_paths
    sent6Frag' := x_sent6Frag'
    accepted := x_accepted
    answer := x_answer
    state_eq := x_state_eq }⟩

/-- `Step` on `.completeReasmIcmp6`, from its named facts. -/
theorem StepCompleteReasmIcmp6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {full : List UInt8} {group : Bool} {out : Upward} {act : Icmp6Action}
    {owe : List StackBoundary.Frame} {q' : State}
    (hview : StepCompleteReasmIcmp6Facts cfg ch q now k full group out act owe q') :
    Step cfg ch q (.completeReasmIcmp6 now k full group out act owe) q' := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_upward, x_position, x_paths,
      x_sent6Frag', x_accepted, x_answer, x_state_eq⟩ := hview
  exact ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_upward, x_position, x_paths,
      x_sent6Frag', x_accepted, x_answer, x_state_eq⟩

/-- The facts of a `completeReasmReject6` step (RFC 8200 4, 4.5), with its witnesses, by name. -/
structure StepCompleteReasmReject6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (k : Key) (full : List UInt8) (group : Bool) (e : Ipv6Error)
    (owe : Option StackBoundary.Frame) (q' : State) : Type where
  r : Reassembly
  n : Nat
  z : Zero
  body : List UInt8
  code : Nat
  mem : (k, r) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  not_abandoned : r.abandoned = false
  not_too_long : ¬ r.TooLong
  finished : Finished r n z
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = rebuildEcn6 z body code
  group_eq : group = z.linkGroup
  rejected : (Reject6 cfg ch now q.errors6 full group e owe ∨
               (owe = none ∧ Addressed6 cfg full ∧
                 ((¬ ∃ a, (nodeAddresses cfg).ownUnicast a) ∨
                  (∃ f, Reject6 cfg ch now q.errors6 full group e (some f) ∧
                    ¬ ∃ hop, FirstHop cfg q.paths (key6 f.bytes) hop))))
  state_eq : q' = { q.owe q.paths owe with
               reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
               errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList,
               held := if q.held = some k then none else q.held }

/-- `Step` on `.completeReasmReject6`, read by name. -/
theorem step_complete_reasm_reject6_facts {cfg : HostConfig} {ch : Choices} {q : State}
    {now : Nat} {k : Key} {full : List UInt8} {group : Bool} {e : Ipv6Error}
    {owe : Option StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.completeReasmReject6 now k full group e owe) q') :
    Nonempty (StepCompleteReasmReject6Facts cfg ch q now k full group e owe q') := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_rejected, x_state_eq⟩ := hview
  exact ⟨{
    r := x_r
    n := x_n
    z := x_z
    body := x_body
    code := x_code
    mem := x_mem
    key_v6 := x_key_v6
    not_abandoned := x_not_abandoned
    not_too_long := x_not_too_long
    finished := x_finished
    reassembles := x_reassembles
    ecn := x_ecn
    full_eq := x_full_eq
    group_eq := x_group_eq
    rejected := x_rejected
    state_eq := x_state_eq }⟩

/-- `Step` on `.completeReasmReject6`, from its named facts. -/
theorem StepCompleteReasmReject6Facts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {now : Nat} {k : Key} {full : List UInt8} {group : Bool} {e : Ipv6Error}
    {owe : Option StackBoundary.Frame} {q' : State}
    (hview : StepCompleteReasmReject6Facts cfg ch q now k full group e owe q') :
    Step cfg ch q (.completeReasmReject6 now k full group e owe) q' := by
  obtain ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_rejected, x_state_eq⟩ := hview
  exact ⟨x_r, x_n, x_z, x_body, x_code, x_mem, x_key_v6, x_not_abandoned, x_not_too_long,
      x_finished, x_reassembles, x_ecn, x_full_eq, x_group_eq, x_rejected, x_state_eq⟩

/-- The completed IPv6 datagram needed an ICMP reply while the queue was full. -/
structure Reasm6IcmpQueueFull (cfg : HostConfig) (q : State) (r : Reassembly) (length : Nat) (zero : Zero) where
  body : List UInt8
  code : Nat
  queue_full : q.ring ≤ q.owed.length
  reassembles : Reassembles r.fragments length body
  ecn : ReassemblyEcn r.fragments code
  needs_reply : let full := rebuildEcn6 zero body code
    (∃ pos, Accepted6 cfg full 58 pos) ∨ (∃ e, FictionetSpec.Ip.Ipv6HasError (protocolConfig6 cfg) full e)

/-- A completed IPv6 reassembly was too long or required an ICMP reply on a full queue. -/
structure Reasm6FinishedDrop (cfg : HostConfig) (ch : Choices) (q : State) (r : Reassembly) where
  length : Nat
  zero : Zero
  finished : Finished r length zero
  reason : (ch.jumbograms6 = false ∧ zero.header.length - 40 + length > 65535) ∨
    Nonempty (Reasm6IcmpQueueFull cfg q r length zero)

/-- The reason an IPv6 reassembly was dropped. -/
inductive Reasm6DropReason (cfg : HostConfig) (ch : Choices) (q : State) (r : Reassembly) where
  | finished (facts : Reasm6FinishedDrop cfg ch q r)
  | conflictingEcn (no_code : ¬ ∃ code, ReassemblyEcn r.fragments code)
  | pastLastFragment (last extra : Fragment) (facts : FragmentPastFinal r last extra)

/-- The facts of a `dropReasm6` step (RFC 8200 4.5, RFC 3168 5.3), by name. -/
structure StepDropReasm6Facts (cfg : HostConfig) (ch : Choices) (q : State) (k : Key) (q' : State) where
  reassembly : Reassembly
  mem : (k, reassembly) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  reason : Reasm6DropReason cfg ch q reassembly
  state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           held := if q.held = some k then none else q.held }

/-- `Step` on `.dropReasm6`, read by name. -/
theorem step_drop_reasm6_facts {cfg : HostConfig} {ch : Choices} {q : State} {k : Key} {q' : State}
    (hview : Step cfg ch q (.dropReasm6 k) q') : Nonempty (StepDropReasm6Facts cfg ch q k q') := by
  obtain ⟨r, mem, key_v6, reason, state_eq⟩ := hview
  have reasons : Nonempty (Reasm6DropReason cfg ch q r) := by
    rcases reason with finished | conflictingEcn | pastLastFragment
    · obtain ⟨length, zero, complete, why⟩ := finished
      refine ⟨.finished { length := length, zero := zero, finished := complete, reason := ?_ }⟩
      rcases why with too_long | ⟨full, body, code, reassembles, ecn, needs_reply⟩
      · exact Or.inl too_long
      · exact Or.inr ⟨{
          body := body, code := code, queue_full := full, reassembles := reassembles
          ecn := ecn, needs_reply := needs_reply }⟩
    · exact ⟨.conflictingEcn conflictingEcn⟩
    · obtain ⟨last, extra, facts⟩ := fragment_past_final pastLastFragment
      exact ⟨.pastLastFragment last extra facts⟩
  obtain ⟨reason⟩ := reasons
  exact ⟨{ reassembly := r, mem := mem, key_v6 := key_v6, reason := reason, state_eq := state_eq }⟩

/-- `Step` on `.dropReasm6`, from its named facts. -/
theorem StepDropReasm6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {q' : State} (hview : StepDropReasm6Facts cfg ch q k q') :
    Step cfg ch q (.dropReasm6 k) q' := by
  refine ⟨hview.reassembly, hview.mem, hview.key_v6, ?_, hview.state_eq⟩
  cases hview.reason with
  | finished facts =>
    refine Or.inl ⟨facts.length, facts.zero, facts.finished, ?_⟩
    rcases facts.reason with too_long | queue_full
    · exact Or.inl too_long
    · obtain ⟨full⟩ := queue_full
      exact Or.inr ⟨full.queue_full, full.body, full.code, full.reassembles, full.ecn, full.needs_reply⟩
  | conflictingEcn no_code => exact Or.inr (Or.inl no_code)
  | pastLastFragment last extra facts =>
    exact Or.inr (Or.inr ⟨last, facts.final_mem, facts.final, extra, facts.mem, facts.past⟩)

/-- `Step` on `.dropReasm6` from the entry, the named reason, and the next state. -/
theorem StepDropReasm6Facts.step_of {cfg : HostConfig} {ch : Choices} {q : State} {k : Key}
    {q' : State} {r : Reassembly} (mem : (k, r) ∈ q.reasm) (key_v6 : ∃ s d i, k = .v6 s d i)
    (reason : Nonempty (Reasm6DropReason cfg ch q r))
    (state_eq : q' = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                              held := if q.held = some k then none else q.held }) :
    Step cfg ch q (.dropReasm6 k) q' := by
  obtain ⟨reason⟩ := reason
  exact StepDropReasm6Facts.step
    { reassembly := r, mem := mem, key_v6 := key_v6, reason := reason, state_eq := state_eq }

/-- The facts of a `releaseHeld` step (RFC 8201 4), with its witnesses, by name. -/
structure StepReleaseHeldFacts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat) (k : Key)
    (packet4 : Option (List UInt8 × StackBoundary.LinkCast)) (q' : State) : Type where
  held_eq : q.held = some k
  r : Reassembly
  n : Nat
  z : Zero
  paths : HostPaths
  cache4 : Pmtu4Cache
  mem : (k, r) ∈ q.reasm
  finished : Finished r n z
  released : if ch.transportValidatedPmtu then paths = q.paths
             else HeldReleased (q.cfg6 cfg) q now k r n z paths
  cache : if ch.transportValidatedPmtu then cache4 = q.pmtu4
          else HeldReleasedCache4 cfg ch.timestampOption q now k r n z packet4 cache4
  state_eq : q' = { q with paths := paths, reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)),
                           pmtu4 := cache4, held := none }

/-- `Step` on `.releaseHeld`, read by name. -/
theorem step_release_held_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {packet4 : Option (List UInt8 × StackBoundary.LinkCast)} {q' : State}
    (hview : Step cfg ch q (.releaseHeld now k packet4) q') :
    Nonempty (StepReleaseHeldFacts cfg ch q now k packet4 q') := by
  obtain ⟨x_held_eq, x_r, x_n, x_z, x_paths, x_cache4, x_mem, x_finished, x_released, x_cache,
      x_state_eq⟩ := hview
  exact ⟨{
    held_eq := x_held_eq
    r := x_r
    n := x_n
    z := x_z
    paths := x_paths
    cache4 := x_cache4
    mem := x_mem
    finished := x_finished
    released := x_released
    cache := x_cache
    state_eq := x_state_eq }⟩

/-- `Step` on `.releaseHeld`, from its named facts. -/
theorem StepReleaseHeldFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {packet4 : Option (List UInt8 × StackBoundary.LinkCast)} {q' : State}
    (hview : StepReleaseHeldFacts cfg ch q now k packet4 q') :
    Step cfg ch q (.releaseHeld now k packet4) q' := by
  obtain ⟨x_held_eq, x_r, x_n, x_z, x_paths, x_cache4, x_mem, x_finished, x_released, x_cache,
      x_state_eq⟩ := hview
  exact ⟨x_held_eq, x_r, x_n, x_z, x_paths, x_cache4, x_mem, x_finished, x_released, x_cache,
      x_state_eq⟩

/-- The facts of an `expireReasm6` step (RFC 8200 4.5, RFC 4443 3.3), by name. -/
structure StepExpireReasm6Facts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (k : Key) (owe : Option StackBoundary.Frame) (q' : State) (r : Reassembly) : Prop where
  mem : (k, r) ∈ q.reasm
  key_v6 : (∃ s d i, k = .v6 s d i)
  timed_out : r.deadline ≤ now
  unfinished : (¬ ∃ n z, Finished r n z)
  reply : (match owe with
            | none => True
            | some f => ∃ z report out x, r.zero = some z ∧ r.abandoned = false ∧
                Icmp6ReportFor (protocolConfig6 cfg) (nodeAddresses cfg)
                  ⟨z.invoking, z.linkGroup, cfg.anycast6 (source6 z.header), false⟩
                  .reassemblyTimeout False ch.burst ch.perSecond (now / ch.tickMs)
                  (q.errors6.map (· / ch.tickMs)) report ∧
                report = some (out, x) ∧ f.bytes = out ∧ f.tos = trafficClass6 out)
  state_eq : q' = { q.owe q.paths owe with
               reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
               errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList,
               held := if q.held = some k then none else q.held }

/-- `Step` on `.expireReasm6`, read by name. -/
theorem step_expire_reasm6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {owe : Option StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.expireReasm6 now k owe) q') :
    ∃ (r : Reassembly), StepExpireReasm6Facts cfg ch q now k owe q' r := by
  obtain ⟨x_r, x_mem, x_key_v6, x_timed_out, x_unfinished, x_reply, x_state_eq⟩ := hview
  exact ⟨x_r, x_mem, x_key_v6, x_timed_out, x_unfinished, x_reply, x_state_eq⟩

/-- `Step` on `.expireReasm6`, from its named facts. -/
theorem StepExpireReasm6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : Key} {owe : Option StackBoundary.Frame} {q' : State} {r : Reassembly}
    (hview : StepExpireReasm6Facts cfg ch q now k owe q' r) :
    Step cfg ch q (.expireReasm6 now k owe) q' := by
  obtain ⟨x_mem, x_key_v6, x_timed_out, x_unfinished, x_reply, x_state_eq⟩ := hview
  exact ⟨r, x_mem, x_key_v6, x_timed_out, x_unfinished, x_reply, x_state_eq⟩

end FictionetSpec.Ip.Host.Whole
