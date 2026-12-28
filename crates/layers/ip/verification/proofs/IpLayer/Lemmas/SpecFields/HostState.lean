import RfcFormIpHost

/-! # Named views of the whole host's state rules

Views of `State.Initial`, `State.Overdue` and `HeldTooBig6` of
`RfcFormIpHost`. Each view is a structure with one named field per conjunct of
the spec's definition, in the spec's order and with the spec's text, and the
two theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationCounted Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

theorem firstHop_cfg6 (q : State) (cfg : HostConfig) (st : HostPaths)
    (k : PathKey) (hop : List UInt8) :
    FirstHop (q.cfg6 cfg) st k hop ↔ FirstHop cfg st k hop := by
  constructor <;> intro route <;> cases route
  all_goals first
    | exact .onLink (by assumption)
    | exact .cached _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    | exact .byDefault _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)

/-- The facts of `State.Initial`, by name. -/
structure State.InitialFields (q : State) : Prop where
  paths_initial : q.paths.Initial
  owed_nil : q.owed = []
  errors6_nil : q.errors6 = []
  sent4_nil : q.sent4 = []
  sent6_nil : q.sent6 = []
  sent6_frag_nil : q.sent6Frag = []
  reasm_nil : q.reasm = []
  held_none : q.held = none
  slots_pos : 1 ≤ q.slots
  ring_pos : 1 ≤ q.ring
  not_acquiring : q.acquiring4 = false
  any_ip_off : q.anyIp = false
  pmtu4_empty : q.pmtu4 = Pmtu4Cache.empty q.pmtu4.count
  link_mtu6_none : q.linkMtu6 = none

/-- `State.Initial`, read by name. -/
theorem State.Initial.fields {q : State}
    (hview : State.Initial q) :
    State.InitialFields q := by
  obtain ⟨x_paths_initial, x_owed_nil, x_errors6_nil, x_sent4_nil, x_sent6_nil, x_sent6_frag_nil,
      x_reasm_nil, x_held_none, x_slots_pos, x_ring_pos, x_not_acquiring, x_any_ip_off,
      x_pmtu4_empty, x_link_mtu6_none⟩ := hview
  exact ⟨x_paths_initial, x_owed_nil, x_errors6_nil, x_sent4_nil, x_sent6_nil, x_sent6_frag_nil,
      x_reasm_nil, x_held_none, x_slots_pos, x_ring_pos, x_not_acquiring, x_any_ip_off,
      x_pmtu4_empty, x_link_mtu6_none⟩

/-- `State.Initial`, from its named facts. -/
theorem State.InitialFields.spec {q : State}
    (hview : State.InitialFields q) :
    State.Initial q := by
  obtain ⟨x_paths_initial, x_owed_nil, x_errors6_nil, x_sent4_nil, x_sent6_nil, x_sent6_frag_nil,
      x_reasm_nil, x_held_none, x_slots_pos, x_ring_pos, x_not_acquiring, x_any_ip_off,
      x_pmtu4_empty, x_link_mtu6_none⟩ := hview
  exact ⟨x_paths_initial, x_owed_nil, x_errors6_nil, x_sent4_nil, x_sent6_nil, x_sent6_frag_nil,
      x_reasm_nil, x_held_none, x_slots_pos, x_ring_pos, x_not_acquiring, x_any_ip_off,
      x_pmtu4_empty, x_link_mtu6_none⟩

/-- The facts of `State.Overdue` (RFC 1122 3.3.2, RFC 8200 4.5), by name. -/
structure State.OverdueFields (q : State) (t : Nat) (k : Key)
    (r : Reassembly) : Prop where
  mem : (k, r) ∈ q.reasm
  unfinished : (¬ ∃ n z, Finished r n z)
  past_deadline : r.deadline < t

/-- `State.Overdue`, read by name. -/
theorem State.Overdue.fields {q : State} {t : Nat}
    (hview : State.Overdue q t) :
    ∃ (k : Key) (r : Reassembly), State.OverdueFields q t k r := by
  obtain ⟨x_k, x_r, x_mem, x_unfinished, x_past_deadline⟩ := hview
  exact ⟨x_k, x_r, x_mem, x_unfinished, x_past_deadline⟩

/-- `State.Overdue`, from its named facts. -/
theorem State.OverdueFields.spec {q : State} {t : Nat} {k : Key} {r : Reassembly}
    (hview : State.OverdueFields q t k r) :
    State.Overdue q t := by
  obtain ⟨x_mem, x_unfinished, x_past_deadline⟩ := hview
  exact ⟨k, r, x_mem, x_unfinished, x_past_deadline⟩

/-- The facts of `HeldTooBig6` (RFC 8201 4), by name. -/
structure HeldTooBig6Fields (cfg : HostConfig) (r : Reassembly) (full : List UInt8)
    (mtu : BitVec 32) (q0 : List UInt8) (position : Nat) : Prop where
  not_abandoned : r.abandoned = false
  not_too_long : ¬ r.TooLong
  accepted : Accepted6 cfg full 58 position
  no_error : (∀ e, ¬ FictionetSpec.Ip.Icmp6HasError (addr6 (source6 full)) (addr6 (destination6 full))
               (slice full position (limit6 full - position)) e)
  too_big : FictionetSpec.Ip.icmp6Meaning (slice full position (limit6 full - position)) =
              some (.packetTooBig mtu q0)

/-- `HeldTooBig6`, read by name. -/
theorem HeldTooBig6.fields {cfg : HostConfig} {r : Reassembly} {full : List UInt8}
    {mtu : BitVec 32} {q0 : List UInt8}
    (hview : HeldTooBig6 cfg r full mtu q0) :
    ∃ (position : Nat), HeldTooBig6Fields cfg r full mtu q0 position := by
  obtain ⟨x_not_abandoned, x_not_too_long, x_position, x_accepted, x_no_error, x_too_big⟩ := hview
  exact ⟨x_position, x_not_abandoned, x_not_too_long, x_accepted, x_no_error, x_too_big⟩

/-- `HeldTooBig6`, from its named facts. -/
theorem HeldTooBig6Fields.spec {cfg : HostConfig} {r : Reassembly} {full : List UInt8}
    {mtu : BitVec 32} {q0 : List UInt8} {position : Nat}
    (hview : HeldTooBig6Fields cfg r full mtu q0 position) :
    HeldTooBig6 cfg r full mtu q0 := by
  obtain ⟨x_not_abandoned, x_not_too_long, x_accepted, x_no_error, x_too_big⟩ := hview
  exact ⟨x_not_abandoned, x_not_too_long, position, x_accepted, x_no_error, x_too_big⟩

end FictionetSpec.Ip.Host.Whole
