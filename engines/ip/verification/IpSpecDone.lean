import IpProgress
import IpReassemblyContracts4
import IpReassemblyContracts6
import IpReassemblyOrder6
import IpEchoEncoded4
import IpEchoActionEncoded4
import IpEchoRebuiltEncoded4
import IpErrorTrace4
import IpErrorTrace6

/-!
# The IP engine spec: the four "spec done" checks

1. Memory bound (`run_storage_bound`, `storage_pieces`, `run_state_bound`,
   `Interface.capacity_of_steps`): every list the engine keeps stays within
   `Config.stateBudget` for every sequence of inputs.
2. The engine spec refines the protocol spec. This is proved contract by
   contract, not as one theorem. Proved: host acceptance in both directions
   (`Interface.addressed4_iff`, `addressed6_iff`, `routeOpen4_iff`,
   `hostDelivery4_accept`, `hostDelivery4_discard`, `hostDelivery6`),
   Identification uniqueness (`Interface.Obligations.identification`), the
   ICMPv6 rate limit (`Interface.Obligations.rate_limited`), reassembly
   soundness (`Reassembly4.reassembly_sound`, `Reassembly6.finish_reassembly`),
   the ICMP actions and error origination (`IpIcmpResponder`), retained-set
   reassembly kernel contracts (`Reassembly4.batch_contract`,
   `timedBatch_contract`, `Reassembly6.Kernel.batch_contract`), encoded Echo
   replies (`received4_echo_encoded`, `received6_echo_encoded`), and error
   causes through every reachable implementation state
   (`Interface.Obligations.error_causes4`, `error_causes6`). Kernel contracts
   describe retained-set operations; they do not guarantee that a machine
   admits every fragment despite congestion or competing slot occupants.
   The IPv6 projection permits retained-set metadata selection;
   `Reassembly6.Kernel.Candidate.arrival_kernel` relates it to the actual
   arrival fold when the selected offset-zero metadata agrees. No arbitrary
   duplicate-set arrival-order equivalence is claimed.
3. Interface agreement with the link below and the transports above is not
   proved. The link, UDP and TCP engine specs each declare their own input
   types (`Packet4`, `Packet6`, `Datagram`, `Arrival`), and an IP `Frame` or
   `Delivery` becomes one of them only through that layer's decoder. The
   check needs boundary types the layers share.
4. No deadlock (`tick_admitted`, `arp_admitted`, `takeReceived_admitted`,
   `takeTransmitted_admitted`, `Interface.Obligations.no_deadlock`): in every
   state within the budget the clock can move to any later time, a queued
   output can be handed over, and an ARP input is taken. For an
   implementation this holds in every reachable state. Every IPv4, IPv6 and
   ARP packet input has a result, including arbitrary malformed octets.
-/

namespace IpSpec

/-! ## 1. Memory bound -/

/-- Any sequence of admitted steps: packets from the link, whatever their
octets, requests from above, ticks and drains, in any order. -/
inductive AdmittedRun (cfg : Config) (s : Machine) : Machine → Prop where
  | refl : AdmittedRun cfg s s
  | step {mid after : Machine} (message : Message) (first : AdmittedRun cfg s mid)
      (next : Admitted cfg mid message after) : AdmittedRun cfg s after

/-- The storage measure stays within the configured budget over every run,
for every input sequence. There is no assumption on the inputs. -/
theorem run_storage {cfg : Config} {s after : Machine} (run : AdmittedRun cfg s after)
    (bounded : s.storage ≤ cfg.stateBudget) : after.storage ≤ cfg.stateBudget := by
  induction run with
  | refl => exact bounded
  | step message _ next ih => exact next.storage ih

/-- From the engine's start. -/
theorem run_storage_bound {cfg : Config} {s after : Machine} (initial : Initial cfg s)
    (run : AdmittedRun cfg s after) : after.storage ≤ cfg.stateBudget := by
  apply run_storage run
  rw [Interface.initial_eq_start initial, Interface.start_storage]
  exact Nat.zero_le _

theorem storageList_length {α : Type} (size : α → Nat) (xs : List α) :
    xs.length ≤ storageList size xs := by
  induction xs with
  | nil => simp [storageList]
  | cons x rest ih =>
      simp only [storageList, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

theorem storageList_octets {α : Type} (size : α → Nat) (xs : List α) (x : α) (member : x ∈ xs) :
    size x < storageList size xs := by
  induction xs with
  | nil => cases member
  | cons y rest ih =>
      simp only [storageList, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp member with same | later
      · subst same; omega
      · have := ih later; omega

/-- The storage measure covers every piece of state the engine keeps that can
grow: each of its twelve lists is no longer than the measure. The remaining
fields are single numbers. -/
theorem storage_pieces (s : Machine) :
    s.slots.length ≤ s.storage ∧ s.received.length ≤ s.storage ∧
    s.delivered.length ≤ s.storage ∧ s.transmitted.length ≤ s.storage ∧
    s.controls.length ≤ s.storage ∧ s.errors.length ≤ s.storage ∧
    s.icmpTransmitted.length ≤ s.storage ∧ s.sent.length ≤ s.storage ∧
    s.recent.length ≤ s.storage ∧ s.pathMtu.length ≤ s.storage ∧
    s.routes.length ≤ s.storage ∧ s.failed.length ≤ s.storage := by
  have slots := storageList_length (fun e : Key × Reassembly => e.1.storage + e.2.storage) s.slots
  have received := storageList_length Output.storage s.received
  have delivered := storageList_length Delivery.storage s.delivered
  have transmitted :=
    storageList_length (fun f : Frame => f.nextHop.length + f.bytes.length) s.transmitted
  have controls := storageList_length Control.storage s.controls
  have errors := storageList_length (fun r : Report => r.invoking.length) s.errors
  have icmp := storageList_length IcmpOutgoing.storage s.icmpTransmitted
  have sent := storageList_length (fun p : SentPacket => p.bytes.length) s.sent
  have recent := storageList_length (fun e : Key × Nat => e.1.storage) s.recent
  have paths :=
    storageList_length (fun p : PathMtu => p.source.length + p.destination.length) s.pathMtu
  have routes :=
    storageList_length (fun r : Route => r.destination.length + r.gateway.length) s.routes
  have failed := storageList_length (fun e : Bool × List UInt8 => e.2.length) s.failed
  simp only [Machine.storage]
  omega

/-- The octets of every held item are inside the measure too: a frame waiting
for the link, a packet remembered for Path MTU validation, a queued output,
and every fragment of every reassembly. -/
theorem storage_octets (s : Machine) :
    (∀ f ∈ s.transmitted, f.bytes.length < s.storage) ∧
    (∀ p ∈ s.sent, p.bytes.length < s.storage) ∧
    (∀ o ∈ s.received, o.storage < s.storage) ∧
    (∀ e ∈ s.slots, ∀ f ∈ e.2.fragments, f.bytes.length < s.storage) := by
  refine ⟨fun f member => ?_, fun p member => ?_, fun o member => ?_, fun e member f held => ?_⟩
  · have := storageList_octets (fun f : Frame => f.nextHop.length + f.bytes.length)
      s.transmitted f member
    simp only [Machine.storage]; omega
  · have := storageList_octets (fun p : SentPacket => p.bytes.length) s.sent p member
    simp only [Machine.storage]; omega
  · have := storageList_octets Output.storage s.received o member
    simp only [Machine.storage]; omega
  · have slot := storageList_octets (fun e : Key × Reassembly => e.1.storage + e.2.storage)
      s.slots e member
    have piece := storageList_octets (fun f : Fragment => f.bytes.length) e.2.fragments f held
    have inside : storageList (fun f : Fragment => f.bytes.length) e.2.fragments ≤ e.2.storage :=
      Nat.le_add_right _ _
    simp only [Machine.storage]
    omega

/-- Check 1. From the engine's start, for every sequence of inputs, every
list the engine keeps and the octets of everything in it stay under the
configured budget. Trusted configuration is not counted. -/
theorem run_state_bound {cfg : Config} {s after : Machine} (initial : Initial cfg s)
    (run : AdmittedRun cfg s after) :
    after.slots.length ≤ cfg.stateBudget ∧ after.received.length ≤ cfg.stateBudget ∧
    after.delivered.length ≤ cfg.stateBudget ∧ after.transmitted.length ≤ cfg.stateBudget ∧
    after.controls.length ≤ cfg.stateBudget ∧ after.errors.length ≤ cfg.stateBudget ∧
    after.icmpTransmitted.length ≤ cfg.stateBudget ∧ after.sent.length ≤ cfg.stateBudget ∧
    after.recent.length ≤ cfg.stateBudget ∧ after.pathMtu.length ≤ cfg.stateBudget ∧
    after.routes.length ≤ cfg.stateBudget ∧ after.failed.length ≤ cfg.stateBudget ∧
    (∀ f ∈ after.transmitted, f.bytes.length < cfg.stateBudget) ∧
    (∀ p ∈ after.sent, p.bytes.length < cfg.stateBudget) ∧
    (∀ o ∈ after.received, o.storage < cfg.stateBudget) ∧
    (∀ e ∈ after.slots, ∀ f ∈ e.2.fragments, f.bytes.length < cfg.stateBudget) := by
  have total := run_storage_bound initial run
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩ := storage_pieces after
  obtain ⟨frames, sent, outputs, fragments⟩ := storage_octets after
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, fun x m => ?_, fun x m => ?_, fun x m => ?_,
    fun x m y n => ?_⟩
  · have := frames x m; omega
  · have := sent x m; omega
  · have := outputs x m; omega
  · have := fragments x m y n; omega

namespace Interface

/-- The bound for implementations follows from their steps alone: one that
starts in `Initial` and whose every step is `Admitted` stays within the
budget in every reachable state. So `Obligations.capacity` asks nothing
beyond `Obligations.initial` and `Obligations.step_sound`. -/
theorem capacity_of_steps {State : Type} (e : Engine State)
    (initial : ∀ cfg now s, cfg.Valid → e.new cfg now = some s → Initial cfg (e.view s))
    (sound : ∀ cfg s message after, e.Reachable cfg s → e.step s message = some after →
      Admitted cfg (e.view s) message (e.view after))
    (cfg : Config) (s : State) (reachable : e.Reachable cfg s) :
    (e.view s).storage ≤ cfg.stateBudget := by
  induction reachable with
  | initial now s valid created =>
      rw [initial_eq_start (initial cfg now s valid created), start_storage]
      exact Nat.zero_le _
  | step s after message before stepped ih =>
      exact (sound cfg s message after before stepped).storage ih

end Interface

/-! ## 4. No deadlock -/

/-- Time is never refused. In any state within the budget, a tick to any
later time is admitted: the ordinary tick when one of its results fits, and
otherwise the tick that moves the clock and releases what is due with no
output. Nothing is assumed about what the engine holds. -/
theorem tick_admitted (cfg : Config) (s : Machine) (now : Nat) (later : s.now ≤ now)
    (bounded : s.storage ≤ cfg.stateBudget) : ∃ after, Admitted cfg s (.tick now) after := by
  classical
  by_cases fits : ∃ after, IcmpDrain cfg (s.tick cfg now) after ∧
      after.storage ≤ cfg.stateBudget
  · obtain ⟨after, drain, room⟩ := fits
    exact ⟨after, .accept (.tick s after now later drain) room⟩
  · exact ⟨_, .accept (.tickFull s now later fits)
      (Nat.le_trans (expire_storage cfg s now) bounded)⟩

/-- Every ARP input is taken, whatever it holds and however full the engine. -/
theorem arp_admitted (cfg : Config) (s : Machine) (p : Arp) :
    ∃ after, Admitted cfg s (.arp p) after := by
  classical
  apply admitted_lower (message := .arp p) trivial
  by_cases valid : ValidArp p
  · exact ⟨_, .arp s p valid⟩
  · exact ⟨_, .arpBad s p valid⟩

/-- A queued output can always be handed to the layer above. -/
theorem takeReceived_admitted (cfg : Config) (s : Machine) (o : Output) (rest : List Output)
    (head : s.received = o :: rest) (bounded : s.storage ≤ cfg.stateBudget) :
    Admitted cfg s .takeReceived { s with received := rest } :=
  .accept (.receive s o rest head)
    (Nat.le_trans (Interface.storage_receive s o rest head) bounded)

/-- A queued frame can always be handed to the link. -/
theorem takeTransmitted_admitted (cfg : Config) (s : Machine) (f : Frame) (rest : List Frame)
    (head : s.transmitted = f :: rest) (bounded : s.storage ≤ cfg.stateBudget) :
    Admitted cfg s .takeTransmitted { s with transmitted := rest } :=
  .accept (.transmitted s f rest head)
    (Nat.le_trans (Interface.storage_transmit s f rest head) bounded)

namespace Interface

/-- Check 4. From every reachable state an implementation makes progress:
* a tick to any later time succeeds, so held state always reaches its expiry;
* a non-empty receive queue hands over its head;
* a non-empty link queue hands over its head;
* every ARP input is taken;
* every link input is taken, by the ordinary rule or by the congestion drop.
  Packet totality follows from receive and ICMP service totality and the
  private-queue invariant proved over reachable states. -/
theorem Obligations.no_deadlock {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) :
    (∀ now, (e.view s).now ≤ now → ∃ after, e.step s (.tick now) = some after) ∧
    ((e.view s).received ≠ [] → ∃ output after, e.receive s = some (output, after)) ∧
    ((e.view s).transmitted ≠ [] → ∃ frame after, e.transmit s = some (frame, after)) ∧
    (∀ p, ∃ after, e.input s (.arp p) = some after) ∧
    (∀ input, ∃ after, e.input s input = some after) := by
  refine ⟨fun now later => ?_, fun queued => ?_, fun queued => ?_, fun p => ?_,
    fun input => o.packet_input cfg r input⟩
  · exact o.step_progress cfg s (.tick now) r
      (tick_admitted cfg (e.view s) now later (o.capacity cfg s r))
  · have handed := o.receive cfg r
    cases queue : (e.view s).received with
    | nil => exact absurd queue queued
    | cons output rest =>
        simp only [queue] at handed
        obtain ⟨after, taken, _⟩ := handed
        exact ⟨output, after, taken⟩
  · have handed := o.transmit cfg r
    cases queue : (e.view s).transmitted with
    | nil => exact absurd queue queued
    | cons frame rest =>
        simp only [queue] at handed
        obtain ⟨after, taken, _⟩ := handed
        exact ⟨frame, after, taken⟩
  · exact (o.input cfg r (.arp p)).2 (arp_admitted cfg (e.view s) p)

end Interface

#print axioms run_state_bound
#print axioms Interface.capacity_of_steps
#print axioms tick_admitted
#print axioms Interface.Obligations.no_deadlock

end IpSpec
