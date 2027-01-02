import LinkLayer.Effect.Oldest
import LinkLayer.Effect.WhenElapsed
import LinkLayer.Effect.WhenReadyAt

/-! # `Link::ready_ns`, the one place proofs read it

`ready_ns` answers the place whose Neighbor Solicitation goes at `now`: of those that want one and were solicited last at
least a retransmission time ago, the one solicited longest ago. It answers the number of places for none, and when the link
has no IPv6 address to ask from.

`ready_ns_effect` states a run as `ReadyNsRun`; the scan is the search `Oldest` over the places read as `ReadyNsRow`. It is
the only proof that unfolds `Link.ready_ns` or names its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

/-- The solicitation of `n` goes at `now`. -/
def LinkLayerNdWire.nsReadyPred {M A N O N6 R6 D6 Ow OU : Type} (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
    match n.ns_spaced_from with
    | .Never => True
    | .At t => t.val + s.nd.retrans_ms.val ≤ now.val

namespace LinkEffect

open LinkLayerState LinkLayerNdWire

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
  (now : U64)

/-- The place `at_` is read: its solicitation goes at `now` and is ready since the answer, or does not go. -/
inductive ReadyNsRow (cache : Slice nd.Neighbour6) (at_ : Usize) : Option U64 → Prop
  | waits {n : nd.Neighbour6} (read : Slice.index_usize cache at_ = ok n) (waits : ¬ nsReadyPred s now n) :
      ReadyNsRow cache at_ none
  | asks {n : nd.Neighbour6} (read : Slice.index_usize cache at_ = ok n) (asks : nsReadyPred s now n) :
      ReadyNsRow cache at_ (some (whenReadyAt n.ns_spaced_from s.nd.retrans_ms))

/-- The effect relation of `Link::ready_ns`, one constructor per outcome. -/
inductive ReadyNsRun : Usize → Prop
  /-- No IPv6 address to ask from: none. -/
  | unassigned {count : Usize}
      (len : nd.Nd.cache_len mem s.nd = ok count)
      (unassigned : nd.Nd.assigned_source mem s.nd = ok 0#u128) :
      ReadyNsRun count
  /-- The places are searched for the one solicited longest ago. -/
  | scan {count r : Usize} {src : U128} {cache : Slice nd.Neighbour6}
      (len : nd.Nd.cache_len mem s.nd = ok count)
      (source : nd.Nd.assigned_source mem s.nd = ok src) (assigned : src ≠ 0#u128)
      (asRef : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache = ok cache)
      (oldest : Oldest (ReadyNsRow s now cache) count r) :
      ReadyNsRun r

/-- The loop of `ready_ns` over the fields of `s`. -/
private abbrev readyNsLoop (count : Usize) (cache : Slice nd.Neighbour6) (best : Usize × U64) (at_ : Usize) : Result Usize :=
  discovery.Link.ready_ns_loop mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len
    s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
    s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms
    s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces
    s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs
    s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices
    s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral now count cache best.1 best.2 at_

private theorem readyNsLoop_step (count : Usize) (cache : Slice nd.Neighbour6) (best : Usize × U64) (at_ at1 r : Usize)
    (below : at_.val < count.val) (inc : at_ + 1#usize = ok at1) :
    readyNsLoop mem s now count cache best at_ = ok r ↔
      ∃ o, ReadyNsRow s now cache at_ o ∧ readyNsLoop mem s now count cache (older count at_ o best) at1 = ok r := by
  have lt : at_ < count := below
  have body : ∀ {n}, Slice.index_usize cache at_ = ok n →
      (nsReadyPred s now n → readyNsLoop mem s now count cache best at_ =
        readyNsLoop mem s now count cache (older count at_ (some (whenReadyAt n.ns_spaced_from s.nd.retrans_ms)) best) at1) ∧
      (¬ nsReadyPred s now n →
        readyNsLoop mem s now count cache best at_ = readyNsLoop mem s now count cache best at1) := by
    intro n read
    rw [readyNsLoop, discovery.Link.ready_ns_loop.eq_1, ite_eq_left lt, read]
    simp only [Std.bind_ok, discovery.Link.ns_ready, discovery.Link.ns_ready_at, when_elapsed_spec, when_ready_at_eq, inc]
    unfold nsReadyPred older
    cases n.want_ns <;> cases n.ns_spaced_from <;> grind [Std.bind_ok]
  constructor
  · intro run
    have run' := run
    rw [readyNsLoop, discovery.Link.ready_ns_loop.eq_1, ite_eq_left lt] at run'
    obtain ⟨n, read, -⟩ := Library.bind_ok_inv run'
    by_cases asks : nsReadyPred s now n
    · exact ⟨_, .asks read asks, (body read).1 asks ▸ run⟩
    · exact ⟨_, .waits read asks, (body read).2 asks ▸ run⟩
  · rintro ⟨_, ⟨read, waits⟩ | ⟨read, asks⟩, rest⟩
    · exact ((body read).2 waits).trans rest
    · exact ((body read).1 asks).trans rest

theorem ready_ns_effect (r : Usize) : discovery.Link.ready_ns mem s now = ok r ↔ ReadyNsRun mem s now r := by
  have loop := fun count cache => oldest_iff (row := ReadyNsRow s now cache) (readyNsLoop mem s now count cache)
    (fun best at_ r past => by
      rw [readyNsLoop, discovery.Link.ready_ns_loop.eq_1, ite_eq_right (show ¬ at_ < count from past)]
      exact ⟨fun is => (Library.ok_inj is).symm, (congrArg ok ·.symm)⟩)
    (fun best at_ at1 r below inc _ => readyNsLoop_step mem s now count cache best at_ at1 r below inc) r
  unfold discovery.Link.ready_ns
  constructor
  · intro run
    obtain ⟨count, len, run⟩ := Library.bind_ok_inv run
    obtain ⟨src, source, run⟩ := Library.bind_ok_inv run
    by_cases unassigned : src = 0#u128
    · rw [ite_eq_left unassigned] at run
      cases Library.ok_inj run
      exact .unassigned len (unassigned ▸ source)
    · rw [ite_eq_right unassigned] at run
      obtain ⟨cache, asRef, run⟩ := Library.bind_ok_inv run
      exact .scan len source unassigned asRef ((loop count cache).mp run)
  · rintro (⟨len, unassigned⟩ | ⟨len, source, assigned, asRef, oldest⟩)
    · rw [len, Std.bind_ok, unassigned, Std.bind_ok, ite_eq_left rfl]
    · rw [len, Std.bind_ok, source, Std.bind_ok, ite_eq_right assigned, asRef, Std.bind_ok]
      exact (loop _ _).mpr oldest

end LinkEffect
