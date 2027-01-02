import UdpLayer.Top.RowsMade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun

/-! # The run when sockets without a name get other queues

One event for each socket more, and one for each that got other queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The socket stays, or it was bound to nothing and still is, with queues of any size that a socket can have. -/
def SocketReused (old new : Udp.Host.SocketMemory) : Prop :=
  old = new ∨ old.port = none ∧ new.port = none ∧ Udp.Host.HoldsLeast new.toQueueSize

/-- `run` makes places and gives sockets other queues, and `items` are the calls that ask for the queues, and their
answers. `tells` holds of the place and the octets of each. -/
structure UdpRefits (tells : Nat → Nat → Prop) (run : List RetainedUdpEvent) (items : List UdpPullHistoryItem) : Prop where
  run : ∀ e ∈ run, e = .configured .grow ∨ ∃ slot size, e = .configured (.refit slot size true)
  items : ∀ item ∈ items, (∃ slot size, tells slot size.octets ∧ item = .above (.call (.inr (.refit slot size)))) ∨
    item = .up (.answer (.inr (.refitted true)))

theorem UdpRefits.imp {tells tells' : Nat → Nat → Prop} {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (refits : UdpRefits tells run items) (weaker : ∀ slot octets, tells slot octets → tells' slot octets) :
    UdpRefits tells' run items where
  run := refits.run
  items item here := (refits.items item here).imp_left fun ⟨slot, size, told, is⟩ => ⟨slot, size, weaker _ _ told, is⟩

/-- No port is told of. -/
theorem UdpRefits.projects {tells : Nat → Nat → Prop} {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (refits : UdpRefits tells run items) :
    projectUdpHistory items = [] :=
  List.filterMap_eq_nil_iff.mpr fun item here => by
    obtain ⟨_, _, _, rfl⟩ | rfl := refits.items item here <;> rfl

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
variable {q : RunWithConfig}

private theorem withSockets_self (q : RunWithConfig) : q.withSockets q.res.udp.sockets = q := rfl

private theorem withSockets_twice (q : RunWithConfig) (one two : Udp.Host.Sockets) :
    (q.withSockets one).withSockets two = q.withSockets two := rfl

/-- New sockets, one after the other. -/
private theorem PublicSourceRunKept.grown (old : PublicSourceRunKept c₀ facts₀ l h q) (more : Nat) :
    PublicSourceRunKept c₀ facts₀ (l ++ .replicate more (.configured .grow)) h
      (q.withSockets (q.res.udp.sockets ++ .replicate more { datagrams := 0, octets := 0 })) := by
  induction more with
  | zero => simpa [withSockets_self] using old
  | succ more before =>
    have ran := Rfc.Runs.snoc before.run (show RetainedUdpEvent.step facts₀ c₀ _ (.configured .grow) _ from rfl)
    refine ⟨?_, ?_⟩
    · simpa [List.replicate_succ', RunWithConfig.withSockets, Udp.Host.Sockets.grow] using ran
    · simpa [List.replicate_succ'] using
        publicUdpReading_append_layer (step := []) before.kept ⟨_, ran⟩ rfl rfl .nil .nil

/-- The socket at `slot` has `octets` now, and was another. -/
def SocketRefitted (old new : Udp.Host.Sockets) (slot octets : Nat) : Prop :=
  (∃ size : Udp.Host.QueueSize, size.octets = octets ∧ new[slot]? = some { toQueueSize := size }) ∧ old[slot]? ≠ new[slot]?

/-- Each socket after `done` gets its queues in turn. -/
private theorem PublicSourceRunKept.refits {rest new : List Udp.Host.SocketMemory} (each : List.Forall₂ SocketReused rest new) :
    ∀ {l h q} (done : List Udp.Host.SocketMemory), PublicSourceRunKept c₀ facts₀ l h q →
      q.res.udp.sockets = done ++ rest → ∃ run items, rowsMade run = 0 ∧ UdpRefits (SocketRefitted q.res.udp.sockets (done ++ new)) run items ∧
        PublicSourceRunKept c₀ facts₀ (l ++ run) (h ++ items.map PublicUdpHistoryItem.layerEvent)
          (q.withSockets (done ++ new)) := by
  induction each with
  | nil =>
    intro l h q done old sockets
    refine ⟨[], [], rfl, ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩, ?_⟩
    rw [← sockets, withSockets_self]
    simpa using old
  | @cons a b rest new one each ih =>
    intro l h q done old sockets
    by_cases same_ : a = b
    · subst same_
      simpa using ih (done ++ [a]) old (by simpa using sockets)
    · obtain ⟨unbound, still, least⟩ := one.resolve_left same_
      have refit : (q.res.udp.sockets.refit done.length b.toQueueSize) = done ++ b :: rest := by
        obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
        cases unbound; cases still
        simp [sockets, Udp.Host.Sockets.refit, List.modify_eq_take_drop]
      have ran := Rfc.Runs.snoc old.run (show RetainedUdpEvent.step facts₀ c₀ q
        (.configured (.refit done.length b.toQueueSize true)) (q.withSockets (done ++ b :: rest)) from
          ⟨_, refit ▸ .done ⟨a, by simp [sockets], unbound⟩ least, rfl⟩)
      have kept := publicUdpReading_append_layer (step := [.above (.call (.inr (.refit done.length b.toQueueSize))),
        .up (.answer (.inr (.refitted true)))]) old.kept ⟨_, ran⟩ rfl rfl (.cons rfl .nil) .nil
      obtain ⟨run, items, made, refits, now⟩ := ih (done ++ [b]) ⟨ran, kept⟩ (by simp [RunWithConfig.withSockets])
      refine ⟨.configured (.refit done.length b.toQueueSize true) :: run, _ :: _ :: items, by simpa [rowsMade] using made, ⟨?_, ?_⟩,
        by simpa [withSockets_twice] using now⟩
      · rintro e (_ | ⟨_, here⟩)
        exacts [.inr ⟨_, _, rfl⟩, refits.run e here]
      · rintro item (_ | ⟨_, _ | ⟨_, here⟩⟩)
        · refine .inl ⟨_, _, ⟨?_, ?_⟩, rfl⟩
          · obtain ⟨_, _⟩ := b
            cases still
            simp
          · simpa [sockets] using same_
        · exact .inr rfl
        · refine (refits.items item here).imp_left fun ⟨slot, size, ⟨has, was⟩, is⟩ => ?_
          simp only [RunWithConfig.withSockets, List.append_assoc, List.cons_append, List.nil_append] at has was
          refine ⟨slot, size, ⟨has, fun is => was ?_⟩, is⟩
          rw [← is, sockets]
          by_cases at_ : done.length = slot
          · subst at_
            simp [sockets] at is
            exact absurd is same_
          · rw [show done ++ b :: rest = (done ++ a :: rest).set done.length b by simp, List.getElem?_set_ne at_]

/-- **The run after sockets without a name were reused, and some made.** -/
theorem PublicSourceRunKept.reused (old : PublicSourceRunKept c₀ facts₀ l h q) {more : Nat} {new : Udp.Host.Sockets}
    (each : List.Forall₂ SocketReused (q.res.udp.sockets ++ .replicate more { datagrams := 0, octets := 0 }) new) :
    ∃ run items, rowsMade run = more ∧
      UdpRefits (SocketRefitted (q.res.udp.sockets ++ .replicate more { datagrams := 0, octets := 0 }) new) run items ∧
      PublicSourceRunKept c₀ facts₀ (l ++ run) (h ++ items.map PublicUdpHistoryItem.layerEvent) (q.withSockets new) := by
  obtain ⟨run, items, made, refits, now⟩ := PublicSourceRunKept.refits each [] (old.grown more) rfl
  refine ⟨_ ++ run, items, ?_, ⟨fun e here => ?_, refits.items⟩, by simpa [withSockets_twice] using now⟩
  · rw [rowsMade_append, made]
    simp [rowsMade, List.countP_replicate]
  · exact (List.mem_append.mp here).elim (fun new => .inl (List.eq_of_mem_replicate new)) (refits.run e)

end StackGlue.Poll
