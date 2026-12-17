import StackProofs.Top.Glue.PollEntryIpEvolvedState
import IpLayer.Inv.Reasm
import IpLayer.Effect.Identification4

/-! The reassembly timeouts a host goes by: the one set now, the greatest set so far, and
the one of each reassembly that is open. With no setter call all three are the configured
one (`IpTimes.steady`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

structure IpTimes where
  /-- The timeout set now, for the next reassembly. -/
  stored : U64
  /-- The greatest set so far. -/
  greatest : U64
  /-- How long the reassembly of a key that began at a clock may stay open. -/
  life : Key → Nat → Nat

/-- The times of a host whose timeout was never set. -/
def IpTimes.steady (c : Config) : IpTimes :=
  ⟨c.reassembly_timeout_ms, c.reassembly_timeout_ms, fun k _ => evolvedTimeout c k⟩

/-- The times of a state of the RFC model. -/
def IpEvolvedState.times (st : IpEvolvedState) : IpTimes :=
  ⟨st.timeout4, st.greatestTimeout4, st.lifetime⟩

/-- The settings name the smallest timeout set so far, where zero counts as one: the one set
now is at least that, and at most the greatest. -/
structure IpTimes.Within (times : IpTimes) (c : Config) : Prop where
  least : c.reassembly_timeout_ms.val ≤ max 1 times.stored.val
  greatest : times.stored.val ≤ times.greatest.val
  /-- An IPv6 reassembly has its sixty seconds (RFC 8200 4.5), whatever is set. -/
  life6 : ∀ src dst id first, times.life (.v6 src dst id) first = 60000

theorem IpTimes.within_steady (c : Config) : (IpTimes.steady c).Within c :=
  ⟨le_max_right _ _, le_refl _, fun _ _ _ _ => rfl⟩

/-- The longest time an IPv4 identification is held, and so the longest a send waits for one. -/
def IpTimes.longestHold (times : IpTimes) : Nat := max 120000 (max 1 times.greatest.val)

section Slots

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A table of reassemblies that is right for one reading of the lifetimes is right for every
reading that gives the open ones the same, and for every host with the same IPv4 addresses. -/
theorem reasmInv_of_life {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg cfg' : HostConfig}
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    {life life' : Key → Nat} (inv : ReasmInv (life := life) mem cfg table qr)
    (same : ∀ k r, (k, r) ∈ qr → life' k = life k) (destined : destined4 cfg' = destined4 cfg) :
    ReasmInv (life := life') mem cfg' table qr where
  wf := inv.wf
  pairwise := inv.pairwise
  matchSlices := fun ss bs slots octets => by
    obtain ⟨wake, left, right⟩ := inv.matchSlices ss bs slots octets
    have change {i : Nat} {sl : reasm.Slot} {k : Key} {r : Reassembly} (inside : (k, r) ∈ qr)
        (is : SlotMatches (life := life) cfg table.data_max.val bs i sl k r) :
        SlotMatches (life := life') cfg' table.data_max.val bs i sl k r :=
      { is with
        gathering := fun open_ => by rw [destined]; exact is.gathering open_
        deadlineEq := by rw [same k r inside]; exact is.deadlineEq
        timeoutEq := by rw [same k r inside]; exact is.timeoutEq }
    refine ⟨wake, fun i below inBounds active => ?_, fun k r inside => ?_⟩
    · obtain ⟨r, inside, is⟩ := left i below inBounds active
      exact ⟨r, inside, change inside is⟩
    · obtain ⟨i, slot⟩ := right k r inside
      exact ⟨i, slot.lt_count, slot.lt_len, slot.active, change inside slot.slot_matches⟩

/-- The native slots are the open reassemblies, each with its own lifetime. -/
def IpTimes.Slots (times : IpTimes) (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qr : List (Key × Reassembly)) : Prop :=
  ∃ (cfg : HostConfig) (life : Key → Nat),
    (∀ k r, (k, r) ∈ qr → life k = times.life k r.first) ∧ ReasmInv (life := life) mem cfg table qr

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}

/-- With no setter call it is the table under the configured timeouts. -/
theorem IpTimes.slots_steady {c : Config} : (IpTimes.steady c).Slots mem table qr ↔
    ∃ cfg : HostConfig, (∀ k, FictionetSpec.Ip.Host.timeout cfg k = evolvedTimeout c k) ∧
      ReasmInv mem cfg table qr := by
  constructor
  · rintro ⟨cfg, life, same, inv⟩
    let cfg' : HostConfig := { cfg with timeout4 := max 1 c.reassembly_timeout_ms.val }
    have timeouts (k : Key) : FictionetSpec.Ip.Host.timeout cfg' k = evolvedTimeout c k := by
      cases k <;> rfl
    refine ⟨cfg', timeouts, ?_⟩
    exact reasmInv_of_life inv (fun k r inside => by rw [timeouts, same k r inside]; rfl) rfl
  · rintro ⟨cfg, same, inv⟩
    exact ⟨cfg, FictionetSpec.Ip.Host.timeout cfg, fun k _ _ => same k, inv⟩

theorem IpTimes.Slots.steady {c : Config} {cfg : HostConfig}
    (timeouts : ∀ k, FictionetSpec.Ip.Host.timeout cfg k = evolvedTimeout c k) (inv : ReasmInv mem cfg table qr) :
    (IpTimes.steady c).Slots mem table qr := IpTimes.slots_steady.mpr ⟨cfg, timeouts, inv⟩

/-- A reading of the lifetimes by key that fits the open reassemblies, and gives every IPv6
key its sixty seconds. -/
structure IpTimes.Reads (times : IpTimes) (life : Key → Nat) (qr : List (Key × Reassembly)) : Prop where
  own : ∀ k r, (k, r) ∈ qr → life k = times.life k r.first
  six : ∀ src dst id, life (.v6 src dst id) = 60000

theorem IpTimes.Reads.timeout6 {times : IpTimes} {life : Key → Nat} (h : times.Reads life qr) {k : Key}
    (v6 : ∃ src dst id, k = .v6 src dst id) (cfg : HostConfig) :
    life k = FictionetSpec.Ip.Host.timeout cfg k := by
  obtain ⟨src, dst, id, rfl⟩ := v6; exact h.six src dst id

theorem IpTimes.Reads.filter {times : IpTimes} {life : Key → Nat} (h : times.Reads life qr)
    (keep : Key × Reassembly → Bool) : times.Reads life (qr.filter keep) :=
  ⟨fun k r inside => h.own k r (List.mem_filter.mp inside).1, h.six⟩

/-- An IPv6 reassembly more fits too. -/
theorem IpTimes.Reads.join {times : IpTimes} {c : Config} {life : Key → Nat} (h : times.Reads life qr)
    (within : times.Within c) {k : Key} (v6 : ∃ src dst id, k = .v6 src dst id) (r : Reassembly) :
    times.Reads life (qr ++ [(k, r)]) := by
  refine ⟨fun k' r' inside => ?_, h.six⟩
  rcases List.mem_append.mp inside with before | last
  · exact h.own k' r' before
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
    obtain ⟨src, dst, id, rfl⟩ := v6
    exact (h.six src dst id).trans (within.life6 src dst id _).symm

theorem IpTimes.Slots.reads {times : IpTimes} {c : Config} (slots : times.Slots mem table qr)
    (within : times.Within c) :
    ∃ (cfg : HostConfig) (life : Key → Nat), times.Reads life qr ∧ ReasmInv (life := life) mem cfg table qr := by
  obtain ⟨cfg, life, own, inv⟩ := slots
  refine ⟨cfg, fun k => match k with | .v4 src dst proto id => life (.v4 src dst proto id) | .v6 .. => 60000,
    ⟨fun k r inside => ?_, fun _ _ _ => rfl⟩, reasmInv_of_life inv (fun k r inside => ?_) rfl⟩
  · cases k with
    | v4 => exact own _ r inside
    | v6 src dst id => exact (within.life6 src dst id r.first).symm
  · cases k with
    | v4 => rfl
    | v6 src dst id => exact ((own _ r inside).trans (within.life6 src dst id r.first)).symm

end Slots

#print axioms reasmInv_of_life
#print axioms IpTimes.slots_steady

end StackGlue.Poll
