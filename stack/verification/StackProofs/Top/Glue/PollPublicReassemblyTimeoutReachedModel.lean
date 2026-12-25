import StackProofs.Top.Glue.PollPublicInterfaceSettersReassembly
import IpLayer.Effect.Identification4
import StackProofs.Effect.SetReassemblyTimeout

/-! # The reassembly timeout as a setting that moves

`Stack.set_reassembly_timeout` changes one number. What was timed before keeps its own times:
each reassembly slot holds its first fragment's clock, its timeout and its deadline, and each
counter of IPv4 Identifications the time from which those it gave have outlived their lifetime.

`IpTimed now before after` is what one call of IP at `now` may do to them. `ReassemblyTimeoutReached changes ip`
is what holds at a state reached by any calls, `changes` being every setting in order with the IP
clock it was made at. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `slot` still times the datagram that `old` did. -/
structure SameLifetime (old slot : reasm.Slot) : Prop where
  key : slot.key = old.key
  first : slot.first = old.first
  timeout : slot.timeout_ms = old.timeout_ms
  deadline : slot.deadline = old.deadline

/-- The timeout a new slot gets: the setting for IPv4, sixty seconds for IPv6 whatever is set. -/
def newSlotTimeout (setting : U64) : reasm.Version → U64
  | .V4 => setting
  | .V6 => v6.REASSEMBLY_MS

/-- `slot` was opened under `setting` at a clock from `earliest` to `latest`. Its deadline is the
sum, held at the largest clock. -/
structure OpenedLifetime (setting earliest latest : U64) (slot : reasm.Slot) : Prop where
  timeout : slot.timeout_ms = newSlotTimeout setting slot.key.version
  deadline : slot.deadline.val = min (slot.first.val + slot.timeout_ms.val) U64.max
  after : earliest.val ≤ slot.first.val
  before : slot.first.val ≤ latest.val

/-- When an Identification drawn at `drawn` under `setting` has outlived its lifetime: after 120
seconds or the setting, whichever is longer, held at the largest clock. -/
def ident4End (setting : U64) (drawn : Nat) : Nat := min (drawn + max setting.val 120000) U64.max

/-- A counter (its until time, its next Identification) goes from `old` to `new` under `setting`, at
clocks from `earliest` to `latest`. Its until time never goes back. It is as it was, or it was drawn
from: then its until time covers that draw's end, and is the old one or exactly that end. -/
structure CounterTimed (setting earliest latest : U64) (old new : Nat × Nat) : Prop where
  grows : old.1 ≤ new.1
  drawn : new = old ∨ ∃ at_, earliest.val ≤ at_ ∧ at_ ≤ latest.val ∧ ident4End setting at_ ≤ new.1 ∧
    (new.1 = old.1 ∨ new.1 = ident4End setting at_)

theorem CounterTimed.refl {setting earliest latest : U64} (c : Nat × Nat) :
    CounterTimed setting earliest latest c c := ⟨Nat.le_refl _, .inl rfl⟩

theorem CounterTimed.trans {setting first mid last : U64} {a b c : Nat × Nat}
    (ab : CounterTimed setting first mid a b) (bc : CounterTimed setting mid last b c)
    (early : first.val ≤ mid.val) (late : mid.val ≤ last.val) : CounterTimed setting first last a c := by
  refine ⟨ab.grows.trans bc.grows, ?_⟩
  have later := bc.grows
  rcases bc.drawn with rfl | ⟨t, after, before, covers, exactly⟩
  · rcases ab.drawn with rfl | ⟨u, after, before, covers, exactly⟩
    · exact .inl rfl
    · exact .inr ⟨u, after, before.trans late, covers, exactly⟩
  · rcases exactly with same | ends
    · rcases ab.drawn with rfl | ⟨u, after', before', covers', exactly'⟩
      · exact .inr ⟨t, early.trans after, before, covers, .inl same⟩
      · exact .inr ⟨u, after', before'.trans late, covers'.trans later, by rw [same]; exact exactly'⟩
    · exact .inr ⟨t, early.trans after, before, covers, .inr ends⟩

/-- What one call of IP does to what is timed. -/
structure IpTimedRun (before after : StackEffect.StackIp R MB) : Prop where
  setting : after.host.config.reassembly_timeout_ms = before.host.config.reassembly_timeout_ms
  clock : before.host.now.val ≤ after.host.now.val
  below : after.host.now.val < U64.max
  /-- A slot in use times what it did, or was opened in this call. -/
  slots : ∀ (i : Nat) (slot : reasm.Slot), after.reasm.slots.val[i]? = some slot → slot.phase ≠ .Free →
    (∃ old, before.reasm.slots.val[i]? = some old ∧ old.phase ≠ .Free ∧ SameLifetime old slot) ∨
      OpenedLifetime before.host.config.reassembly_timeout_ms before.host.now after.host.now slot
  /-- Every counter is as it was, or was drawn from in this call. -/
  counters : ∀ b, CounterTimed before.host.config.reassembly_timeout_ms before.host.now after.host.now
    (IpLayerId4.counters before.host.ident4 b) (IpLayerId4.counters after.host.ident4 b)

/-- A call of IP made at `now`, no earlier than IP's own clock, which stays no later than `now`.
The stack gives IP its own clock, and that one never goes back. -/
def IpTimed (now : U64) (before after : StackEffect.StackIp R MB) : Prop :=
  before.host.now.val ≤ now.val → now.val < U64.max →
    IpTimedRun before after ∧ after.host.now.val ≤ now.val

/-- One setting, and the IP clock it was made at. -/
structure ReassemblyTimeoutChange where
  at_ : U64
  ms : U64

/-- `change` was in force at `clock`: made no later, and the next one no sooner. -/
def InForceAt (changes : List ReassemblyTimeoutChange) (change : ReassemblyTimeoutChange)
    (clock : U64) : Prop :=
  ∃ earlier later, changes = earlier ++ change :: later ∧ change.at_.val ≤ clock.val ∧
    ∀ next ∈ later.head?, clock.val ≤ next.at_.val

/-- IP's timed state after the settings `changes`, the first being the constructor's. -/
structure ReassemblyTimeoutReached (changes : List ReassemblyTimeoutChange)
    (ip : StackEffect.StackIp R MB) : Prop where
  below : ip.host.now.val < U64.max
  current : ∃ earlier last, changes = earlier ++ [last] ∧
    ip.host.config.reassembly_timeout_ms = last.ms ∧ last.at_.val ≤ ip.host.now.val
  slots : ∀ (i : Nat) (slot : reasm.Slot), ip.reasm.slots.val[i]? = some slot → slot.phase ≠ .Free →
    slot.first.val ≤ ip.host.now.val ∧ ∃ change, InForceAt changes change slot.first ∧
      slot.timeout_ms = newSlotTimeout change.ms slot.key.version ∧
      slot.deadline.val = min (slot.first.val + slot.timeout_ms.val) U64.max
  /-- A counter was never drawn from, or its until time is the end of an Identification drawn from it
  no later than now, under the setting then in force. -/
  counters : ∀ b, IpLayerId4.counters ip.host.ident4 b = (0, 0) ∨
    ∃ at_ : U64, at_.val ≤ ip.host.now.val ∧ ∃ change, InForceAt changes change at_ ∧
      (IpLayerId4.counters ip.host.ident4 b).1 = ident4End change.ms at_.val

theorem IpTimedRun.refl {ip : StackEffect.StackIp R MB} (below : ip.host.now.val < U64.max) :
    IpTimedRun ip ip :=
  { setting := rfl, clock := Nat.le_refl _, below
    slots := fun _ slot read used => .inl ⟨slot, read, used, rfl, rfl, rfl, rfl⟩
    counters := fun _ => .refl _ }

theorem IpTimedRun.trans {a b c : StackEffect.StackIp R MB} (ab : IpTimedRun a b)
    (bc : IpTimedRun b c) : IpTimedRun a c := by
  refine ⟨bc.setting.trans ab.setting, ab.clock.trans bc.clock, bc.below, ?_, fun b => ?_⟩
  · intro i slot read used
    rcases bc.slots i slot read used with ⟨mid, midRead, midUsed, same⟩ | opened
    · rcases ab.slots i mid midRead midUsed with ⟨old, oldRead, oldUsed, was⟩ | opened
      · exact .inl ⟨old, oldRead, oldUsed, same.key.trans was.key, same.first.trans was.first,
          same.timeout.trans was.timeout, same.deadline.trans was.deadline⟩
      · refine .inr ⟨?_, ?_, ?_, ?_⟩
        · rw [same.timeout, same.key]; exact opened.timeout
        · rw [same.deadline, same.first, same.timeout]; exact opened.deadline
        · rw [same.first]; exact opened.after
        · rw [same.first]; exact opened.before.trans bc.clock
    · exact .inr ⟨by rw [← ab.setting]; exact opened.timeout, opened.deadline,
        ab.clock.trans opened.after, opened.before⟩
  · have next := bc.counters b
    rw [ab.setting] at next
    exact (ab.counters b).trans next ab.clock bc.clock

theorem IpTimed.refl {now : U64} (ip : StackEffect.StackIp R MB) : IpTimed now ip ip :=
  fun early below => ⟨.refl (by omega), early⟩

theorem IpTimed.trans {now : U64} {a b c : StackEffect.StackIp R MB} (first : IpTimed now a b)
    (next : IpTimed now b c) : IpTimed now a c := fun early below =>
  have ⟨ab, mid⟩ := first early below
  have ⟨bc, late⟩ := next mid below
  ⟨ab.trans bc, late⟩

theorem InForceAt.last {earlier : List ReassemblyTimeoutChange} {last : ReassemblyTimeoutChange}
    {clock : U64} (made : last.at_.val ≤ clock.val) : InForceAt (earlier ++ [last]) last clock :=
  ⟨earlier, [], rfl, made, by simp⟩

/-- A later setting leaves what was in force before it. -/
theorem InForceAt.snoc {changes : List ReassemblyTimeoutChange} {change next : ReassemblyTimeoutChange}
    {clock : U64} (held : InForceAt changes change clock) (later : clock.val ≤ next.at_.val) :
    InForceAt (changes ++ [next]) change clock := by
  obtain ⟨before, after, rfl, made, bound⟩ := held
  refine ⟨before, after ++ [next], by simp, made, ?_⟩
  cases after with
  | nil => simpa using later
  | cons head tail => simpa using bound

/-- Any call of IP keeps the reached state, with no new setting. -/
theorem ReassemblyTimeoutReached.step {changes : List ReassemblyTimeoutChange}
    {before_ after_ : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes before_)
    (run : IpTimedRun before_ after_) : ReassemblyTimeoutReached changes after_ := by
  obtain ⟨earlier, last, rfl, current, made⟩ := reached.current
  refine ⟨run.below, ⟨earlier, last, rfl, run.setting.trans current, made.trans run.clock⟩, ?_, fun b => ?_⟩
  · intro i slot read used
    rcases run.slots i slot read used with ⟨old, oldRead, oldUsed, same⟩ | opened
    · obtain ⟨before, change, force, timeout, deadline⟩ := reached.slots i old oldRead oldUsed
      rw [same.first, same.timeout, same.key, same.deadline]
      exact ⟨before.trans run.clock, change, force, timeout, deadline⟩
    · exact ⟨opened.before, last, .last (made.trans opened.after), current ▸ opened.timeout,
        opened.deadline⟩
  · have before := reached.counters b
    have moved := run.counters b
    rcases moved.drawn with same | ⟨t, after, late, covers, exactly⟩
    · rw [same]
      exact before.imp_right fun ⟨t, early, rest⟩ => ⟨t, early.trans run.clock, rest⟩
    · rcases exactly with same | ends
      · rcases before with unused | ⟨u, early, rest⟩
        · have none : (IpLayerId4.counters before_.host.ident4 b).1 = 0 := by rw [unused]
          have some : 0 < ident4End before_.host.config.reassembly_timeout_ms t := by
            unfold ident4End; scalar_tac
          omega
        · exact .inr ⟨u, early.trans run.clock, by rw [same]; exact rest⟩
      · obtain ⟨clock, value⟩ : ∃ clock : U64, clock.val = t := ⟨U64.ofNat t (by scalar_tac), by simp⟩
        subst value
        exact .inr ⟨clock, late, last, .last (made.trans after), by rw [ends, current]⟩

/-- `ip` with the IPv4 reassembly timeout `ms` and everything else kept. -/
abbrev withIpReassemblyTimeout (ip : StackEffect.StackIp R MB) (ms : U64) : StackEffect.StackIp R MB :=
  { ip with host := { ip.host with config := { ip.host.config with reassembly_timeout_ms := ms } } }

/-- The setter adds one setting, made at IP's clock. Every slot and every counter stays. -/
theorem ReassemblyTimeoutReached.set {changes : List ReassemblyTimeoutChange}
    {ip : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes ip) (ms : U64) :
    ReassemblyTimeoutReached (changes ++ [⟨ip.host.now, ms⟩]) (withIpReassemblyTimeout ip ms) where
  below := reached.below
  current := ⟨changes, _, rfl, rfl, Nat.le_refl _⟩
  slots := fun i slot read used =>
    have ⟨before, change, force, rest⟩ := reached.slots i slot read used
    ⟨before, change, force.snoc before, rest⟩
  counters := fun b => (reached.counters b).imp_right fun ⟨t, early, change, force, rest⟩ =>
    ⟨t, early, change, force.snoc early, rest⟩

/-- A new IP has no slot in use and no counter drawn from. -/
theorem reassemblyTimeoutReached_start {ip : StackEffect.StackIp R MB}
    (below : ip.host.now.val < U64.max)
    (slots : ∀ slot ∈ ip.reasm.slots.val, slot.phase = .Free)
    (counters : ∀ b, IpLayerId4.counters ip.host.ident4 b = (0, 0)) :
    ReassemblyTimeoutReached [⟨ip.host.now, ip.host.config.reassembly_timeout_ms⟩] ip where
  below := below
  current := ⟨[], _, rfl, rfl, Nat.le_refl _⟩
  slots := fun _ slot read used => absurd (slots slot (List.mem_of_getElem? read)) used
  counters := fun b => .inl (counters b)

/-- With the constructor's setting alone, every IPv4 slot has it: the fixed relation's reading. -/
theorem ReassemblyTimeoutReached.fixed {clock ms : U64} {ip : StackEffect.StackIp R MB}
    (reached : ReassemblyTimeoutReached [⟨clock, ms⟩] ip) :
    ip.host.config.reassembly_timeout_ms = ms ∧
      ∀ (i : Nat) (slot : reasm.Slot), ip.reasm.slots.val[i]? = some slot → slot.phase ≠ .Free →
        slot.timeout_ms = newSlotTimeout ms slot.key.version := by
  have single : ∀ {earlier later : List ReassemblyTimeoutChange} {change : ReassemblyTimeoutChange},
      [⟨clock, ms⟩] = earlier ++ change :: later → change.ms = ms := by
    intro earlier later change same
    cases earlier with
    | nil => cases same; rfl
    | cons _ tail => simp at same
  constructor
  · obtain ⟨_, _, same, current, _⟩ := reached.current
    exact current.trans (single same)
  · intro i slot read used
    obtain ⟨_, change, ⟨_, _, same, _⟩, timeout, _⟩ := reached.slots i slot read used
    rw [timeout, single same]

/-- An IPv6 slot has sixty seconds, whatever was set. -/
theorem ReassemblyTimeoutReached.v6_slot {changes : List ReassemblyTimeoutChange}
    {ip : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes ip) {i : Nat}
    {slot : reasm.Slot} (read : ip.reasm.slots.val[i]? = some slot) (used : slot.phase ≠ .Free)
    (version : slot.key.version = .V6) : slot.timeout_ms = 60000#u64 := by
  obtain ⟨_, _, _, timeout, _⟩ := reached.slots i slot read used
  rw [timeout, version]
  exact reassembly_v6_constant

/-- The stack's setter call: an accepted timeout adds the duration's whole milliseconds as a
setting made at IP's clock; a refused one adds none. -/
theorem stack_set_reassembly_timeout_reached {changes : List ReassemblyTimeoutChange}
    {before after : Stack R MB} {timeout : time.Duration} {answer : Bool}
    (ran : Stack.set_reassembly_timeout before timeout = ok (answer, after))
    (reached : ReassemblyTimeoutReached changes before.ip) :
    ReassemblyTimeoutReached
      (changes ++ if answer then [⟨before.ip.host.now, StackEffect.millis timeout⟩] else []) after.ip := by
  rcases StackEffect.set_reassembly_timeout_cases ran with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · exact reached.set (StackEffect.millis timeout)
  · simpa using reached

end StackGlue.Poll
