import StackProofs.Top.Glue.PollPublicInterfaceSettersReassembly
import IpLayer.Effect.Identification4

/-! # The reassembly timeout as a setting that moves

`Stack.set_reassembly_timeout_ms` changes one number. What was timed before keeps its own times:
each reassembly slot holds its first fragment's clock, its timeout and its deadline, and each row
of the IPv4 identification table its last clock and its hold.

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

/-- When an identification row is free again, as the native code adds it. -/
def ident4End (row : id4.Entry) : Nat := min (row.last_at.val + row.hold_for.val) U64.max

/-- `row` was written under `setting` at a clock from `earliest` to `latest`. The hold is at least
120 seconds and at least the setting. -/
structure ReservedLifetime (setting earliest latest : U64) (row : id4.Entry) : Prop where
  hold : max setting.val 120000 ≤ row.hold_for.val
  after : earliest.val ≤ row.last_at.val
  before : row.last_at.val ≤ latest.val

/-- What one call of IP does to what is timed. -/
structure IpTimedRun (before after : StackEffect.StackIp R MB) : Prop where
  setting : after.host.config.reassembly_timeout_ms = before.host.config.reassembly_timeout_ms
  clock : before.host.now.val ≤ after.host.now.val
  below : after.host.now.val < U64.max
  /-- A slot in use times what it did, or was opened in this call. -/
  slots : ∀ (i : Nat) (slot : reasm.Slot), after.reasm.slots.val[i]? = some slot → slot.phase ≠ .Free →
    (∃ old, before.reasm.slots.val[i]? = some old ∧ old.phase ≠ .Free ∧ SameLifetime old slot) ∨
      OpenedLifetime before.host.config.reassembly_timeout_ms before.host.now after.host.now slot
  /-- A row in use is as it was, or was written in this call. -/
  rows : ∀ (i : Nat) (row : id4.Entry), after.host.ident4.entries.val[i]? = some row → row.issued.val ≠ 0 →
    before.host.ident4.entries.val[i]? = some row ∨
      ReservedLifetime before.host.config.reassembly_timeout_ms before.host.now after.host.now row
  /-- A row in use goes to another tuple only after its end, and its end never comes sooner. -/
  holds : ∀ (i : Nat) (row : id4.Entry), before.host.ident4.entries.val[i]? = some row → row.issued.val ≠ 0 →
    ∃ next, after.host.ident4.entries.val[i]? = some next ∧ next.issued.val ≠ 0 ∧
      (ident4End row ≤ after.host.now.val ∨
        IpLayerId4.key next.tuple = IpLayerId4.key row.tuple ∧ ident4End row ≤ ident4End next)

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
  rows : ∀ (i : Nat) (row : id4.Entry), ip.host.ident4.entries.val[i]? = some row → row.issued.val ≠ 0 →
    row.last_at.val ≤ ip.host.now.val ∧ ∃ change, InForceAt changes change row.last_at ∧
      max change.ms.val 120000 ≤ row.hold_for.val

theorem IpTimedRun.refl {ip : StackEffect.StackIp R MB} (below : ip.host.now.val < U64.max) :
    IpTimedRun ip ip :=
  { setting := rfl, clock := Nat.le_refl _, below
    slots := fun _ slot read used => .inl ⟨slot, read, used, rfl, rfl, rfl, rfl⟩
    rows := fun _ _ read _ => .inl read
    holds := fun _ row read used => ⟨row, read, used, .inr ⟨rfl, Nat.le_refl _⟩⟩ }

theorem IpTimedRun.trans {a b c : StackEffect.StackIp R MB} (ab : IpTimedRun a b)
    (bc : IpTimedRun b c) : IpTimedRun a c := by
  refine ⟨bc.setting.trans ab.setting, ab.clock.trans bc.clock, bc.below, ?_, ?_, ?_⟩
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
  · intro i row read used
    rcases bc.rows i row read used with kept | wrote
    · rcases ab.rows i row kept used with kept | wrote
      · exact .inl kept
      · exact .inr ⟨wrote.hold, wrote.after, wrote.before.trans bc.clock⟩
    · exact .inr ⟨by rw [← ab.setting]; exact wrote.hold, ab.clock.trans wrote.after, wrote.before⟩
  · intro i row read used
    obtain ⟨mid, midRead, midUsed, kept⟩ := ab.holds i row read used
    obtain ⟨last, lastRead, lastUsed, keeps⟩ := bc.holds i mid midRead midUsed
    refine ⟨last, lastRead, lastUsed, ?_⟩
    have clock := bc.clock
    rcases kept with ended | ⟨sameKey, later⟩
    · exact .inl (by omega)
    · rcases keeps with ended | ⟨nextKey, nextLater⟩
      · exact .inl (by omega)
      · exact .inr ⟨nextKey.trans sameKey, by omega⟩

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
    {before after : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes before)
    (run : IpTimedRun before after) : ReassemblyTimeoutReached changes after := by
  obtain ⟨earlier, last, rfl, current, made⟩ := reached.current
  refine ⟨run.below, ⟨earlier, last, rfl, run.setting.trans current, made.trans run.clock⟩, ?_, ?_⟩
  · intro i slot read used
    rcases run.slots i slot read used with ⟨old, oldRead, oldUsed, same⟩ | opened
    · obtain ⟨before, change, force, timeout, deadline⟩ := reached.slots i old oldRead oldUsed
      rw [same.first, same.timeout, same.key, same.deadline]
      exact ⟨before.trans run.clock, change, force, timeout, deadline⟩
    · exact ⟨opened.before, last, .last (made.trans opened.after), current ▸ opened.timeout,
        opened.deadline⟩
  · intro i row read used
    rcases run.rows i row read used with kept | wrote
    · obtain ⟨before, rest⟩ := reached.rows i row kept used
      exact ⟨before.trans run.clock, rest⟩
    · exact ⟨wrote.before, last, .last (made.trans wrote.after), current ▸ wrote.hold⟩

/-- `ip` with the IPv4 reassembly timeout `ms` and everything else kept. -/
abbrev withIpReassemblyTimeout (ip : StackEffect.StackIp R MB) (ms : U64) : StackEffect.StackIp R MB :=
  { ip with host := { ip.host with config := { ip.host.config with reassembly_timeout_ms := ms } } }

/-- The setter adds one setting, made at IP's clock. Every slot and every row stays. -/
theorem ReassemblyTimeoutReached.set {changes : List ReassemblyTimeoutChange}
    {ip : StackEffect.StackIp R MB} (reached : ReassemblyTimeoutReached changes ip) (ms : U64) :
    ReassemblyTimeoutReached (changes ++ [⟨ip.host.now, ms⟩]) (withIpReassemblyTimeout ip ms) where
  below := reached.below
  current := ⟨changes, _, rfl, rfl, Nat.le_refl _⟩
  slots := fun i slot read used =>
    have ⟨before, change, force, rest⟩ := reached.slots i slot read used
    ⟨before, change, force.snoc before, rest⟩
  rows := fun i row read used =>
    have ⟨before, change, force, rest⟩ := reached.rows i row read used
    ⟨before, change, force.snoc before, rest⟩

/-- A new IP has no slot and no row in use. -/
theorem reassemblyTimeoutReached_start {ip : StackEffect.StackIp R MB}
    (below : ip.host.now.val < U64.max)
    (slots : ∀ slot ∈ ip.reasm.slots.val, slot.phase = .Free)
    (rows : ∀ row ∈ ip.host.ident4.entries.val, row.issued.val = 0) :
    ReassemblyTimeoutReached [⟨ip.host.now, ip.host.config.reassembly_timeout_ms⟩] ip where
  below := below
  current := ⟨[], _, rfl, rfl, Nat.le_refl _⟩
  slots := fun _ slot read used => absurd (slots slot (List.mem_of_getElem? read)) used
  rows := fun _ row read used => absurd (rows row (List.mem_of_getElem? read)) used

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

/-- The stack's own setter call. -/
theorem stack_set_reassembly_timeout_reached {changes : List ReassemblyTimeoutChange}
    {before after : Stack R MB} {ms : U64}
    (ran : Stack.set_reassembly_timeout_ms before ms = ok after)
    (reached : ReassemblyTimeoutReached changes before.ip) :
    ReassemblyTimeoutReached (changes ++ [⟨before.ip.host.now, ms⟩]) after.ip := by
  cases Library.ok_inj ran
  exact reached.set ms

/-- The public setter: it returns, and the setting it adds is the duration's whole milliseconds. -/
theorem interface_set_reassembly_timeout_reached {changes : List ReassemblyTimeoutChange}
    (i : iface.InterfaceOf R MB) (timeout : time.Duration)
    (reached : ReassemblyTimeoutReached changes i.stack.ip) :
    ∃ ms : U64, ms.val = timeout.micros.val / 1000 ∧
      (do let ms ← time.Duration.total_millis timeout
          let (stack, back) ← iface.InterfaceOf.stack_mut i
          let stack' ← Stack.set_reassembly_timeout_ms stack ms
          ok (back stack')) = ok (withReassemblyTimeout i ms) ∧
      ReassemblyTimeoutReached (changes ++ [⟨i.stack.ip.host.now, ms⟩])
        (withReassemblyTimeout i ms).stack.ip := by
  obtain ⟨ms, value, ran⟩ := interface_set_reassembly_timeout i timeout
  exact ⟨ms, value, ran, reached.set ms⟩

end StackGlue.Poll
