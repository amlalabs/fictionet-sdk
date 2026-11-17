module
public import AddressesRoutes
@[expose] public section

/-!
# Address withdrawal across layers

| Source | Requirement | Definition |
|---|---|---|
| RFC 2131 4.4.5 | At lease expiry the client MUST immediately stop any other network processing | `AddressChange.withdraw`, `diff`, `Current` |
| RFC 2131 4.4.5 | A client given a new address MUST NOT continue using the previous one | `diff`, `current_diff` |
| RFC 2131 4.4.6 | The client sends DHCPRELEASE when it no longer needs the address | the drain rule below |
| RFC 1122 3.2.1.3, 4.1.3.6 | The source of every sent datagram MUST be one of the host's own addresses | `Host4.configure`, `withdrawn_source_refused4` |

## INTERFACE

An address owner (a DHCP client, or static configuration) has a current
view: the addresses it lets the host use now. The view is a projection of
the owner's state, so it changes in the call that changes the state.
Each owner call reports `diff before after` with the call's result. The
report is not an entry in the owner's output queue; notices in that queue
are reports for users, and a delayed reader of them delays nothing.

Every consumer of the address keeps a list that is `Current` with the
owner's view: IP's own addresses (`Host4.own`), and each transport's
address list and bindings. A consumer applies a call's changes with
`applyAll` before it admits or transmits any later send, including sends
that are already queued under the host's control. `current_diff` says the
consumer's list is then the new view. A withdrawn address therefore fails
RFC 1122's own-source rule from that call on (`withdrawn_source_refused4`):
a queued datagram from it is refused at the transmission boundary, and a
later lookup sees only the remaining and newly assigned addresses.

A call that drains one owner output applies its changes after that output
has reached the transmission boundary. This is how DHCPRELEASE leaves from
the address it releases: the owner keeps the address in its view while the
RELEASE waits in its queue, and withdraws it in the drain that hands the
RELEASE on.

What each consumer does with its other state (bindings, per-datagram
state) when an address it uses is withdrawn is that consumer's own rule.
-/

namespace AddressesRoutes

/-- One change to the addresses the host may use. -/
inductive AddressChange (Address : Type) where
  | assign (address : Address)
  | withdraw (address : Address)
  deriving DecidableEq, Repr

namespace AddressChange

variable {Address : Type} [DecidableEq Address]

/-- A consumer's list after one change. -/
def apply : AddressChange Address → List Address → List Address
  | .assign a, v => if a ∈ v then v else v ++ [a]
  | .withdraw a, v => v.filter (fun b => b ≠ a)

/-- A consumer's list after a call's changes, in order. -/
def applyAll (cs : List (AddressChange Address)) (v : List Address) : List Address :=
  cs.foldl (fun v c => c.apply v) v

/-- The changes an owner reports for a call that took its view from `old`
to `new`: withdrawals first, then assignments. -/
def diff (old new : List Address) : List (AddressChange Address) :=
  (old.filter (fun b => b ∉ new)).map .withdraw ++ (new.filter (fun b => b ∉ old)).map .assign

/-- The consumer's list holds exactly the owner's view. -/
abbrev Current (consumer view : List Address) : Prop := ∀ b, b ∈ consumer ↔ b ∈ view

theorem mem_apply_assign {a b : Address} {v : List Address} :
    b ∈ (assign a).apply v ↔ b = a ∨ b ∈ v := by
  simp only [apply]
  split
  · constructor
    · exact Or.inr
    · rintro (rfl | h) <;> assumption
  · simp [or_comm]

theorem mem_apply_withdraw {a b : Address} {v : List Address} :
    b ∈ (withdraw a).apply v ↔ b ≠ a ∧ b ∈ v := by
  simp [apply, and_comm]

theorem mem_withdrawAll {ws : List Address} :
    ∀ {v : List Address} {b : Address},
      b ∈ applyAll (ws.map withdraw) v ↔ b ∈ v ∧ b ∉ ws := by
  induction ws with
  | nil => simp [applyAll]
  | cons w ws ih =>
    intro v b
    have step : b ∈ applyAll ((w :: ws).map withdraw) v ↔
        b ∈ applyAll (ws.map withdraw) ((withdraw w).apply v) := by
      simp [applyAll]
    rw [step, ih, mem_apply_withdraw]
    simp only [List.mem_cons, not_or]
    tauto

theorem mem_assignAll {xs : List Address} :
    ∀ {v : List Address} {b : Address},
      b ∈ applyAll (xs.map assign) v ↔ b ∈ v ∨ b ∈ xs := by
  induction xs with
  | nil => simp [applyAll]
  | cons a xs ih =>
    intro v b
    have step : b ∈ applyAll ((a :: xs).map assign) v ↔
        b ∈ applyAll (xs.map assign) ((assign a).apply v) := by
      simp [applyAll]
    rw [step, ih, mem_apply_assign]
    simp only [List.mem_cons]
    tauto

theorem mem_applyAll_diff {old new v : List Address} {b : Address} :
    b ∈ applyAll (diff old new) v ↔
      (b ∈ v ∧ ¬ (b ∈ old ∧ b ∉ new)) ∨ (b ∈ new ∧ b ∉ old) := by
  have split : applyAll (diff old new) v =
      applyAll ((new.filter (fun b => b ∉ old)).map assign)
        (applyAll ((old.filter (fun b => b ∉ new)).map withdraw) v) := by
    simp [applyAll, diff, List.foldl_append]
  rw [split, mem_assignAll, mem_withdrawAll]
  simp

/-- A consumer that held the old view and applies the reported changes
holds the new view. -/
theorem current_diff {consumer old new : List Address} (h : Current consumer old) :
    Current (applyAll (diff old new) consumer) new := by
  intro b
  rw [mem_applyAll_diff, h b]
  by_cases hold : b ∈ old <;> by_cases hnew : b ∈ new <;> simp [hold, hnew]

end AddressChange

open AddressChange

/-- IP's own IPv4 addresses after a call's changes. -/
def Host4.configure (host : Host4) (cs : List (AddressChange (BitVec 32))) : Host4 :=
  { host with own := applyAll cs host.own }

/-- RFC 1122 3.2.1.3, 4.1.3.6: an address outside the host's own list can
be a source only while initializing, and only in the this-network block.
So once withdrawn, an ordinary address is refused for every send. -/
theorem withdrawn_source_refused4 {host : Host4} {a : BitVec 32}
    (gone : a ∉ host.own) (ordinary : thisNetwork4 a = false)
    (initializing outside linkBroadcast : Bool) (destination : BitVec 32) :
    ¬ MaySend4 host initializing outside linkBroadcast a destination := by
  rintro ⟨(⟨own, _⟩ | ⟨_, net⟩), _⟩
  · exact gone (List.contains_iff_mem.mp own)
  · rw [ordinary] at net
    cases net

/-- IP's list follows the owner's view through a call's changes. -/
theorem configure_current {host : Host4} {old new : List (BitVec 32)}
    (h : Current host.own old) : Current (host.configure (diff old new)).own new :=
  current_diff h

end AddressesRoutes
