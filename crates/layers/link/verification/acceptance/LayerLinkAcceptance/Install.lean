import LayerLinkAcceptance.Calls
import LayerLinkAcceptance.Start

/-! # What an IPv6 address coming or going does to the link's rows

`InstallRule calls`: in every state the stack's calls reach, `request` returns and leaves the rows
`After` names. The theorem to prove is `InstallRule (shipped m)` for every memory `m`.

* IPv6 runs only on a link that carries 1280 octets (RFC 8200 section 5).
* `::` is assigned to no node (RFC 4291 section 2.5.2), `::1` to no interface but the loopback one
  (2.5.3), and a multicast address (2.7) is no interface's own.
* An address is tested before it is assigned (RFC 4862 section 5.4). On a link with no Neighbor Discovery
  there is no test.
* An address already held and not named keeps its row as it is: its test is not started over.
* The link has a fixed number of rows; with none left the address is not taken (`Memory`, the host's
  limit). It hands the address no lifetime (stateless autoconfiguration is outside the claim). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkCalls
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkInstall

variable {m : LinkMemory}

/-- The link's IPv6 addresses. -/
def rows (s : m.State) : List nd.Own := s.nd.own.val.take s.nd.own_len.val

/-- The rows but the one of `address`. -/
def without (address : U128) (held : List nd.Own) : List nd.Own :=
  held.filter fun row => decide (row.address ≠ address)

/-- An interface of the link `s` can have `address`. -/
def Usable (s : m.State) (address : U128) : Prop :=
  1280 ≤ s.device_mtu.val ∧ 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff

instance (s : m.State) (address : U128) : Decidable (Usable s address) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The row a new address starts with (RFC 4862 section 5.4): under test with no solicitation sent on a
link with Neighbor Discovery, unless it is anycast; assigned otherwise. -/
def Fresh (s : m.State) (address : U128) (anycast : Bool) (row : nd.Own) : Prop :=
  row.address = address ∧ row.anycast = anycast ∧
    match s.medium, anycast with
    | .Ethernet, false => row.state = .Tentative ∧ row.dad.sent.val = 0
    | _, _ => row.state = .Assigned

/-- The rows after `request`. -/
def After (s : m.State) : fictionet_interface_packets.AddressRequest → List nd.Own → Prop
  | .Install address anycast none none, after =>
    (Usable s address ∧ (without address (rows s)).length < 4 ∧
      ∃ row, Fresh s address anycast row ∧ after = without address (rows s) ++ [row]) ∨
    ((¬ Usable s address ∨ 4 ≤ (without address (rows s)).length) ∧ after = rows s)
  | .Install _ _ _ _, after => after = rows s
  | .Withdraw address, after => after = without address (rows s)

/-- **What an IPv6 address coming or going does to the link's rows**. -/
def InstallRule (calls : Calls m) : Prop :=
  ∀ (s : m.State) (t : U64) (request : fictionet_interface_packets.AddressRequest), Reached calls s t →
    ∃ s', calls.request s t request = ok s' ∧ After s request (rows s')

/-- The addresses after an install of one the link does not hold, as the stack reads them
(`Stack::configure`). -/
theorem After.addresses {s : m.State} {address : U128} {after : List nd.Own}
    (left : After s (.Install address false none none) after) (missing : ∀ row ∈ rows s, row.address ≠ address) :
    after.map (·.address) = if Usable s address ∧ (rows s).length < 4
      then (rows s).map (·.address) ++ [address] else (rows s).map (·.address) := by
  have same : without address (rows s) = rows s := by
    unfold without
    rw [List.filter_eq_self]
    intro row held
    simpa using missing row held
  rcases left with ⟨usable, room, row, fresh, rfl⟩ | ⟨refused, rfl⟩
  · rw [same] at room ⊢
    rw [ite_eq_left ⟨usable, room⟩, List.map_append, List.map_singleton, fresh.1]
  · rw [same] at refused
    rw [ite_eq_right fun both => refused.elim (fun no => no both.1) (fun full => absurd both.2 (by omega))]

/-- A link that lets every request for an address go by. -/
def deaf : Calls .owned := { shipped .owned with request := fun s _ _ => ok s }

/-- fd00::1. -/
def unique : U128 := 0xfd000000000000000000000000000001#u128

/-- A new link takes an address, so one that does not breaks the rule. -/
theorem deaf_refused : ¬ InstallRule deaf := by
  intro rule
  obtain ⟨s₀, made, start⟩ := LinkLayerAcceptance.started
  obtain ⟨s', ran, after⟩ := rule s₀ 0#u64 (.Install unique false none none) (.new made)
  cases Result.ok_injective ran
  have empty : rows s₀ = [] := by simp [rows, start.own_len]
  have usable : Usable s₀ unique := by
    unfold Usable
    rw [start.device_mtu]
    simp [MTU, unique]
  rw [empty] at after
  rcases after with ⟨-, -, row, -, none⟩ | ⟨refused | full, -⟩
  · simp [without] at none
  · exact refused usable
  · simp [without, empty] at full

end LinkInstall
