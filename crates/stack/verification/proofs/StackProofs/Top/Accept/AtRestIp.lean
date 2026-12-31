import IpLayer.Top.Inside.SelfRest
import StackProofs.Acceptance.Inside
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PutOffWaits
import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.OwedFresh

/-! # IP at rest

`PublicReached.ip_put_off`: in one run of IP's rules, no report of a group is due, and the first message IP owes goes to no address
that stays inside the host and waits for its own next hop, at every time at which the stack is at rest, but for the last one that a
`U64` holds, which stands for never. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerQueue IpLayerTop IpLayerWire StackGlue.Poll
open FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {t : Nat}

/-- At rest, what `Stack::turns_back` sends out stays inside by no rule. -/
theorem LowerAtRest.leaves (rest : LowerAtRest state t) (reached : PublicReached p state m) {h : Hosted} {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem p.ip) m.base.ipCfg h state.ifaceState.stack.ip st) {u : U64} (now : u.val = t) (early : u.val < U64.max)
    {to_ : addresses.Address} (leaves : tx.Stack.turns_back p.link.mem p.ip.mem state.ifaceState.stack to_ = ok false) :
    ¬ st.Keeps m.base.ipCfg (state.ifaceState.stack.link.medium = .Ip) u.val (addrOf to_) := by
  intro keeps
  obtain ⟨_, _, -, -, wake, past⟩ := rest.layers reached
  exact not_kept_of_leaves at_ leaves ⟨keeps.1, at_.self_rest StackDriven.ipMem_laws (.of_wake wake (u := u) (by omega))
    ((reached.lower.ready.ipClock.trans rest.clock).trans_eq now.symm) keeps.2⟩

/-- At rest, the first message owed is for no address that stays inside the host, unless it is the rest of a datagram that went to
the link before the host held the address. -/
private theorem LowerAtRest.first_leaves (rest : LowerAtRest state t) (reached : PublicReached p state m) {h : Hosted}
    {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem p.ip) m.base.ipCfg h state.ifaceState.stack.ip st) {u : U64} (now : u.val = t) (early : u.val < U64.max)
    {f : StackBoundary.Frame} {more : List StackBoundary.Frame} (owed : st.q.owed = f :: more) :
    ∀ address ∈ frameDestinations f, ¬ st.Keeps m.base.ipCfg (state.ifaceState.stack.link.medium = .Ip) u.val address := by
  intro address named keeps
  obtain ⟨fresh, rfl⟩ := at_.owed_self_fresh (owed ▸ List.mem_cons_self) named keeps.2
  obtain ⟨to_, is, leaves⟩ := owed_leaves at_.inv.owed at_.inv.icmpCountHalf (rest.none_inside reached) f
      (by rw [owed]; simp [fresh])
  exact rest.leaves reached at_ now early leaves (is ▸ keeps)

/-- One run of IP's rules explains its record, and at every time of rest before the last, this run has no report due, the first
message it owes goes to no address that stays inside the host, and IP waits for that message's next hop. -/
theorem _root_.StackGlue.Poll.PublicReached.ip_put_off (reached : PublicReached p state m)
    (held : PutOffWaits m.base.medium state.ifaceState.stack.link state.ifaceState.stack.ip) :
    ∃ st, AccountedLog m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ t : U64, LowerAtRest state t.val → t.val < U64.max → st.due = [] ∧ ∀ f more, st.q.owed = f :: more →
        (∀ address ∈ frameDestinations f, ¬ st.Keeps m.base.ipCfg (state.ifaceState.stack.link.medium = .Ip) t.val address) ∧
          PutOff state.ifaceState.stack.ip t f.nextHop := by
  have ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  refine ⟨st, at_.control.reasons reached.covered, fun t rest early => ?_⟩
  obtain ⟨_, ip, -, -, wake, past⟩ := rest.layers reached
  obtain ⟨none_, put⟩ :=
    held.message at_.reports (wake_put_off at_.reports at_.inv.owed held.named wake (show t.val < ip.val by omega))
  exact ⟨at_.reports.none_due none_, fun f more owed => ⟨rest.first_leaves reached at_.routedAt rfl early owed, put f more owed⟩⟩

end StackAccept
