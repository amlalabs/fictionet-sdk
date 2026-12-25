import StackProofs.Top.Glue.PollConfigureLinkCalls
import LinkLayer.Top.Called
import LinkLayer.Top.EmptySpaced.Calls
import LinkLayer.Top.Form.Station
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs

/-! # Replaying the IPv6 Link calls of `Stack.configure` into a Link history

A Link relation that follows one `Link.request` follows the withdrawals and
the installs of a configuration, with one request event for each call made
and none for an address the Link holds already. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (linkMem)
open LinkLayerState LinkLayerTop LinkLayerArp

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The IPv6 address requests of a Link history, with their times, in order. -/
def linkRequests6 (events : List LinkConfigEv) : List (Nat × StackBoundary.AddressRequest) :=
  events.filterMap fun
    | .directRequest6 time request _ _ => some (time, request)
    | _ => none

/-- The withdrawals `gone` at `time`. -/
def withdrawals6 (time : Nat) (gone : List U128) : List (Nat × StackBoundary.AddressRequest) :=
  gone.map fun address => (time, readAddressRequest (.Withdraw address))

/-- The installs `added` at `time`. -/
def installs6 (time : Nat) (added : List U128) : List (Nat × StackBoundary.AddressRequest) :=
  added.map fun address => (time, readAddressRequest (.Install address false none none))

@[simp] theorem linkRequests6_append (one two : List LinkConfigEv) :
    linkRequests6 (one ++ two) = linkRequests6 one ++ linkRequests6 two := by
  simp [linkRequests6]

@[simp] theorem linkRequests6_normal (events : List _root_.Link.Calls.Ev) :
    linkRequests6 (events.map LinkConfigEv.normal) = [] := by
  simp [linkRequests6]

theorem LinkAddress4Run.replay {link out : StackDriven.LinkState}
    {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (request : fictionet_interface_packets.Address4Request), Rel link events →
      ∃ next more, Link.address4 linkMem link request = ok next ∧ Rel next (events ++ more) ∧
        linkRequests6 more = [])
    (calls : LinkAddress4Run link out) {events : List LinkConfigEv} (rel : Rel link events) :
    ∃ more, Rel out (events ++ more) ∧ linkRequests6 more = [] := by
  induction calls generalizing events with
  | done _ => exact ⟨[], by simpa using rel, rfl⟩
  | call run rest ih =>
    obtain ⟨_, first, again, rel, request⟩ := one _ rel
    cases Library.ok_inj (run.symm.trans again)
    obtain ⟨more, rel, requests⟩ := ih rel
    exact ⟨first ++ more, by simpa [List.append_assoc] using rel, by simp [request, requests]⟩

theorem ConfigureWithdrawals.replay {addrs6 : Array Cidr6 8#usize} {now : U64} {time : Nat} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128} {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (address : U128), Rel link events → ∃ next more,
      discovery.Link.request linkMem link now (.Withdraw address) = ok next ∧ Rel next (events ++ more) ∧
        linkRequests6 more = withdrawals6 time [address])
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) {events : List LinkConfigEv}
    (rel : Rel link events) :
    ∃ more, Rel out (events ++ more) ∧ linkRequests6 more = withdrawals6 time gone := by
  induction calls generalizing events with
  | done _ => exact ⟨[], by simpa using rel, rfl⟩
  | kept _ _ _ _ rest ih => exact ih rel
  | withdrawn _ _ _ call rest ih =>
    obtain ⟨_, first, again, rel, request⟩ := one _ rel
    cases Library.ok_inj (call.symm.trans again)
    obtain ⟨more, rel, requests⟩ := ih rel
    refine ⟨first ++ more, by simpa [List.append_assoc] using rel, ?_⟩
    rw [linkRequests6_append, request, requests]
    rfl

theorem ConfigureInstalls.replay {addrs6 : Array Cidr6 8#usize} {now : U64} {time : Nat} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128} {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (address : U128), Rel link events → ∃ next more,
      discovery.Link.request linkMem link now (.Install address false none none) = ok next ∧
        Rel next (events ++ more) ∧ linkRequests6 more = installs6 time [address])
    (calls : ConfigureInstalls addrs6 now len6 link j added out) {events : List LinkConfigEv}
    (rel : Rel link events) :
    ∃ more, Rel out (events ++ more) ∧ linkRequests6 more = installs6 time added := by
  induction calls generalizing events with
  | done _ => exact ⟨[], by simpa using rel, rfl⟩
  | held _ _ _ _ _ rest ih => exact ih rel
  | installed _ _ _ call _ rest ih =>
    obtain ⟨_, first, again, rel, request⟩ := one _ rel
    cases Library.ok_inj (call.symm.trans again)
    obtain ⟨more, rel, requests⟩ := ih rel
    refine ⟨first ++ more, by simpa [List.append_assoc] using rel, ?_⟩
    rw [linkRequests6_append, request, requests]
    rfl

/-! What each call of a configuration keeps, the configuration keeps. -/

section Keeps

variable {P : StackDriven.LinkState → Prop}

theorem LinkAddress4Run.keeps {link out : StackDriven.LinkState}
    (one : ∀ {link next} {request : fictionet_interface_packets.Address4Request}, P link →
      Link.address4 linkMem link request = ok next → P next)
    (calls : LinkAddress4Run link out) (start : P link) : P out := by
  induction calls with
  | done _ => exact start
  | call run _ ih => exact ih (one start run)

theorem ConfigureWithdrawals.keeps {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128}
    (one : ∀ {link next now} {request : fictionet_interface_packets.AddressRequest}, P link →
      discovery.Link.request linkMem link now request = ok next → P next)
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (start : P link) : P out := by
  induction calls with
  | done _ => exact start
  | kept _ _ _ _ _ ih => exact ih start
  | withdrawn _ _ _ call _ ih => exact ih (one start call)

theorem ConfigureInstalls.keeps {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128}
    (one : ∀ {link next now} {request : fictionet_interface_packets.AddressRequest}, P link →
      discovery.Link.request linkMem link now request = ok next → P next)
    (calls : ConfigureInstalls addrs6 now len6 link j added out) (start : P link) : P out := by
  induction calls with
  | done _ => exact start
  | held _ _ _ _ _ _ ih => exact ih start
  | installed _ _ _ call _ _ ih => exact ih (one start call)

theorem stack_configure_keeps_link {R MB : Usize} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (address4 : ∀ {link next} {request : fictionet_interface_packets.Address4Request}, P link →
      Link.address4 linkMem link request = ok next → P next)
    (broadcasts : ∀ {link next} {addresses : Slice U32}, P link →
      Link.set_ipv4_broadcasts linkMem link addresses = ok next → P next)
    (request : ∀ {link next now} {request : fictionet_interface_packets.AddressRequest}, P link →
      discovery.Link.request linkMem link now request = ok next → P next)
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) (start : P before.link) : P out.link := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨_, _, calls⟩ := stages.linkCalls
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  have clears : LinkAddress4Run before.link stages.linkKept4 := cleared ▸ configure_loop0_calls clear
  have settled : P stages.linkV4 := (configure_loop1_calls stages.address4).keeps address4 (clears.keeps address4 start)
  rw [stages.returned_layers.1]
  exact calls.installs.keeps request (calls.withdrawals.keeps request (stages.from_broadcasts settled fun _ ran => broadcasts settled ran))

end Keeps

theorem stack_configure_linkCalled {R MB : Usize} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) (called : LinkCalled 4#usize False before.link) :
    LinkCalled 4#usize False out.link :=
  stack_configure_keeps_link (fun held ran => held.address4 ran) (fun held ran => held.set_ipv4_broadcasts ran)
    (fun held ran => held.request ran) run called

theorem stack_configure_emptySpaced {R MB : Usize} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) (spaced : EmptySpaced before.link) :
    EmptySpaced out.link :=
  stack_configure_keeps_link (fun held ran => held.address4 ran) (fun held ran => held.set_ipv4_broadcasts ran)
    (fun held ran => held.request ran) run spaced

/-- The stages up to the last withdrawal. The installs follow at the stack's clock. -/
theorem NativeStackConfigureStages.LinkCalls.replay_withdrawn {R MB : Usize} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone added : List U128}
    {Rel : StackDriven.LinkState → List LinkConfigEv → Prop} {time : Nat}
    (address4 : ∀ {link events} (request : fictionet_interface_packets.Address4Request), Rel link events →
      ∃ next more, Link.address4 linkMem link request = ok next ∧ Rel next (events ++ more) ∧
        linkRequests6 more = [])
    (broadcasts : ∀ {link events} (addresses : Slice U32), Rel link events →
      ∃ next more, Link.set_ipv4_broadcasts linkMem link addresses = ok next ∧ Rel next (events ++ more) ∧
        linkRequests6 more = [])
    (withdraw : ∀ {link events} (address : U128), Rel link events → ∃ next more,
      discovery.Link.request linkMem link before.last_now (.Withdraw address) = ok next ∧
        Rel next (events ++ more) ∧ linkRequests6 more = withdrawals6 time [address])
    (calls : stages.LinkCalls gone added) {events : List LinkConfigEv} (rel : Rel before.link events) :
    ∃ more, Rel stages.linkWithdrawn (events ++ more) ∧ linkRequests6 more = withdrawals6 time gone := by
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  have clears : LinkAddress4Run before.link stages.linkKept4 := cleared ▸ configure_loop0_calls clear
  obtain ⟨one, rel, r1⟩ := clears.replay address4 rel
  obtain ⟨two, rel, r2⟩ := (configure_loop1_calls stages.address4).replay address4 rel
  obtain ⟨three, rel, r3⟩ := stages.from_broadcasts
    (P := fun link => ∃ more, Rel link (events ++ one ++ two ++ more) ∧ linkRequests6 more = [])
    ⟨[], by simpa using rel, rfl⟩ fun _ set => by
      obtain ⟨_, more, again, rel, none⟩ := broadcasts stages.broadcastSlice rel
      cases Library.ok_inj (set.symm.trans again)
      exact ⟨more, rel, none⟩
  obtain ⟨four, rel, r4⟩ := calls.withdrawals.replay withdraw rel
  exact ⟨one ++ two ++ three ++ four, by simpa [List.append_assoc] using rel, by simp [r1, r2, r3, r4]⟩

#print axioms LinkAddress4Run.replay
#print axioms NativeStackConfigureStages.LinkCalls.replay_withdrawn
#print axioms stack_configure_linkCalled
#print axioms stack_configure_emptySpaced
#print axioms ConfigureWithdrawals.replay
#print axioms ConfigureInstalls.replay

end StackGlue.Poll
