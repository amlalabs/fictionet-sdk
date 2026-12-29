import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Address4
import LinkLayer.Top.Address6
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Effect.AddressCount

/-! # The IPv6 Link calls of one `Stack.configure`

`configure_loop2` walks the addresses the Link holds and withdraws each one
left out of the request. `configure_loop3` walks the request, asks `own_place`
for each address, and installs only one the Link does not hold. The two
relations below list the calls made, in order, on the values the native
loops pass on. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The IPv6 addresses the configuration asks for, in their order. -/
def asked6 (addrs6 : Array Cidr6 8#usize) (len6 : Usize) : List U128 :=
  (addrs6.val.take len6.val).map Cidr6.address

/-- The run of `configure_loop2` from place `at_`, with the addresses it withdrew. -/
inductive ConfigureWithdrawals (addrs6 : Array Cidr6 8#usize) (now : U64) (len6 : Usize) :
    lm.State → Usize → List U128 → lm.State → Prop
  | done {link : lm.State} {at_ : Usize} (last : ¬ at_ < link.nd.own_len) :
      ConfigureWithdrawals addrs6 now len6 link at_ [] link
  | kept {link out : lm.State} {at_ next : Usize} {own : nd.Own} {gone : List U128}
      (more : at_ < link.nd.own_len) (read : Array.index_usize link.nd.own at_ = ok own)
      (wanted : contains_addr6 addrs6 len6 own.address = ok true) (step : at_ + 1#usize = ok next)
      (rest : ConfigureWithdrawals addrs6 now len6 link next gone out) :
      ConfigureWithdrawals addrs6 now len6 link at_ gone out
  | withdrawn {link next out : lm.State} {at_ : Usize} {own : nd.Own} {gone : List U128}
      (more : at_ < link.nd.own_len) (read : Array.index_usize link.nd.own at_ = ok own)
      (unwanted : contains_addr6 addrs6 len6 own.address = ok false)
      (call : discovery.Link.request lm.mem link now (.Withdraw own.address) = ok next)
      (rest : ConfigureWithdrawals addrs6 now len6 next at_ gone out) :
      ConfigureWithdrawals addrs6 now len6 link at_ (own.address :: gone) out

/-- The run of `configure_loop3` from place `j`, with the addresses it installed.
An address the Link holds makes no call and leaves the same Link. -/
inductive ConfigureInstalls (addrs6 : Array Cidr6 8#usize) (now : U64) (len6 : Usize) :
    lm.State → Usize → List U128 → lm.State → Prop
  | done {link : lm.State} {j : Usize} (last : ¬ j < len6) :
      ConfigureInstalls addrs6 now len6 link j [] link
  | held {link out : lm.State} {j next slot : Usize} {cidr : Cidr6} {added : List U128}
      (more : j < len6) (read : Array.index_usize addrs6 j = ok cidr)
      (place : nd.Nd.own_place lm.mem link.nd cidr.address = ok slot) (found : slot ≠ link.nd.own_len)
      (step : j + 1#usize = ok next)
      (rest : ConfigureInstalls addrs6 now len6 link next added out) :
      ConfigureInstalls addrs6 now len6 link j added out
  | installed {link after out : lm.State} {j next : Usize} {cidr : Cidr6} {added : List U128}
      (more : j < len6) (read : Array.index_usize addrs6 j = ok cidr)
      (missing : nd.Nd.own_place lm.mem link.nd cidr.address = ok link.nd.own_len)
      (call : discovery.Link.request lm.mem link now (.Install cidr.address false none none) = ok after)
      (step : j + 1#usize = ok next)
      (rest : ConfigureInstalls addrs6 now len6 after next added out) :
      ConfigureInstalls addrs6 now len6 link j (cidr.address :: added) out

/-- A run of IPv4 address requests on the Link, in order. -/
inductive LinkAddress4Run : lm.State → lm.State → Prop
  | done (link : lm.State) : LinkAddress4Run link link
  | call {link next out : lm.State} {request : fictionet_interface_packets.Address4Request}
      (run : Link.address4 lm.mem link request = ok next) (rest : LinkAddress4Run next out) :
      LinkAddress4Run link out

/-- IPv4 address requests leave Link no more than its four addresses. -/
theorem LinkAddress4Run.few {link out : lm.State} (calls : LinkAddress4Run link out)
    (rows : link.addresses_len.val ≤ 4) : out.addresses_len.val ≤ 4 := by
  induction calls with
  | done _ => exact rows
  | @call _ _ _ request run _ ih =>
    cases request with
    | Install _ => exact ih (LinkAddress4.install_leaves rows run).2
    | Withdraw _ => exact ih (LinkAddress4.withdraw_leaves rows run).2

/-- IPv4 address requests leave the ARP table as it is. -/
theorem LinkAddress4Run.neighbours {link out : lm.State} (calls : LinkAddress4Run link out) :
    out.neighbours = link.neighbours := by
  induction calls with
  | done _ => rfl
  | call run _ ih => rw [ih, LinkAddress4.address4_frame lm.mem run]

variable {im : IpMemory} {before out : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
  {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}

/-- The withdrawals and installs of one accepted configuration, between its
own intermediate Links. -/
structure NativeStackConfigureStages.LinkCalls
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (gone added : List U128) : Prop where
  withdrawals : ConfigureWithdrawals v6 before.last_now stages.len6 stages.withBroadcasts 0#usize gone
    stages.linkWithdrawn
  installs : ConfigureInstalls v6 before.last_now stages.len6 stages.linkWithdrawn 0#usize added
    stages.linkInstalled

theorem configure_loop0_calls {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : lm.State} {t : _}
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t) : LinkAddress4Run link (unpackLoop0 t) := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct lm.mem im.mem addrs4 len4
    (motive := fun f => ∀ (link : lm.State) at_ t, f link at_ = ok t → LinkAddress4Run link (unpackLoop0 t))
    (Loop.answers_admissible2 fun (link : lm.State) _ t => LinkAddress4Run link (unpackLoop0 t))
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨asked, _, h⟩ := Library.bind_ok_inv h
    cases asked with
    | true =>
      obtain ⟨next, _, h⟩ := Library.bind_ok_inv h
      exact ih link next t h
    | false =>
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      exact .call call (ih next at_ t h)
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact .done link

theorem configure_loop1_calls {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost im} {link link' : lm.State}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    (run : Stack.configure_loop1 lm.mem im.mem addrs4 len4 host link kept bcasts cnt i = ok (host', link', bcasts', cnt')) :
    LinkAddress4Run link link' := by
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run with
  | done _ => exact .done _
  | round _ _ _ _ _ _ _ _ call _ _ ih =>
    split at call
    · exact .call call ih
    · cases Library.ok_inj call; exact ih

theorem configure_loop2_calls {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : lm.State} {t : _}
    (run : Stack.configure_loop2 lm.mem addrs6 now len6 link at_ = ok t) :
    ∃ gone, ConfigureWithdrawals addrs6 now len6 link at_ gone (unpackLoop3 t) := by
  revert run
  refine Stack.configure_loop2.fixpoint_induct lm.mem addrs6 now len6
    (motive := fun f => ∀ link at_ t, f link at_ = ok t →
      ∃ gone, ConfigureWithdrawals addrs6 now len6 link at_ gone (unpackLoop3 t))
    (Loop.answers_admissible2 fun link at_ t =>
      ∃ gone, ConfigureWithdrawals addrs6 now len6 link at_ gone (unpackLoop3 t))
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  by_cases more : at_ < link.nd.own_len
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at h
    obtain ⟨own, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨wanted, asked, h⟩ := Library.bind_ok_inv h
    cases wanted with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
      obtain ⟨gone, rest⟩ := ih link next t h
      exact ⟨gone, .kept more read asked step rest⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      obtain ⟨gone, rest⟩ := ih next at_ t h
      exact ⟨_, .withdrawn more read asked call rest⟩
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], .done more⟩

theorem configure_loop3_calls {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State}
    (run : Stack.configure_loop3 lm.mem addrs6 now len6 link j = ok out) :
    ∃ added, ConfigureInstalls addrs6 now len6 link j added out := by
  revert run
  refine Stack.configure_loop3.fixpoint_induct lm.mem addrs6 now len6
    (motive := fun f => ∀ link j out, f link j = ok out →
      ∃ added, ConfigureInstalls addrs6 now len6 link j added out)
    (Loop.answers_admissible2 fun link j out =>
      ∃ added, ConfigureInstalls addrs6 now len6 link j added out)
    ?_ link j out
  intro rec ih link j out h
  dsimp only at h
  by_cases more : j < len6
  · simp only [more, ↓reduceIte] at h
    obtain ⟨cidr, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨slot, place, h⟩ := Library.bind_ok_inv h
    obtain ⟨after, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
    obtain ⟨added, rest⟩ := ih after next out h
    by_cases missing : slot = link.nd.own_len
    · subst missing
      simp only [↓reduceIte] at call
      exact ⟨_, .installed more read place call step rest⟩
    · simp only [missing, ↓reduceIte, ok.injEq] at call
      subst call
      exact ⟨added, .held more read place missing step rest⟩
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], .done more⟩

/-- Every accepted configuration has its lists of withdrawals and installs. -/
theorem NativeStackConfigureStages.linkCalls
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    ∃ gone added, stages.LinkCalls gone added := by
  obtain ⟨native, run, same⟩ := stages.withdraw6
  obtain ⟨gone, withdrawals⟩ := configure_loop2_calls run
  obtain ⟨added, installs⟩ := configure_loop3_calls stages.install6
  exact ⟨gone, added, same ▸ withdrawals, installs⟩

/-- With no address asked for, nothing is installed. -/
theorem ConfigureInstalls.none_asked {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State} {added : List U128}
    (installs : ConfigureInstalls addrs6 now len6 link j added out) (empty : len6.val ≤ j.val) :
    added = [] := by
  cases installs with
  | done _ => rfl
  | held more | installed more => have : j.val < len6.val := more; omega

/-- With every address held, the Link comes back as it was. -/
theorem ConfigureInstalls.none_added {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State} (installs : ConfigureInstalls addrs6 now len6 link j [] out) :
    out = link := by
  generalize none : ([] : List U128) = added at installs
  induction installs with
  | done _ => rfl
  | held _ _ _ _ _ _ ih => exact ih none
  | installed => cases none

/-- A configuration that asks for no address installs none. -/
theorem NativeStackConfigureStages.LinkCalls.none_asked
    {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone added : List U128}
    (calls : stages.LinkCalls gone added) (empty : n6 = 0#usize) : added = [] := by
  refine calls.installs.none_asked ?_
  have count := StackEffect.address_count_val stages.length6
  subst empty
  simp [count]

/-- The IPv4 stages leave the IPv6 address rows alone. -/
theorem NativeStackConfigureStages.rows_before_withdrawals
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.withBroadcasts.nd.own = before.link.nd.own ∧
      stages.withBroadcasts.nd.own_len = before.link.nd.own_len := by
  obtain ⟨_, run, cleared⟩ := stages.withdraw4
  have clear := configure_loop0_keeps run
  have install4 := configure_loop1_keeps stages.address4
  refine stages.from_broadcasts (P := fun link => link.nd.own = before.link.nd.own ∧
    link.nd.own_len = before.link.nd.own_len) ?rows fun _ set => by
      rw [(set_ipv4_broadcasts_keeps set).2.2.2.1]; exact ?rows
  exact ⟨install4.2.1.trans (by rw [cleared]; exact clear.2.1),
    install4.2.2.1.trans (by rw [cleared]; exact clear.2.2.1)⟩

/-- Past the last row, nothing is withdrawn. -/
theorem ConfigureWithdrawals.none_left {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : lm.State} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) (stop : ¬ at_ < link.nd.own_len) :
    gone = [] := by
  cases calls with
  | done _ => rfl
  | kept more | withdrawn more => exact absurd more stop

/-- A Link that holds no IPv6 address has none to withdraw. -/
theorem NativeStackConfigureStages.LinkCalls.none_held
    {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone added : List U128}
    (calls : stages.LinkCalls gone added) (empty : before.link.nd.own_len = 0#usize) : gone = [] := by
  have stop : ¬ (0#usize : Usize) < stages.withBroadcasts.nd.own_len := by
    rw [stages.rows_before_withdrawals.2, empty]
    exact Nat.not_lt_zero _
  exact calls.withdrawals.none_left stop

/-- The medium, clock and deferrals of the Link through the whole call. -/
theorem NativeStackConfigureStages.linkStable
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    LinkConfigStable before.link out.link := by
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  obtain ⟨_, withdraw, withdrawn⟩ := stages.withdraw6
  have first : LinkConfigStable before.link stages.linkKept4 := cleared ▸ (configure_loop0_keeps clear).1
  have fourth : LinkConfigStable stages.withBroadcasts stages.linkWithdrawn :=
    withdrawn ▸ (configure_loop2_keeps withdraw).1
  rw [stages.returned_layers.1]
  exact first.trans <| (configure_loop1_keeps stages.address4).1.trans <|
    (stages.from_broadcasts (.refl _) fun _ set => (set_ipv4_broadcasts_keeps set).1).trans <|
    fourth.trans (configure_loop3_keeps stages.install6).1

#print axioms configure_loop0_calls
#print axioms configure_loop1_calls
#print axioms ConfigureInstalls.none_added
#print axioms NativeStackConfigureStages.LinkCalls.none_asked
#print axioms NativeStackConfigureStages.rows_before_withdrawals
#print axioms ConfigureWithdrawals.none_left
#print axioms NativeStackConfigureStages.LinkCalls.none_held
#print axioms NativeStackConfigureStages.linkStable
#print axioms configure_loop2_calls
#print axioms configure_loop3_calls
#print axioms NativeStackConfigureStages.linkCalls
#print axioms ConfigureInstalls.none_asked

end StackGlue.Poll
