import LinkLayer.Top.Address4
import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollConfigureLinkCalls
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollEntryLinkClockUnspaced
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderWitness
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollRoutedLoopbackFresh

/-! # Without `spaced`, three statements about a configuration are false

`NativeStackConfigureStages.LinkCalls.linkClockRel_from_lag`, `stack_configure_link_preserves_linkClockRel_from_lag`
and `stack_configure_link_preserves_disabledV6EthClockRel`. A stack with the link of `BroadcastUnspaced` is configured
with 10.0.0.1/24 alone, so the new broadcast list is the one address 10.0.0.255. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open fictionet_stack
open fictionet_layer_ip (Cidr4 Cidr6)
open LinkLayerState LinkLayerTop LinkLayerDisabledV6Eth LinkLayerForm LinkLayerForm.Unspaced LinkRecord

set_option autoImplicit false

namespace StackGlue.Poll.Unspaced

variable {R MB : Usize}

/-- The mask of a /24. -/
theorem mask : fictionet_layer_ip.mask4 24#u8 = ok 4294967040#u32 := by
  obtain ⟨m, run, value⟩ := Library.ok_of_spec (IpLayerRoutes.mask4_bv 24#u8)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (congrArg BitVec.toNat
    (show m.bv = (4294967040#u32).bv by rw [value]; decide)))

theorem first_address (at_ : Usize) (zero : at_.val = 0) :
    Array.index_usize orderWitnessAddrs4 at_ = ok orderWitnessCidr4 := by
  obtain ⟨c, run, value⟩ := Library.ok_of_spec (Array.index_usize_spec orderWitnessAddrs4 at_ (by simp [zero]))
  rw [run, value]
  simp [zero, orderWitnessAddrs4, Array.make]

/-- The loop over the one IPv4 address leaves its broadcast, where IP takes the address. -/
theorem loop_broadcast {len count : Usize} {host taken last : StackHost R MB} {link out : StackDriven.LinkState}
    {left : Std.Array U32 4#usize} (one : len.val = 1)
    (adds : fictionet_layer_ip.Host.add4 (StackEffect.Tx.ipMem R MB) host orderWitnessCidr4 = ok (true, taken))
    (run : Stack.configure_loop1 orderWitnessAddrs4 len host link (Std.Array.repeat 4#usize 0#u32) 0#usize 0#usize =
      ok (last, out, left, count)) :
    count.val = 1 ∧ left.val.take count.val = [orderWitnessBcastRouter] := by
  have more : (0#usize : Usize) < len := by change (0#usize : Usize).val < len.val; rw [one]; decide
  obtain ⟨wide, writes, wideIs⟩ := Library.ok_of_spec
    (Array.update_spec (Std.Array.repeat 4#usize 0#u32) 0#usize orderWitnessBcastRouter (by simp))
  obtain ⟨next, steps, nextIs⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have nextIs : next.val = 1 := by simpa using nextIs
  have small : (24#u8 : U8) < 31#u8 := by decide
  have room : (0#usize : Usize) < Slice.len (Std.Array.to_slice (Std.Array.repeat 4#usize 0#u32)) := by
    change (0#usize : Usize).val < (Slice.len _).val
    simp
  have joined : orderWitnessCidr4.address ||| ~~~4294967040#u32 = orderWitnessBcastRouter := by decide
  rw [StackEffect.configure_loop1_eq, ite_eq_left more, first_address 0#usize rfl, Std.bind_ok] at run
  rw [show fictionet_layer_ip.Host.add4 _ host orderWitnessCidr4 = _ from adds, Std.bind_ok] at run
  simp only [uncurry_apply_pair, ↓reduceIte] at run
  rw [show orderWitnessCidr4.prefix = 24#u8 from rfl, ite_eq_left small] at run
  simp only [lift, Std.bind_ok] at run
  rw [ite_eq_left room, mask, Std.bind_ok, joined, writes, Std.bind_ok, steps, Std.bind_ok] at run
  simp only [Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨link1, _, run⟩ := Library.bind_ok_inv run
  rw [StackEffect.configure_loop1_eq, ite_eq_right (by
    intro again; change next.val < len.val at again; omega)] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨-, -, rfl, rfl⟩ := run
  exact ⟨nextIs, by rw [nextIs, wideIs]; simp [Std.Array.repeat]⟩

/-- What the IPv4 address requests leave of the link. -/
theorem calls_keep {link out : StackDriven.LinkState} (calls : LinkAddress4Run link out) :
    out.neighbours = link.neighbours ∧ out.neighbours_used = link.neighbours_used ∧ out.now = link.now ∧
      out.broadcasts_capacity = link.broadcasts_capacity ∧ out.nd = link.nd ∧
      out.broadcasts_len = link.broadcasts_len := by
  induction calls with
  | done _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | call run _ ih =>
    rw [LinkAddress4.address4_frame _ run] at ih
    exact ih

/-- A configuration with 10.0.0.1/24 alone, of a link that holds no broadcast, sets the one broadcast
10.0.0.255 on a link with the rows and the clock of before, and leaves the link so. -/
theorem configured_link {before out : Stack R MB} {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize}
    {routing : fictionet_layer_ip.given.Routing} (bounds : IpLiveBounds before.ip 68)
    (room : 1 ≤ before.ip.host.address_limits.1.val) (noOwn : before.link.nd.own_len = 0#usize)
    (silent : before.link.broadcasts_len = 0#usize)
    (run : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (true, out)) :
    ∃ (link : StackDriven.LinkState) (list : Slice U32), list.val = [orderWitnessBcastRouter] ∧
      link.neighbours = before.link.neighbours ∧ link.neighbours_used = before.link.neighbours_used ∧
      link.now = before.link.now ∧ link.broadcasts_capacity = before.link.broadcasts_capacity ∧
      Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link list = ok out.link := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  have one : stages.len4.val = 1 := by simpa using StackEffect.address_count_val stages.length4
  have none6 : stages.len6.val = 0 := by simpa using StackEffect.address_count_val stages.length6
  have taken : IpLiveBounds { before.ip with host := { stages.hostTaken with v4_len := 0#usize } } 68 ∧
      stages.hostTaken.address_limits = before.ip.host.address_limits := by
    rcases take_redirect4_host_readback stages.takeRedirect with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
      (rw [same]
       exact ⟨⟨bounds.memLaws, Nat.zero_le 4, bounds.v6Len, bounds.routes4Len, bounds.routes6Len, bounds.sixLen,
         bounds.mtuGe, bounds.mtuLe, bounds.mtu6Ge, bounds.mtu6Le, bounds.icmpCountHalf⟩, rfl⟩)
  obtain ⟨answer, ip1, adds, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, takes⟩ :=
    apply_add4_exact taken.1 orderWitnessCidr4
  have yes : answer = true := by
    refine takes (by change 0 < 4; decide) (by change 0 < stages.hostTaken.address_limits.1.val; rw [taken.2]; omega)
      fun sl value => orderWitness_addrs_valid_true sl _ (by rw [value]; simp [liveAddrs4]) (by
        simp [Std.Array.to_slice, Std.Array.empty])
  subst yes
  obtain ⟨count, list⟩ := loop_broadcast one adds stages.address4
  obtain ⟨cleared, clear, clearedIs⟩ := stages.withdraw4
  have clears : LinkAddress4Run before.link stages.linkKept4 := clearedIs ▸ configure_loop0_calls clear
  have first := calls_keep clears
  have second := calls_keep (configure_loop1_calls stages.address4)
  have named : stages.broadcastSlice.val = [orderWitnessBcastRouter] := by
    obtain ⟨part, parts, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := stages.broadcastCount }
        stages.broadcasts.to_slice (by simp [Slice.length]; omega))
    obtain rfl := Library.ok_inj (stages.broadcastPrefix.symm.trans parts)
    rw [value]
    simpa [List.slice, Std.Array.val_to_slice] using list
  have sets : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem stages.linkV4 stages.broadcastSlice =
      ok stages.withBroadcasts := by
    obtain ⟨same, asks, means⟩ := has_ipv4_broadcasts_answers stages.linkV4 stages.broadcastSlice
    obtain rfl := Library.ok_inj (stages.asksBroadcasts.symm.trans asks)
    have other : ¬ stages.sameBroadcasts = true := fun holds => by
      have none_ := (means.mp holds).2
      rw [named, second.2.2.2.2.2, first.2.2.2.2.2, silent] at none_
      simp at none_
    exact (ite_eq_right other).symm.trans stages.setBroadcasts
  have own : stages.withBroadcasts.nd.own_len = 0#usize := by
    rw [(link_set_ipv4_broadcasts_keeps_parts sets).1 .ndOwnLen (by decide), second.2.2.2.2.1,
      first.2.2.2.2.1, noOwn]
  have same6 : stages.linkWithdrawn = stages.withBroadcasts := by
    have all := calls.withdrawals
    generalize stages.linkWithdrawn = after at all
    cases all with
    | done _ => rfl
    | kept more | withdrawn more =>
      rw [own] at more
      exact absurd more (by decide)
  have same7 : stages.linkInstalled = stages.linkWithdrawn := by
    have all := calls.installs
    generalize stages.linkInstalled = after at all
    cases all with
    | done _ => rfl
    | held more | installed more =>
      have more : (0#usize : Usize).val < stages.len6.val := more
      omega
  refine ⟨stages.linkV4, stages.broadcastSlice, named, second.1.trans first.1, second.2.1.trans first.2.1,
    second.2.2.1.trans first.2.2.1, second.2.2.2.1.trans first.2.2.2.1, ?_⟩
  rw [stages.returned_layers.1, same7, same6]
  exact sets

/-- A new stack, whose IP state is in bounds and has room for four addresses. -/
theorem fresh_ip : ∃ stack : Stack 7172#usize 6000#usize, IpTablesRead stack.ip ∧
    1 ≤ stack.ip.host.address_limits.1.val := by
  let sources : Sources := { nd := { seed := Std.Array.repeat 32#usize 0#u8 }, dad := { seed := Std.Array.repeat 32#usize 0#u8 } }
  obtain ⟨ports⟩ : Nonempty fictionet_core.entropy.PortSource := ⟨{ seed := Std.Array.repeat 32#usize 0#u8 }⟩
  obtain ⟨start⟩ : Nonempty time.Instant := ⟨{ micros := 0#i64 }⟩
  obtain ⟨s, make, mtu⟩ := bare_ip_loopback_interface sources ports start
  obtain ⟨_, _, _, _, _, _, _, _, rel⟩ := ipNativeUnifiedRel_start_of_iface_new _ _ _ _ _ _ _ s make
  exact ⟨s.stack, rel.tablesRead, by rw [(routed_loopback_fresh s sources ports start make mtu).addressLimit]; decide⟩

theorem requests_run (now : U64) : LinkRequestsRun now TakesCalls where
  address4 := fun request takes => takes.address4 request
  broadcasts := fun addresses takes => takes.set_ipv4_broadcasts addresses
  request := fun request takes => by
    obtain ⟨next, run, kept⟩ := takes.request now request
    exact ⟨next, run, kept (request6_keeps run).2.2.1⟩
  rows4 := fun takes => takes.2.1
  own := fun takes => takes.own

/-- A stack with the link takes the configuration with 10.0.0.1/24 alone. After it no `StateInv` holds of
its link. -/
theorem configured {s₀ : ArrayLink} (fresh : Fresh s₀) (noOwn : s₀.nd.own_len = 0#usize) :
    ∃ (before out : Stack 7172#usize 6000#usize) (addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize)
      (routing : fictionet_layer_ip.given.Routing) (link : StackDriven.LinkState) (list : Slice U32),
      before.link = at5500 s₀ ∧
      Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (true, out) ∧
      list.val = [x] ∧ link.neighbours = rows ∧ link.neighbours_used = 2#usize ∧ link.now = 5500#u64 ∧
      link.broadcasts_capacity = 4#usize ∧ Link.set_ipv4_broadcasts Mem link list = ok out.link := by
  obtain ⟨stack, reads, four⟩ := fresh_ip
  let before : Stack 7172#usize 6000#usize := { stack with link := at5500 s₀ }
  let addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize := Std.Array.repeat 8#usize ⟨0#u128, 0#u8⟩
  obtain ⟨⟨applied, out⟩, run⟩ := stack_configure_returns (s := before) (requests_run _) fresh.takes
    reads.configReady orderWitnessAddrs4 1#usize addrs6 0#usize fictionet_layer_ip.given.Routing.NONE
  obtain rfl := orderWitness_stack_configure_accepts run
  obtain ⟨link, list, named, held, two, at_, more, sets⟩ := configured_link (before := before) reads.bounds four noOwn fresh.silent run
  exact ⟨before, out, addrs6, _, link, list, rfl, run, named, held, two, at_, more.trans fresh.room, sets⟩

/-- **`NativeStackConfigureStages.LinkCalls.linkClockRel_from_lag` without `spaced` is false.** -/
theorem linkClockRel_from_lag_false : ¬ ∀ {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {stages : NativeStackConfigureStages self addrs4 addrs4Len addrs6 addrs6Len routing out}
    {gone added : List U128} {t₀ : U64} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (_ : stages.LinkCalls gone added)
    (_ : added = [] ∨ t₀.val ≤ self.last_now.val)
    (_ : LinkClockRel c₀ self.link t₀ g₁ h₁),
    ∃ es₁, LinkClockRel c₀ out.link (if added = [] then t₀ else self.last_now) (g₁ ++ es₁) h₁ ∧
      linkRequests6 es₁ = withdrawals6 t₀.val gone ++ installs6 self.last_now.val added ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, noOwn⟩ := made
  obtain ⟨l, holds⟩ := meets rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨before, out, _, _, _, _, linked, run, named, held, two, at_, more, sets⟩ :=
    configured fresh noOwn
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨_, ⟨_, after⟩, _⟩ := old calls (.inl (calls.none_asked rfl)) (linked ▸ holds)
  exact breaks named held two at_ more sets _ _ _ after.at_target.inv

/-- **`stack_configure_link_preserves_linkClockRel_from_lag` without `spaced` is false.** -/
theorem configure_linkClockRel_from_lag_false : ¬ ∀ {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {t₀ : U64} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (_ : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (_ : addrs6Len = 0#usize ∨ t₀.val ≤ self.last_now.val)
    (_ : LinkClockRel c₀ self.link t₀ g₁ h₁),
    let nextTarget : U64 := if addrs6Len = 0#usize then t₀ else self.last_now
    ∃ es₁,
      LinkClockRel c₀ out.link nextTarget (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, noOwn⟩ := made
  obtain ⟨l, holds⟩ := meets rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨before, out, _, _, _, _, linked, run, named, held, two, at_, more, sets⟩ :=
    configured fresh noOwn
  obtain ⟨_, ⟨_, after⟩, _⟩ := old run (.inl rfl) (linked ▸ holds)
  exact breaks named held two at_ more sets _ _ _ after.at_target.inv

/-- **`stack_configure_link_preserves_disabledV6EthClockRel` without `spaced` is false.** -/
theorem configure_disabledV6EthClockRel_false : ¬ ∀ {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing} {t : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (_ : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (_ : DisabledV6EthClockRel c₀ self.link t l h),
    ∃ more, DisabledV6EthClockRel c₀ out.link t (l ++ more) h ∧ out.link.now = self.link.now := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, noOwn⟩ := made_noV6
  obtain ⟨l, holds⟩ := meets_noV6 rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨before, out, _, _, link, _, linked, run, named, held, two, at_, more, sets⟩ :=
    configured fresh noOwn
  obtain ⟨_, after, _⟩ := old run (linked ▸ holds)
  exact breaks_noV6 named held two at_ more sets after.at_target

#print axioms linkClockRel_from_lag_false
#print axioms configure_linkClockRel_from_lag_false
#print axioms configure_disabledV6EthClockRel_false

end StackGlue.Poll.Unspaced
