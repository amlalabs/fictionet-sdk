import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollConfigureHeld4
import StackProofs.Top.Glue.PollConfigureLinkHeld
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import IpLayer.Top.SameAddrs4
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.HasIpv4Broadcasts

/-! # A `Stack.configure` that changes no address leaves Link as it was

New routes run a whole configuration again, with the addresses set before.
Link still holds those and their broadcasts, so it comes back the same, clock
and timers included: the run asks nothing of it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkAddress4 (held4)
open LinkLayerForm (set_ipv4_broadcasts_keeps)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem prefix_val {α : Type} {n : Usize} {values : Array α n} {stop : Usize} {out : Slice α}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) values.to_slice
      { «end» := stop } = ok out) : out.val = values.val.take stop.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index] at run
  split at run
  · rw [← Library.ok_inj run]; simp [Array.val_to_slice]
  · simp at run

/-- The broadcasts `configure_loop1` computes are those of the addresses, whatever Link holds. -/
private theorem loop1_broadcasts {addrs4 : Array Cidr4 8#usize} {len : Usize} :
    ∀ (left : Nat) {host host' other other' : StackHost R MB} {link link' link2 link2' : StackDriven.LinkState}
      {rows rows' rows2 : Array U32 4#usize} {count count' count2 at_ : Usize}, len.val - at_.val ≤ left →
      IpLayerTop.SameAddrs4 (ipMem R MB) host other →
      Stack.configure_loop1 addrs4 len host link rows count at_ = ok (host', link', rows', count') →
      Stack.configure_loop1 addrs4 len other link2 rows count at_ = ok (other', link2', rows2, count2) →
      rows2 = rows' ∧ count2 = count' := by
  intro left
  induction left with
  | zero =>
    intro host host' other other' link link' link2 link2' rows rows' rows2 count count' count2 at_ bound alike run run'
    have stop : ¬ at_ < len := by intro more; have : at_.val < len.val := more; omega
    rw [StackEffect.configure_loop1_eq, ite_eq_right stop] at run run'
    cases Library.ok_inj run
    cases Library.ok_inj run'
    exact ⟨rfl, rfl⟩
  | succ left ih =>
    intro host host' other other' link link' link2 link2' rows rows' rows2 count count' count2 at_ bound alike run run'
    by_cases more : at_ < len
    · have below : at_.val < len.val := more
      rw [StackEffect.configure_loop1_eq, ite_eq_left more] at run run'
      obtain ⟨cidr, read, run1⟩ := Library.bind_ok_inv run
      obtain ⟨cidr', read', run1'⟩ := Library.bind_ok_inv run'
      obtain rfl := Library.ok_inj (read.symm.trans read')
      obtain ⟨⟨added, host1⟩, adds, run2⟩ := Library.bind_ok_inv run1
      obtain ⟨⟨added', other1⟩, adds', run2'⟩ := Library.bind_ok_inv run1'
      obtain ⟨rfl, alike1⟩ := alike.add4 StackDriven.ipMem_laws adds adds'
      obtain ⟨⟨host2, rowsA, countA, cidrA⟩, noted, run3⟩ := Library.bind_ok_inv run2
      obtain ⟨⟨other2, rowsB, countB, cidrB⟩, noted', run3'⟩ := Library.bind_ok_inv run2'
      have same : rowsB = rowsA ∧ countB = countA ∧ host2 = host1 ∧ other2 = other1 := by
        cases added' with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at noted noted'
          cases Library.ok_inj noted
          cases Library.ok_inj noted'
          exact ⟨rfl, rfl, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at noted noted'
          obtain ⟨⟨_, _, _⟩, part, noted⟩ := Library.bind_ok_inv noted
          obtain ⟨⟨_, _, _⟩, part', noted'⟩ := Library.bind_ok_inv noted'
          cases Library.ok_inj noted
          cases Library.ok_inj noted'
          by_cases wide : cidr.prefix < 31#u8
          · rw [ite_eq_left wide] at part part'
            obtain ⟨_, slices, part⟩ := Library.bind_ok_inv part
            obtain ⟨_, slices', part'⟩ := Library.bind_ok_inv part'
            obtain rfl := Library.ok_inj (slices.symm.trans slices')
            obtain ⟨⟨_, _⟩, writes, part⟩ := Library.bind_ok_inv part
            obtain ⟨⟨_, _⟩, writes', part'⟩ := Library.bind_ok_inv part'
            cases Library.ok_inj (writes.symm.trans writes')
            cases Library.ok_inj part
            cases Library.ok_inj part'
            exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [ite_eq_right wide] at part part'
            cases Library.ok_inj part
            cases Library.ok_inj part'
            exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same
      obtain ⟨_, _, run3⟩ := Library.bind_ok_inv run3
      obtain ⟨_, _, run3'⟩ := Library.bind_ok_inv run3'
      obtain ⟨_, _, run4⟩ := Library.bind_ok_inv run3
      obtain ⟨_, _, run4'⟩ := Library.bind_ok_inv run3'
      obtain ⟨at1, step, rest⟩ := Library.bind_ok_inv run4
      obtain ⟨at2, step', rest'⟩ := Library.bind_ok_inv run4'
      obtain rfl := Library.ok_inj (step.symm.trans step')
      have one : at1.val = at_.val + 1 := Library.add_val step
      exact ih (at_ := at1) (by omega) alike1 rest rest'
    · rw [StackEffect.configure_loop1_eq, ite_eq_right more] at run run'
      cases Library.ok_inj run
      cases Library.ok_inj run'
      exact ⟨rfl, rfl⟩

/-- With nothing withdrawn, the Link comes back as it was. -/
private theorem ConfigureWithdrawals.none_gone {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} (calls : ConfigureWithdrawals addrs6 now len6 link at_ [] out) :
    out = link := by
  generalize none : ([] : List U128) = gone at calls
  induction calls with
  | done _ => rfl
  | kept _ _ _ _ _ ih => exact ih none
  | withdrawn => cases none

variable {before mid later out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 v6' : Array Cidr6 8#usize}
  {n6 n6' : Usize} {routing routing' : fictionet_layer_ip.given.Routing}

/-- Link holds the broadcasts of the configuration, where it has room for four. -/
private theorem NativeStackConfigureStages.holds_broadcasts
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing mid)
    (room : 4 ≤ stages.linkV4.broadcasts_capacity.val) :
    stages.withBroadcasts.broadcasts_len.val ≤ 4 ∧
      stages.broadcastSlice.val =
        stages.withBroadcasts.ipv4_broadcasts.val.take stages.withBroadcasts.broadcasts_len.val := by
  have few : stages.broadcastSlice.val.length ≤ 4 := by
    have list := prefix_val (values := stages.broadcasts) stages.broadcastPrefix
    rw [list, List.length_take, show stages.broadcasts.val.length = 4 from stages.broadcasts.property]
    omega
  have set := stages.setBroadcasts
  obtain ⟨same, asks, means⟩ := LinkLayerTop.has_ipv4_broadcasts_answers stages.linkV4 stages.broadcastSlice
  obtain rfl := Library.ok_inj (stages.asksBroadcasts.symm.trans asks)
  by_cases holds : stages.sameBroadcasts = true
  · rw [ite_eq_left holds] at set
    rw [← Library.ok_inj set]
    exact means.mp holds
  · rw [ite_eq_right holds] at set
    obtain ⟨size, list, _⟩ := LinkLayerTop.set_ipv4_broadcasts_list set
    refine ⟨by omega, List.ext_getElem? fun place => ?_⟩
    by_cases inside : place < stages.withBroadcasts.broadcasts_len.val
    · rw [List.getElem?_take_of_lt inside, list place inside]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

private theorem taken_alike {host taken : StackHost R MB} {now : U64} {redirect : Option Redirect4}
    (run : Host.take_redirect4 (ipMem R MB) host now = ok (redirect, taken)) :
    taken.address_limits = host.address_limits := by
  rcases take_redirect4_host_readback run with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;> rw [same]

/-- The IPv4 addresses and broadcasts Link holds are those another Link holds. -/
structure SameLink4 (link other : StackDriven.LinkState) : Prop where
  addresses : other.addresses = link.addresses
  count : other.addresses_len = link.addresses_len
  broadcasts : other.ipv4_broadcasts = link.ipv4_broadcasts
  broadcastCount : other.broadcasts_len = link.broadcasts_len

/-- A configuration set `v4`, and Link still holds what it left. Setting `v4` again, with any
routes and IPv6 addresses, asks Link for no IPv4 address and no broadcast: the Link the IPv6
addresses then meet is the one before. -/
theorem NativeStackConfigureStages.link4_unchanged
    (first : NativeStackConfigureStages before v4 n4 v6 n6 routing mid)
    (again : NativeStackConfigureStages later v4 n4 v6' n6' routing' out)
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup)
    (room : 4 ≤ before.link.broadcasts_capacity.val)
    (limits : later.ip.host.address_limits = before.ip.host.address_limits)
    (still : SameLink4 mid.link later.link) : again.withBroadcasts = later.link := by
  obtain ⟨given, few, capacity⟩ := first.held4_given rows distinct
  have lengths := Library.ok_inj (first.length4.symm.trans again.length4)
  obtain ⟨size, broadcasts⟩ := first.holds_broadcasts (by rw [capacity]; exact room)
  -- What the IPv6 stages leave of the Link the IPv4 ones made.
  have rest : SameLink4 first.withBroadcasts mid.link := by
    obtain ⟨native, withdraw, withdrawn⟩ := first.withdraw6
    have kept := (configure_loop2_keeps withdraw).trans (withdrawn ▸ configure_loop3_keeps first.install6)
    rw [first.returned_layers.1]
    exact ⟨kept.2.1, kept.2.2.1, kept.2.2.2.1, kept.2.2.2.2.1⟩
  have set : first.withBroadcasts.addresses = first.linkV4.addresses ∧
      first.withBroadcasts.addresses_len = first.linkV4.addresses_len :=
    first.from_broadcasts (P := fun link => link.addresses = first.linkV4.addresses ∧
      link.addresses_len = first.linkV4.addresses_len) ⟨rfl, rfl⟩ fun _ run =>
      ⟨(set_ipv4_broadcasts_keeps run).2.1, (set_ipv4_broadcasts_keeps run).2.2.1⟩
  have holds : held4 later.link = held4 first.linkV4 := by
    rw [held4, held4, still.addresses, still.count, rest.addresses, rest.count, set.1, set.2]
  have count : later.link.addresses_len.val ≤ 4 := by
    rw [still.count, rest.count, set.2]
    exact few
  have link4 : again.linkV4 = later.link := again.linkV4_same count (by
    rw [← lengths, holds]
    exact given)
  -- The broadcasts are the same list.
  have alike : IpLayerTop.SameAddrs4 (ipMem R MB) { first.hostTaken with v4_len := 0#usize }
      { again.hostTaken with v4_len := 0#usize } :=
    ⟨rfl, (taken_alike again.takeRedirect).trans (limits.trans (taken_alike first.takeRedirect).symm),
      _, _, rfl, rfl, by simp [Slice.length], by simp⟩
  have address4 := again.address4
  rw [← lengths] at address4
  obtain ⟨rows4, count4⟩ := loop1_broadcasts _ (Nat.le_refl _) alike first.address4 address4
  have slices : again.broadcastSlice = first.broadcastSlice := by
    have list := again.broadcastPrefix
    rw [rows4, count4] at list
    exact Library.ok_inj (list.symm.trans first.broadcastPrefix)
  have live : later.link.ipv4_broadcasts.val.take later.link.broadcasts_len.val =
      first.withBroadcasts.ipv4_broadcasts.val.take first.withBroadcasts.broadcasts_len.val := by
    rw [still.broadcasts, still.broadcastCount, rest.broadcasts, rest.broadcastCount]
  obtain ⟨same, asks, means⟩ := LinkLayerTop.has_ipv4_broadcasts_answers again.linkV4 again.broadcastSlice
  obtain rfl := Library.ok_inj (again.asksBroadcasts.symm.trans asks)
  have held : again.sameBroadcasts = true := means.mpr (by
    rw [link4]
    exact ⟨by rw [still.broadcastCount, rest.broadcastCount]; exact size, by
      rw [slices, broadcasts]; exact live.symm⟩)
  have ran := again.setBroadcasts
  rw [ite_eq_left held] at ran
  rw [← Library.ok_inj ran, link4]

/-- The same for the whole Link: where it also holds every IPv6 address given and no other, a
configuration with the addresses of the last one returns it as it was. -/
theorem stack_configure_link_unchanged
    (first : Stack.configure before v4 n4 v6 n6 routing = ok (true, mid))
    (again : Stack.configure later v4 n4 v6 n6 routing' = ok (true, out))
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup)
    (room : 4 ≤ before.link.broadcasts_capacity.val)
    (limits : later.ip.host.address_limits = before.ip.host.address_limits)
    (still : SameLink4 mid.link later.link)
    (rows6 : later.link.nd.own_len.val ≤ 4) (distinct6 : ((heldOwn later.link).map nd.Own.address).Nodup)
    (held6 : ∀ address, address ∈ (heldOwn later.link).map nd.Own.address ↔ address ∈ asked6 v6 n6) :
    out.link = later.link := by
  obtain ⟨first⟩ := Stack_configure_native_stages first
  obtain ⟨again⟩ := Stack_configure_native_stages again
  have link4 := first.link4_unchanged again rows distinct room limits still
  obtain ⟨gone, added, calls⟩ := again.linkCalls
  obtain ⟨_, goneEq, new⟩ := calls.returned_rows rows6 distinct6
  have asked : asked6 v6 again.len6 = asked6 v6 n6 := by
    have count := StackEffect.address_count_val again.length6
    have eight : v6.val.length = 8 := v6.property
    rw [asked6, asked6, count]
    by_cases less : n6.val ≤ 8
    · rw [Nat.min_eq_left less]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have noneGone : gone = [] := by
    rw [goneEq, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro own mem
    have := (held6 own.address).mp (List.mem_map_of_mem mem)
    simp [asked, this]
  have noneAdded : added = [] := List.eq_nil_iff_forall_not_mem.mpr fun address mem =>
    (new address mem).2 ((held6 address).mpr (asked ▸ (new address mem).1))
  subst noneGone noneAdded
  rw [again.returned_layers.1, calls.installs.none_added, calls.withdrawals.none_gone, link4]

#print axioms NativeStackConfigureStages.link4_unchanged
#print axioms stack_configure_link_unchanged

end StackGlue.Poll
