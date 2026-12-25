import IpLayer.Top.HostAddresses
import LinkLayer.Top.Address4
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.HasIpv4Broadcasts
import LinkLayer.Top.Install
import StackProofs.Effect.AddressCount
import StackProofs.Effect.ArrayPrefix
import StackProofs.Top.Glue.PollConfigureHeld4
import StackProofs.Top.Glue.PollConfigureLinkHeld
import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext

/-! # Link holds what the last accepted configuration gave it

`LinkGiven link a`: Link holds the IPv4 addresses of `a`, the broadcasts of their networks, and exactly the IPv6 addresses
of `a`. An
accepted configuration makes it so (`gives`). It sets the broadcasts only where Link holds others (`broadcasts_new`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (linkMem)
open LinkLayerForm LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The addresses of the IPv6 rows Link holds. -/
def heldAddrs6 (link : StackDriven.LinkState) : List U128 := (heldOwn link).map nd.Own.address

/-- Link holds the IPv4 addresses of `a`, each once, and the broadcasts of their networks, both in order, and the IPv6
addresses of `a` and no other. -/
structure LinkGiven (link : StackDriven.LinkState) (a : iface.Addressing) : Prop where
  addrs4 : LinkAddress4.held4 link = ((requested4 a).map Cidr4.address).eraseDups
  broadcasts : (link.ipv4_broadcasts.val.take link.broadcasts_len.val).map (·.bv) = directedOf (requested4 a)
  addrs6 : ∀ x, x ∈ heldAddrs6 link ↔ x ∈ (requested6 a).map Cidr6.address

theorem LinkGiven.distinct {link : StackDriven.LinkState} {a : iface.Addressing} (given : LinkGiven link a) :
    (LinkAddress4.held4 link).Nodup :=
  given.addrs4 ▸ eraseDups_nodup _ _ le_rfl

/-- What a configuration finds in a stack that calls lead to: four places for each kind of address, and the messages
IP owes. -/
structure TablesReady {R MB : Usize} (s : Stack R MB) : Prop where
  called : LinkCalled 4#usize False s.link
  rows : s.link.addresses_len.val ≤ 4
  distinct : (LinkAddress4.held4 s.link).Nodup
  held : s.link.broadcasts_len.val ≤ 4
  places : 4 ≤ s.link.broadcasts_capacity.val
  bounds : IpLiveBounds s.ip 68
  four : room4 s.ip = 4
  owed : ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) s.ip.host.icmp frames

/-- The tables have a place for each address of `a`, and Link carries IPv6 when it has one. -/
structure FitsTables (link : StackDriven.LinkState) (a : iface.Addressing) : Prop where
  four : a.n4.val ≤ 4
  six : a.n6.val ≤ 4
  on : 0 < a.n6.val → 1280 ≤ link.device_mtu.val

section Installs

variable {link next : StackDriven.LinkState}

/-- `own_place` answers the length of the table exactly for an address Link does not hold. -/
private theorem own_place_missing (called : LinkCalled 4#usize False link) {address : U128} {slot : Usize}
    (place : nd.Nd.own_place linkMem link.nd address = ok slot) :
    slot = link.nd.own_len ↔ address ∉ heldAddrs6 link := by
  obtain ⟨_, post⟩ := LinkLayerNdCore.own_place_spec link.nd address called.ready.1.own_len
  obtain rfl := Library.ok_inj (place.symm.trans post.run)
  constructor
  · rintro rfl held
    obtain ⟨own, mem, same⟩ := List.mem_map.mp held
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
    simp only [heldOwn, List.length_take, lt_min_iff] at inside
    refine post.before i inside.1 ?_
    simpa [heldOwn, List.getElem?_eq_getElem inside.2] using same
  · intro absent
    by_contra other
    have inside : _ < link.nd.own_len.val := lt_of_le_of_ne post.le fun same => other (UScalar.eq_of_val_eq same)
    obtain ⟨own, here, rfl⟩ := post.found inside
    rw [← List.getElem?_take_of_lt inside] at here
    exact absent (List.mem_map_of_mem (List.mem_of_getElem? here))

/-- An install of an address a host may hold, with a place free, puts it behind the others. -/
private theorem request_install_held (called : LinkCalled 4#usize False link) {now : U64} {address : U128}
    (on : 1280 ≤ link.device_mtu.val) (usable : 1 < address.val ∧ address.val / 2 ^ 120 ≠ 0xff)
    (absent : address ∉ heldAddrs6 link) (room : (heldOwn link).length < 4)
    (ran : discovery.Link.request linkMem link now (.Install address false none none) = ok next) :
    heldAddrs6 next = heldAddrs6 link ++ [address] := by
  obtain ⟨_, again, installed⟩ := called.requested now (.Install address false none none)
  obtain rfl := Library.ok_inj (ran.symm.trans again)
  have others : (heldOwn link).filter (fun row => row.address != address) = heldOwn link :=
    List.filter_eq_self.mpr fun row mem => bne_iff_ne.mpr fun same => absent (same ▸ List.mem_map_of_mem mem)
  rcases installed.rows with ⟨_, _, row, new, rows⟩ | ⟨refused | full, _⟩
  · have rows : heldOwn next = _ := rows.trans (congrArg (· ++ [row]) others)
    rw [heldAddrs6, rows, List.map_append, List.map_singleton, new.1, heldAddrs6]
  · exact absurd ⟨on, usable⟩ refused
  · exact absurd (others ▸ full : 4 ≤ (heldOwn link).length) (by omega)

private theorem request_mtu (called : LinkCalled 4#usize False link) {now : U64}
    {request : fictionet_interface_packets.AddressRequest}
    (ran : discovery.Link.request linkMem link now request = ok next) : next.device_mtu = link.device_mtu := by
  obtain ⟨_, again, left⟩ := called.requested now request
  obtain rfl := Library.ok_inj (ran.symm.trans again)
  rcases request with ⟨_, _, _ | _, _ | _⟩ | _
  case Install.none.none | Withdraw => exact left.device_mtu
  all_goals exact congrArg Link.device_mtu left

/-- The installs of a configuration leave Link with every address asked for, and no other. -/
private theorem ConfigureInstalls.holds {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {out : StackDriven.LinkState} {added : List U128} (calls : ConfigureInstalls addrs6 now len6 link j added out)
    (called : LinkCalled 4#usize False link) (few : (asked6 addrs6 len6).length ≤ 4)
    (good : ∀ x ∈ asked6 addrs6 len6, 1280 ≤ link.device_mtu.val ∧ 1 < x.val ∧ x.val / 2 ^ 120 ≠ 0xff)
    (within : heldAddrs6 link ⊆ asked6 addrs6 len6)
    (passed : (asked6 addrs6 len6).take j.val ⊆ heldAddrs6 link) (x : U128) :
    x ∈ heldAddrs6 out ↔ x ∈ asked6 addrs6 len6 := by
  have round {j next : Usize} {cidr : Cidr6} (more : j < len6) (read : Array.index_usize addrs6 j = ok cidr)
      (step : j + 1#usize = ok next) :
      (asked6 addrs6 len6).take next.val = (asked6 addrs6 len6).take j.val ++ [cidr.address] ∧
        cidr.address ∈ asked6 addrs6 len6 := by
    have here := index_usize_read read
    rw [← List.getElem?_take_of_lt (show j.val < len6.val from more)] at here
    have here : (asked6 addrs6 len6)[j.val]? = some cidr.address := by rw [asked6, List.getElem?_map, here]; rfl
    exact ⟨by rw [Library.add_val step]; simp [List.take_add_one, here], List.mem_of_getElem? here⟩
  induction calls with
  | done last =>
    refine ⟨fun mem => within mem, fun mem => passed ?_⟩
    rwa [asked6, ← List.map_take, List.take_take, Nat.min_eq_right (Nat.le_of_not_lt last)]
  | held more read place found step rest ih =>
    refine ih called good within ?_
    rw [(round more read step).1]
    exact List.append_subset.mpr ⟨passed, by simpa using (own_place_missing called place).not.mp found⟩
  | @installed link after out j next cidr added more read missing call step rest ih =>
    obtain ⟨front, wanted⟩ := round more read step
    have absent := (own_place_missing called missing).mp rfl
    have grown : heldAddrs6 link ++ [cidr.address] ⊆ asked6 addrs6 len6 :=
      List.append_subset.mpr ⟨within, by simpa using wanted⟩
    have room : (heldAddrs6 link ++ [cidr.address]).length ≤ 4 :=
      (List.Nodup.subperm (List.nodup_append_comm.mp (List.nodup_cons.mpr ⟨absent, called.ready.1.own_distinct⟩))
        grown).length_le.trans few
    have rows := request_install_held called (good _ wanted).1 (good _ wanted).2 absent
      (by simpa [heldAddrs6] using room) call
    refine ih (called.request call) (request_mtu called call ▸ good) ?_ ?_ <;> rw [rows]
    · exact grown
    · rw [front]
      exact List.append_subset.mpr ⟨fun x mem => List.mem_append_left _ (passed mem), List.subset_append_right _ _⟩

end Installs

variable {R MB : Usize} {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize}
  {n6 : Usize} {routing : given.Routing}

theorem NativeStackConfigureStages.asked6_eq
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    asked6 v6 stages.len6 = (v6.val.take n6.val).map Cidr6.address := by
  rw [asked6, StackEffect.address_count_take v6 stages.length6]

private theorem NativeStackConfigureStages.good6 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    ∀ x ∈ asked6 v6 stages.len6, 1 < x.val ∧ x.val / 2 ^ 120 ≠ 0xff := by
  intro x asked
  obtain ⟨c, mem, rfl⟩ := List.mem_map.mp asked
  obtain ⟨_, asks, means⟩ := IpLayerTop.addrs_valid_answers (StackEffect.Tx.ipMem R MB) stages.valid4 stages.valid6
  obtain rfl := Library.ok_inj (stages.valid.symm.trans asks)
  have good := means.not.mp (by decide)
  rw [StackEffect.prefix_val stages.prefix6] at good
  have good : ¬ IpLayerTop.NotForHosts6 c := fun bad => good (.inr ⟨c, mem, bad⟩)
  simp only [IpLayerTop.NotForHosts6] at good
  omega

/-- The IPv4 addresses asked for leave Link's broadcasts and its MTU alone. -/
private theorem NativeStackConfigureStages.after_address4
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (called : LinkCalled 4#usize False before.link) :
    LinkCalled 4#usize False stages.linkV4 ∧ stages.linkV4.ipv4_broadcasts = before.link.ipv4_broadcasts ∧
      stages.linkV4.broadcasts_len = before.link.broadcasts_len ∧
      stages.linkV4.broadcasts_capacity = before.link.broadcasts_capacity ∧
      stages.linkV4.device_mtu = before.link.device_mtu := by
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  have clears : LinkAddress4Run before.link stages.linkKept4 := cleared ▸ configure_loop0_calls clear
  let Left := fun link : StackDriven.LinkState => LinkCalled 4#usize False link ∧
    link.ipv4_broadcasts = before.link.ipv4_broadcasts ∧ link.broadcasts_len = before.link.broadcasts_len ∧
    link.broadcasts_capacity = before.link.broadcasts_capacity ∧ link.device_mtu = before.link.device_mtu
  have one : ∀ {link next : StackDriven.LinkState} {request : fictionet_interface_packets.Address4Request},
      Left link → Link.address4 linkMem link request = ok next → Left next :=
    fun left ran => ⟨left.1.address4 ran, by rw [LinkAddress4.address4_frame _ ran]; exact left.2⟩
  exact (configure_loop1_calls stages.address4).keeps one (clears.keeps one ⟨called, rfl, rfl, rfl, rfl⟩)

/-- The broadcasts of a configuration are those of all the networks asked for. -/
theorem NativeStackConfigureStages.broadcasts_asked
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (ready : TablesReady before)
    (fits : FitsTables before.link ⟨v4, n4, v6, n6, routing⟩) :
    stages.broadcastSlice.val.map (·.bv) = directedOf (v4.val.take n4.val) := by
  rw [(stages.ip_holds4 ready.bounds).2,
    List.take_of_length_le ((List.length_take_le _ _).trans (fits.four.trans_eq ready.four.symm))]

/-- Link's answer to whether it holds the broadcasts asked for already. -/
private theorem NativeStackConfigureStages.sameBroadcasts_iff
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.sameBroadcasts = true ↔ stages.linkV4.broadcasts_len.val ≤ 4 ∧
      stages.broadcastSlice.val = stages.linkV4.ipv4_broadcasts.val.take stages.linkV4.broadcasts_len.val := by
  obtain ⟨_, asks, means⟩ := has_ipv4_broadcasts_answers stages.linkV4 stages.broadcastSlice
  obtain rfl := Library.ok_inj (stages.asksBroadcasts.symm.trans asks)
  exact means

theorem NativeStackConfigureStages.broadcasts_fit (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.broadcastSlice.val.length ≤ 4 := by
  rw [StackEffect.prefix_val stages.broadcastPrefix]
  exact (List.length_take_le' _ _).trans stages.broadcasts.property.le

/-- Link holds the broadcasts of a configuration, when it has the places. -/
private theorem NativeStackConfigureStages.after_broadcasts
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (called : LinkCalled 4#usize False before.link)
    (places : 4 ≤ before.link.broadcasts_capacity.val) :
    LinkCalled 4#usize False stages.withBroadcasts ∧ stages.withBroadcasts.device_mtu = before.link.device_mtu ∧
      stages.withBroadcasts.ipv4_broadcasts.val.take stages.withBroadcasts.broadcasts_len.val =
        stages.broadcastSlice.val := by
  obtain ⟨called, -, -, capacity, mtu⟩ := stages.after_address4 called
  have ran := stages.setBroadcasts
  split at ran
  next same =>
    rw [← Library.ok_inj ran]
    exact ⟨called, mtu, (stages.sameBroadcasts_iff.mp same).2.symm⟩
  next =>
    refine ⟨called.set_ipv4_broadcasts ran, by rw [set_ipv4_broadcasts_frame ran]; exact mtu, ?_⟩
    obtain ⟨length, front, -⟩ := set_ipv4_broadcasts_list ran
    have four := stages.broadcasts_fit
    rw [capacity] at length
    have all : stages.withBroadcasts.broadcasts_len.val = stages.broadcastSlice.val.length := by omega
    refine List.ext_getElem? fun i => ?_
    by_cases inside : i < stages.withBroadcasts.broadcasts_len.val
    · rw [List.getElem?_take_of_lt inside, front i inside]
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem eraseDups_length_le (l : List U32) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons]
    exact Nat.succ_le_succ ((eraseDups_length_le _).trans (List.length_filter_le _ _))
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Link is asked for each IPv4 address of the request once. -/
theorem NativeStackConfigureStages.installs4_eq
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    installs4 v4 stages.len4 0#usize = ((v4.val.take n4.val).map Cidr4.address).eraseDups := by
  simp [installs4, asked4, StackEffect.address_count_take v4 stages.length4]

/-- Link holds the IPv4 addresses of a configuration, when it has the places. -/
private theorem NativeStackConfigureStages.gives4
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (ready : TablesReady before)
    (four : n4.val ≤ 4) : LinkAddress4.held4 out.link = ((v4.val.take n4.val).map Cidr4.address).eraseDups := by
  rw [stages.holds_given ready.rows ready.distinct, stages.installs4_eq]
  rw [stages.installs4_eq]
  exact (eraseDups_length_le _).trans (by simp; omega)

/-- **An accepted configuration gives Link what it asks for.** -/
theorem NativeStackConfigureStages.gives (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (ready : TablesReady before)
    (fits : FitsTables before.link ⟨v4, n4, v6, n6, routing⟩) : LinkGiven out.link ⟨v4, n4, v6, n6, routing⟩ := by
  obtain ⟨_, _, calls⟩ := stages.linkCalls
  obtain ⟨called, mtu, list⟩ := stages.after_broadcasts ready.called ready.places
  have one : ∀ {link next now} {request : fictionet_interface_packets.AddressRequest},
      LinkRequest6Keeps stages.withBroadcasts link → discovery.Link.request linkMem link now request = ok next →
      LinkRequest6Keeps stages.withBroadcasts next := fun kept ran => kept.trans (request6_keeps ran)
  have kept := calls.installs.keeps one (calls.withdrawals.keeps one (.refl _))
  obtain ⟨called', mtu'⟩ := calls.withdrawals.keeps
    (P := fun link => LinkCalled 4#usize False link ∧ link.device_mtu = before.link.device_mtu)
    (fun left ran => ⟨left.1.request ran, (request_mtu left.1 ran).trans left.2⟩) ⟨called, mtu⟩
  obtain ⟨rows, -, -⟩ := calls.withdrawals.heldOwn_eq called.ready.1.own_len called.ready.1.own_distinct
  have addrs4 := stages.gives4 ready fits.four
  rw [stages.returned_layers.1] at addrs4 ⊢
  refine ⟨addrs4, ?_, fun x => (calls.installs.holds called' ?_ (fun x mem => ⟨?_, stages.good6 x mem⟩) ?_ (by simp) x).trans
    (by rw [stages.asked6_eq]; rfl)⟩
  · rw [kept.2.2.2.1, kept.2.2.2.2.1, list]
    exact stages.broadcasts_asked ready fits
  · rw [stages.asked6_eq, List.length_map]
    exact (List.length_take_le _ _).trans fits.six
  · rw [mtu']
    refine fits.on (Nat.pos_of_ne_zero fun none => ?_)
    rw [stages.asked6_eq, none] at mem
    simp at mem
  · intro x held
    obtain ⟨own, mem, rfl⟩ := List.mem_map.mp held
    rw [rows] at mem
    simpa using (List.mem_filter.mp mem).2

/-- **A configuration sets the broadcasts only where Link holds others.** -/
theorem NativeStackConfigureStages.broadcasts_new (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (ready : TablesReady before)
    (fits : FitsTables before.link ⟨v4, n4, v6, n6, routing⟩) (sets : stages.sameBroadcasts = false) :
    (before.link.ipv4_broadcasts.val.take before.link.broadcasts_len.val).map (·.bv) ≠
      directedOf (v4.val.take n4.val) := by
  intro same
  obtain ⟨-, list, count, -, -⟩ := stages.after_address4 ready.called
  have injective : Function.Injective (fun x : U32 => x.bv) := fun x y same => (UScalar.eq_equiv_bv_eq x y).mpr same
  refine Bool.eq_false_iff.mp sets (stages.sameBroadcasts_iff.mpr ?_)
  rw [list, count]
  exact ⟨ready.held, injective.list_map ((stages.broadcasts_asked ready fits).trans same.symm)⟩

/-- A configuration leaves Link's MTU alone. -/
theorem stack_configure_device_mtu (ran : Stack.configure before v4 n4 v6 n6 routing = ok (true, out))
    (called : LinkCalled 4#usize False before.link) : out.link.device_mtu = before.link.device_mtu :=
  (stack_configure_keeps_link (P := fun link => LinkCalled 4#usize False link ∧ link.device_mtu = before.link.device_mtu)
    (fun left ran => ⟨left.1.address4 ran, by rw [LinkAddress4.address4_frame _ ran]; exact left.2⟩)
    (fun left ran => ⟨left.1.set_ipv4_broadcasts ran, by rw [set_ipv4_broadcasts_frame ran]; exact left.2⟩)
    (fun left ran => ⟨left.1.request ran, (request_mtu left.1 ran).trans left.2⟩) ran ⟨called, rfl⟩).2

#print axioms NativeStackConfigureStages.gives
#print axioms NativeStackConfigureStages.broadcasts_new

end StackGlue.Poll
