import StackProofs.Top.Glue.PollNativeIpv6ConfigureLinkCapacity

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open IpLayerSix IpLayerSend IpLayerQueue IpLayerWire IpLayerReconfig
open StackEffect.Tx (ipMem linkMem)
open LinkLayerBareIp (OwnAssignedFacts)
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

section Replay

variable {R MB : Usize}

/-- Native table and ICMP facts for explicitly injected Assigned reports. -/
structure SyntheticAssignedTable (entries : List Cidr6) (marked : List U128)
    (ip : StackDriven.IpState R MB) : Prop where
  addresses : ip.host.six.addresses.val.take ip.host.six.len.val = entries
  marks : ip.host.six.assigned.val.take ip.host.six.len.val =
    entries.map (fun cidr => decide (cidr.address ∈ marked))
  preferred : ip.host.six.deprecated.val.take ip.host.six.len.val = List.replicate entries.length false
  held : liveAddrs6 ip = (entries.filter (fun cidr => decide (cidr.address ∈ marked))).take (stackV6Cap ip)
  small : ip.host.six.len.val ≤ 8
  owed : Owes (ipMem R MB) ip.host.icmp []
  count : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max

private theorem assignedFrom_of_marks {six : Configured6} {entries : List Cidr6} {marked : List U128}
    (addresses : six.addresses.val.take six.len.val = entries)
    (marks : six.assigned.val.take six.len.val = entries.map (fun cidr => decide (cidr.address ∈ marked)))
    (preferred : six.deprecated.val.take six.len.val = List.replicate entries.length false) :
    assignedFrom six 0 = entries.filter (fun cidr => decide (cidr.address ∈ marked)) := by
  unfold assignedFrom holdFrom placesOf
  rw [addresses, marks, preferred]
  simp only [List.drop_zero]
  clear addresses marks preferred six
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    by_cases markedEntry : entry.address ∈ marked
    · simpa [List.replicate_succ, markedEntry] using congrArg (List.cons entry) ih
    · simpa [List.replicate_succ, markedEntry] using ih

private theorem synthetic_assigned_step
    {entries : List Cidr6} {marked : List U128} {ip : StackDriven.IpState R MB}
    (ready : SyntheticAssignedTable entries marked ip)
    (laws : MemLaws (ipMem R MB))
    (valid : ∀ cidr ∈ entries, cidr.«prefix».val ≤ 128 ∧
      cidr.address.val / 2 ^ 120 ≠ 255 ∧ cidr.address.val ≠ 0 ∧ cidr.address.val ≠ 1)
    (now : U64) (address : U128) (source : address ∈ entries.map (·.address))
    (fresh : address ∉ marked) :
    ∃ after, Ip.address6 (ipMem R MB) ip now (.Assigned address) = ok after ∧
      SyntheticAssignedTable entries (address :: marked) after ∧
      stackV6Cap after = stackV6Cap ip ∧ after.host.config.mtu = ip.host.config.mtu := by
  obtain ⟨cidr, entry, cidrAddress⟩ := List.mem_map.mp source
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp entry
  have indexBound : index < ip.host.six.len.val := by
    rw [← ready.addresses, List.getElem?_take] at atIndex
    split at atIndex
    · assumption
    · cases atIndex
  have oldAddress : ip.host.six.addresses.val[index]? = some cidr := by
    rw [← List.getElem?_take_of_lt indexBound, ready.addresses]
    exact atIndex
  have oldMark : ip.host.six.assigned.val[index]? = some false := by
    rw [← List.getElem?_take_of_lt indexBound, ready.marks, List.getElem?_map, atIndex]
    simp [cidrAddress, fresh]
  obtain ⟨assigned, after, run, changed, post⟩ :=
    native_address6_assigned_changes ip now address laws ready.small (by rw [ready.addresses]; exact valid)
      ⟨index, indexBound, by rw [oldAddress, Option.map_some, cidrAddress], oldMark⟩ [] ready.owed ready.count
  have marks : assigned.val.take ip.host.six.len.val =
      entries.map (fun cidr => decide (cidr.address ∈ address :: marked)) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_map]
    by_cases bound : j < ip.host.six.len.val
    · rw [ite_eq_left bound, changed, ← List.getElem?_take_of_lt (l := ip.host.six.addresses.val) bound,
        ready.addresses]
      rw [← List.getElem?_take_of_lt (l := ip.host.six.assigned.val) bound, ready.marks, List.getElem?_map]
      cases atEntry : entries[j]? with
      | none => simp
      | some e =>
        by_cases selected : e.address = address <;> simp [selected, bound]
    · rw [ite_eq_right bound, ← ready.addresses, List.getElem?_take, ite_eq_right bound]
      rfl
  let markedTable : Configured6 := { ip.host.six with assigned }
  have markedExact : assignedFrom markedTable 0 =
      entries.filter (fun cidr => decide (cidr.address ∈ address :: marked)) :=
    assignedFrom_of_marks ready.addresses marks ready.preferred
  have assignedExact : assignedFrom after.host.six 0 = assignedFrom markedTable 0 := by
    have shape : after.host.six = { markedTable with changes := after.host.six.changes } := by rw [post.shape]
    rw [shape]
    rfl
  have capacity : stackV6Cap after = stackV6Cap ip := by rw [stackV6Cap, post.shape]; rfl
  have mtu : after.host.config.mtu = ip.host.config.mtu := by rw [post.shape]
  obtain ⟨view, read, _, _, same⟩ := post.addresses
  have viewEq : view = after.host.v6.to_slice := Result.ok_injective read.symm
  have held : liveAddrs6 after =
      (entries.filter (fun cidr => decide (cidr.address ∈ address :: marked))).take (stackV6Cap after) := by
    rw [viewEq] at same
    unfold installedAssigned6 at same
    change after.host.v6.to_slice.val.take after.host.v6_len.val =
      (assignedFrom markedTable 0).take (stackV6Cap ip) at same
    rw [capacity, ← markedExact]
    simpa [liveAddrs6, Array.val_to_slice] using same
  exact ⟨after, run, ⟨by rw [post.shape]; exact ready.addresses, by rw [post.shape]; exact marks,
    by rw [post.shape]; exact ready.preferred, held, by rw [post.shape]; exact ready.small,
    by simpa using post.owes, by rw [post.count]; exact ready.count⟩, capacity, mtu⟩

/-- Replay a list of distinct, explicitly injected native Assigned reports
against the configured table. The native input fold and exact capped held
list are both exposed. -/
theorem native_synthetic_assigned_replay
    {entries : List Cidr6} {marked inputs : List U128} {ip : StackDriven.IpState R MB}
    (ready : SyntheticAssignedTable entries marked ip)
    (laws : MemLaws (ipMem R MB))
    (valid : ∀ cidr ∈ entries, cidr.«prefix».val ≤ 128 ∧
      cidr.address.val / 2 ^ 120 ≠ 255 ∧ cidr.address.val ≠ 0 ∧ cidr.address.val ≠ 1)
    (now : U64) (configured : ∀ address ∈ inputs, address ∈ entries.map (·.address))
    (distinct : inputs.Nodup) (fresh : ∀ address ∈ inputs, address ∉ marked) :
    ∃ after, inputs.foldlM (fun current address => Ip.address6 (ipMem R MB) current now (.Assigned address)) ip =
      ok after ∧ SyntheticAssignedTable entries (inputs.reverse ++ marked) after ∧
      assignedFrom after.host.six 0 =
        entries.filter (fun cidr => decide (cidr.address ∈ inputs.reverse ++ marked)) ∧
      stackV6Cap after = stackV6Cap ip ∧ after.host.config.mtu = ip.host.config.mtu := by
  induction inputs generalizing ip marked with
  | nil =>
    exact ⟨ip, rfl, ready, assignedFrom_of_marks ready.addresses ready.marks ready.preferred, rfl, rfl⟩
  | cons address inputs ih =>
    obtain ⟨next, run, nextTable, nextCapacity, nextMtu⟩ :=
      synthetic_assigned_step ready laws valid now address (configured address (List.mem_cons_self))
        (fresh address (List.mem_cons_self))
    have restFresh : ∀ later ∈ inputs, later ∉ address :: marked := by
      intro later member old
      rcases List.mem_cons.mp old with rfl | old
      · exact (List.nodup_cons.mp distinct).1 member
      · exact fresh later (List.mem_cons_of_mem _ member) old
    obtain ⟨after, folded, table, assigned, capacity, mtu⟩ :=
      ih nextTable (fun later member => configured later (List.mem_cons_of_mem _ member))
        (List.nodup_cons.mp distinct).2 restFresh
    refine ⟨after, ?_, ?_, ?_, capacity.trans nextCapacity, mtu.trans nextMtu⟩
    · simp only [List.foldlM_cons, run, bind_tc_ok]
      exact folded
    · simpa [List.reverse_cons, List.append_assoc] using table
    · simpa [List.reverse_cons, List.append_assoc] using assigned

end Replay

/-- Five distinct IPv6 entries used for the standalone native capacity contrast. -/
def syntheticFiveIpv6Entries : List Cidr6 :=
  [⟨2#u128, 128#u8⟩, ⟨3#u128, 128#u8⟩, ⟨4#u128, 128#u8⟩, ⟨5#u128, 128#u8⟩, ⟨6#u128, 128#u8⟩]

def syntheticFiveIpv6Table : Array Cidr6 8#usize :=
  Array.make 8#usize (syntheticFiveIpv6Entries ++ List.replicate 3 NO_CIDR6) (by decide)

private theorem synthetic_five_ipv6_entries_valid :
    ∀ cidr ∈ syntheticFiveIpv6Entries, cidr.«prefix».val ≤ 128 ∧
      cidr.address.val / 2 ^ 120 ≠ 255 ∧ cidr.address.val ≠ 0 ∧ cidr.address.val ≠ 1 := by
  intro cidr inTable
  simp only [syntheticFiveIpv6Entries, List.mem_cons, List.mem_nil_iff, or_false] at inTable
  rcases inTable with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Five direct synthetic Assigned reports, starting at the exact native
configuration result, mark all five configured entries. Native IP holds only
the first four. Its returned table refutes the uncapped SixRel. -/
theorem native_five_ipv6_synthetic_assigned_after_configure {R MB : Usize}
    {before configured : Stack R MB} (now : U64)
    (config : NativeIpv6OnlyConfigure before configured syntheticFiveIpv6Table 5#usize)
    (capacity : stackV6Cap before.ip = 4) :
    ∃ after,
      (syntheticFiveIpv6Entries.map (·.address)).foldlM
        (fun ip address => Ip.address6 (ipMem R MB) ip now (.Assigned address)) configured.ip = ok after ∧
      assignedFrom after.host.six 0 = syntheticFiveIpv6Entries ∧
      liveAddrs6 after = syntheticFiveIpv6Entries.take 4 ∧
      after.host.config.mtu = before.ip.host.config.mtu ∧
      ¬ ∃ q, SixRel after.host.six (liveAddresses6 after) after.host.config.gateway6 q := by
  let entries := syntheticFiveIpv6Entries
  let inputs := entries.map (·.address)
  have initial : SyntheticAssignedTable entries [] configured.ip := by
    refine ⟨?_, ?_, ?_, ?_, config.bounds.sixLen, config.owed, config.bounds.icmpCountHalf⟩
    · rw [config.tableLength, config.table]
      rfl
    · rw [config.tableLength, config.assigned]
      rfl
    · rw [config.tableLength, config.deprecated]
      rfl
    · simp [config.held, entries, syntheticFiveIpv6Entries]
  have inputNodup : inputs.Nodup := by
    change ([2#u128, 3#u128, 4#u128, 5#u128, 6#u128] : List U128).Nodup
    simp
  obtain ⟨after, run, table, assigned, capacity', mtu⟩ :=
    native_synthetic_assigned_replay initial config.bounds.memLaws synthetic_five_ipv6_entries_valid now
      (inputs := inputs) (fun _ member => member) inputNodup (by simp)
  have allMarked : entries.filter (fun cidr => decide (cidr.address ∈ inputs.reverse ++ [])) = entries := rfl
  rw [allMarked] at assigned
  have capBefore : stackV6Cap configured.ip = 4 := by
    unfold stackV6Cap
    rw [config.limit]
    exact capacity
  have held : liveAddrs6 after = entries.take 4 := by
    rw [table.held, allMarked, capacity', capBefore]
  refine ⟨after, run, assigned, held, mtu.trans config.mtu, ?_⟩
  rintro ⟨q, full⟩
  have asg := assigned_configuredOf after.host.six q full.configured
  have eq := full.held.symm.trans (full.held_assigned.trans asg)
  have lengths := congrArg List.length eq
  rw [held, assigned, List.length_map, List.length_map] at lengths
  exact (by decide : entries.length.min 4 ≠ entries.length) (by simpa using lengths)

/-- At 1500 octets, the fresh native stack accepts all five configured CIDRs,
and the reached Link owns the first four. A fresh fifth native Link request
returns the identical state. The five Assigned inputs below are synthetic
direct calls to IP. After them, IP records five assigned entries and holds the
first four, which refutes the uncapped IPv6 address relation. -/
theorem native_high_mtu_configure_then_synthetic_five_assigned
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : U64) :
    ∃ (cold configured : Stack 7172#usize 6000#usize) (after : StackDriven.IpState 7172#usize 6000#usize),
      Stack.new 7172#usize 6000#usize .Ip (Array.repeat 6#usize 0#u8) 1500#usize sources ipv4Ids now =
        ok (some cold) ∧
      NativeIpv6OnlyConfigure cold configured fiveStaticIpv6Table 5#usize ∧
      nativeLinkOwnAddresses configured.link = [2#u128, 3#u128, 4#u128, 5#u128] ∧
      (∀ i < configured.link.nd.own_len.val, ∀ entry, configured.link.nd.own.val[i]? = some entry →
        OwnAssignedFacts entry) ∧
      fictionet_layer_link.discovery.Link.request linkMem configured.link cold.last_now
        (.Install 6#u128 false none none) = ok configured.link ∧
      (syntheticFiveIpv6Entries.map (·.address)).foldlM
        (fun ip address => Ip.address6 (ipMem 7172#usize 6000#usize) ip now (.Assigned address))
        configured.ip = ok after ∧
      after.host.config.mtu = 1500#usize ∧
      assignedFrom after.host.six 0 = syntheticFiveIpv6Entries ∧
      liveAddrs6 after = syntheticFiveIpv6Entries.take 4 ∧
      ¬ ∃ q, SixRel after.host.six (liveAddresses6 after) after.host.config.gateway6 q := by
  obtain ⟨cold, configured, started, configuredNative, owned, ownedAssigned, fifth⟩ :=
    native_1500_configure_five_static_ipv6 sources ipv4Ids now
  have fresh := native_contrast_fresh_stack sources ipv4Ids now 1500#usize (by decide) started
  have sameTable : fiveStaticIpv6Table = syntheticFiveIpv6Table := rfl
  have config : NativeIpv6OnlyConfigure cold configured syntheticFiveIpv6Table 5#usize := by
    rw [← sameTable]
    exact configuredNative
  obtain ⟨after, run, assigned, held, mtu, noSixRel⟩ :=
    native_five_ipv6_synthetic_assigned_after_configure now config fresh.capacity
  exact ⟨cold, configured, after, started, configuredNative, owned, ownedAssigned, fifth, run,
    mtu.trans fresh.ipMtu, assigned, held, noSixRel⟩

#print axioms native_synthetic_assigned_replay
#print axioms native_five_ipv6_synthetic_assigned_after_configure
#print axioms native_high_mtu_configure_then_synthetic_five_assigned

end StackGlue.Poll
