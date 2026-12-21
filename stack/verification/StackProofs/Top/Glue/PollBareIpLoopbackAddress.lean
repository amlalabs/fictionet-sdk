import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollStandardStackCopy
import IpLayer.Top.Given.Split
import IpLayer.Top.Given.Routing

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A single IPv4 host address for the bare-IP loopback exchange. -/
def bareIpLoopbackCidr : Cidr4 := ⟨3221225985#u32, 32#u8⟩

private def addr4Slice : Slice Cidr4 := Slice.from [bareIpLoopbackCidr] (by scalar_tac)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem addr4_size : addr4Slice.len = 1#usize := rfl

private theorem addr4_head : Slice.index_usize addr4Slice 0#usize = ok bareIpLoopbackCidr := by
  obtain ⟨x, read, get⟩ := Library.ok_of_spec (Slice.index_usize_spec addr4Slice 0#usize (by decide))
  have correct : x = bareIpLoopbackCidr := get
  rwa [correct] at read

theorem bare_ip_loopback_addr4_first_byte :
    (bareIpLoopbackCidr.address >>> 24#i32 : Result U32) = ok 192#u32 := by
  obtain ⟨x, run, value, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec bareIpLoopbackCidr.address 24#i32 (by decide) (by decide))
  have exactByte : x = 192#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
  rwa [exactByte] at run

theorem bare_ip_loopback_addr4_top_nibble :
    (bareIpLoopbackCidr.address >>> 28#i32 : Result U32) = ok 12#u32 := by
  obtain ⟨x, run, value, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec bareIpLoopbackCidr.address 28#i32 (by decide) (by decide))
  have exactNibble : x = 12#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
  rwa [exactNibble] at run

private theorem addr4_loop_done : Ip.addrs_valid_loop0 addr4Slice true 1#usize = ok true := by
  rw [Ip.addrs_valid_loop0]
  simp [addr4_size]

private theorem check_broadcasts :
    Ip.addrs_valid_loop0_loop0 addr4Slice true bareIpLoopbackCidr.address 0#usize = ok true := by
  have done : Ip.addrs_valid_loop0_loop0 addr4Slice true bareIpLoopbackCidr.address 1#usize = ok true := by
    rw [Ip.addrs_valid_loop0_loop0]
    simp [addr4_size]
  rw [Ip.addrs_valid_loop0_loop0]
  simp only [addr4_size, show (0#usize : Usize) < 1#usize by decide, decide_true, Bool.and_true, ↓reduceIte,
    addr4_head, Std.bind_ok, show ¬ bareIpLoopbackCidr.prefix < 31#u8 by decide,
    StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, done]

private theorem addr4_valid (R MB : Usize) :
    Ip.addrs_valid (ipMem R MB) addr4Slice (initEmptySlice Cidr6) = ok true := by
  have first : Ip.addrs_valid_loop0 addr4Slice true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0]
    simp only [addr4_size, show (0#usize : Usize) < 1#usize by decide, decide_true, Bool.and_true,
      ↓reduceIte, addr4_head, Std.bind_ok, bare_ip_loopback_addr4_first_byte,
      show ¬ bareIpLoopbackCidr.prefix > 32#u8 by decide,
      show (192#u32 : U32) ≠ 0#u32 by decide, show (192#u32 : U32) ≠ 127#u32 by decide,
      show ¬ (192#u32 : U32) ≥ 224#u32 by decide, decide_false, Bool.or_self, Bool.false_eq_true,
      show ¬ bareIpLoopbackCidr.prefix < 31#u8 by decide,
      check_broadcasts, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, addr4_loop_done]
  unfold Ip.addrs_valid
  apply thenOk first
  rw [Ip.addrs_valid_loop1]
  simp [initEmptySlice, Slice.len, Slice.from_val]

private def cidrs : Array Cidr4 8#usize :=
  Array.make 8#usize [bareIpLoopbackCidr, NO_CIDR4, NO_CIDR4, NO_CIDR4, NO_CIDR4, NO_CIDR4, NO_CIDR4, NO_CIDR4]
    (by decide)

/-- One local IPv4 host address and empty route and IPv6 lists for the
bare-IP loopback exchange: what the interface's `set_ip_addrs` makes of `bareIpLoopbackCidrs`. -/
def bareIpLoopbackAddressing : iface.Addressing :=
  { iface.Addressing.NONE with v4 := cidrs, n4 := 1#usize }

/-- The bare-IP loopback's one address, `192.0.2.1/32`, as `set_ip_addrs` takes it. -/
def bareIpLoopbackCidrs : Slice fictionet_layer_ip.given.GivenCidr :=
  Slice.from [⟨.V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)), 32#u8⟩] (by scalar_tac)

private theorem cidrs_list_val : bareIpLoopbackCidrs.val =
    [⟨.V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)), 32#u8⟩] := by
  simp [bareIpLoopbackCidrs]

private theorem cidrs_list_length : bareIpLoopbackCidrs.length = 1 := by
  simp [Slice.length, cidrs_list_val]

/-- `GivenAddrs.of` keeps the one address and `split` makes exactly the IPv4 and IPv6 places of
`bareIpLoopbackAddressing`. -/
theorem bare_ip_loopback_cidrs_split :
    ∃ a, fictionet_layer_ip.given.GivenAddrs.of bareIpLoopbackCidrs = ok (some a) ∧ a.len.val ≤ 8 ∧
      fictionet_layer_ip.given.GivenAddrs.split a =
        ok (bareIpLoopbackAddressing.v4, 1#usize, bareIpLoopbackAddressing.v6, 0#usize) := by
  obtain ⟨a, of, len, list⟩ := (IpGiven.given_addrs_of_spec bareIpLoopbackCidrs).2 (by rw [cidrs_list_length]; decide)
  have small : a.len.val ≤ 8 := by rw [len, cidrs_list_length]; decide
  obtain ⟨v4, n4, v6, n6, split, take4, drop4, count4, take6, drop6, count6⟩ :=
    IpGiven.given_addrs_split_spec a small
  have address : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)) =
      bareIpLoopbackCidr.address := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  have fours : IpGiven.fours a.list = [bareIpLoopbackCidr] := by
    rw [list, cidrs_list_val]
    simp only [IpGiven.fours, List.filterMap_cons, List.filterMap_nil, address]
    rfl
  have sixes : IpGiven.sixes a.list = [] := by
    rw [list, cidrs_list_val]
    rfl
  have one : n4 = 1#usize := UScalar.eq_of_val_eq (by rw [count4, fours]; rfl)
  have none : n6 = 0#usize := UScalar.eq_of_val_eq (by rw [count6, sixes]; rfl)
  subst one none
  have rest4 : ∀ c ∈ v4.val.drop 1, c = NO_CIDR4 := drop4
  have rest6 : ∀ c ∈ v6.val.drop 0, c = NO_CIDR6 := drop6
  have eq4 : v4 = bareIpLoopbackAddressing.v4 := by
    apply Std.Array.ext
    have whole := List.take_append_drop 1 v4.val
    have size : (v4.val.drop 1).length = 7 := by simp
    have first : v4.val.take 1 = [bareIpLoopbackCidr] := fours ▸ take4
    rw [first, List.eq_replicate_iff.mpr ⟨size, rest4⟩] at whole
    rw [← whole]
    rfl
  have eq6 : v6 = bareIpLoopbackAddressing.v6 := by
    apply Std.Array.ext
    have size : (v6.val.drop 0).length = 8 := by simp
    have all := List.eq_replicate_iff.mpr ⟨size, rest6⟩
    rw [List.drop_zero] at all
    rw [all]
    simp [bareIpLoopbackAddressing, iface.Addressing.NONE]
  rw [eq4, eq6] at split
  exact ⟨a, of, small, split⟩

/-- An interface that has no routes given and accepts `bareIpLoopbackAddressing` accepts
`bareIpLoopbackCidrs` from `set_ip_addrs`, as that `configure` with the list kept beside it. -/
theorem bare_ip_loopback_set_ip_addrs {R MB : Usize} {s mid : iface.InterfaceOf R MB}
    (given : s.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE)
    (configured : iface.InterfaceOf.configure s bareIpLoopbackAddressing = ok (true, mid)) :
    ∃ a, iface.InterfaceOf.set_ip_addrs s bareIpLoopbackCidrs =
      ok (true, { mid with cx := { mid.cx with given_addrs := a } }) := by
  obtain ⟨a, of, small, split⟩ := bare_ip_loopback_cidrs_split
  have routing : fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes a =
      ok fictionet_layer_ip.given.Routing.NONE := by
    rw [IpGiven.given_routes_routing_spec _ a (by rw [given]; simp [fictionet_layer_ip.given.GivenRoutes.NONE]) small, given]
    simp [fictionet_layer_ip.given.GivenRoutes.list, fictionet_layer_ip.given.GivenRoutes.NONE]
  refine ⟨a, ?_⟩
  unfold iface.InterfaceOf.set_ip_addrs
  rw [of, Std.bind_ok]
  simp only [split, routing, Std.bind_ok]
  have shape : iface.Addressing.mk bareIpLoopbackAddressing.v4 1#usize bareIpLoopbackAddressing.v6 0#usize
      fictionet_layer_ip.given.Routing.NONE = bareIpLoopbackAddressing := by
    unfold bareIpLoopbackAddressing iface.Addressing.NONE; rfl
  change (do
    let (b, self1) ← iface.InterfaceOf.configure s (iface.Addressing.mk bareIpLoopbackAddressing.v4 1#usize
      bareIpLoopbackAddressing.v6 0#usize fictionet_layer_ip.given.Routing.NONE)
    if b = true then ok (true, { self1 with cx := { self1.cx with given_addrs := a } })
    else ok (false, self1)) = _
  rw [shape, configured]
  simp

/-- `InterfaceOf.new` gives no routes. -/
theorem iface_new_given_routes {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    s.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE := by
  unfold iface.InterfaceOf.new at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨stack, _, ran⟩ := Library.bind_ok_inv ran
  cases stack with
  | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | some _ =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Option.some.inj (Prod.mk.inj (Library.ok_inj ran)).1
    rfl

private theorem singleton_prefix {s : Slice Cidr4} (length : 1 ≤ s.length)
    (head : s.val[0]? = some bareIpLoopbackCidr) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 1#usize } s = ok addr4Slice := by
  obtain ⟨part, run, value⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := 1#usize } s (by exact length))
  have partEq : part = addr4Slice := by
    apply Slice.ext
    rw [value.1]
    cases split : s.val with
    | nil => rw [split] at head; contradiction
    | cons a rest =>
      rw [split] at head
      have same : a = bareIpLoopbackCidr := Option.some.inj head
      subst a
      rfl
  rwa [partEq] at run

private theorem cidrs_head : cidrs.val[0]? = some bareIpLoopbackCidr := rfl

/-- The public configure input's requested IPv4 prefix passes the actual
native address validity check. -/
theorem bare_ip_loopback_address_valid (R MB : Usize) :
    (do
      let v4 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) bareIpLoopbackAddressing.v4
        { «end» := bareIpLoopbackAddressing.n4 }
      Ip.addrs_valid (ipMem R MB) v4 (initEmptySlice Cidr6)) = ok true := by
  change (do
    let v4 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 1#usize } cidrs.to_slice
    Ip.addrs_valid (ipMem R MB) v4 (initEmptySlice Cidr6)) = _
  exact thenOk (singleton_prefix (by rw [Slice.length, Array.val_to_slice, cidrs.property]; decide)
    (by rw [Array.val_to_slice]; exact cidrs_head)) (addr4_valid R MB)

private theorem install_host4 {R MB : Usize} (h : StackHost R MB)
    (empty : h.v4_len = 0#usize) (capacity : 0#usize < h.address_limits.1) :
    ∃ places,
      Host.add4 (ipMem R MB) h bareIpLoopbackCidr = ok (true, { h with v4 := places, v4_len := 1#usize }) ∧
      places.val[0]? = some bareIpLoopbackCidr := by
  have inside : (0#usize : Usize).val < h.v4.to_slice.length := by
    rw [Slice.length, Array.val_to_slice, h.v4.property]
    decide
  obtain ⟨kept, get, _⟩ := Library.ok_of_spec (Slice.index_usize_spec h.v4.to_slice 0#usize inside)
  obtain ⟨s, write, same⟩ :=
    Library.ok_of_spec (Slice.update_spec h.v4.to_slice 0#usize bareIpLoopbackCidr inside)
  have values : s.val = h.v4.val.set 0 bareIpLoopbackCidr := by
    rw [same, Slice.set_val_eq, Array.val_to_slice]
    rfl
  have size : s.length = 4 := by
    simp only [Slice.length, values, List.length_set, h.v4.property]
    rfl
  have head : s.val[0]? = some bareIpLoopbackCidr := by
    rw [values, List.getElem?_set]
    simp
  let back := LinkLayerState.arrayMutBack h.v4
  let places := back s
  have view : places.val = s.val := LinkLayerState.arrayMutBack_val _ _ size
  have writable : (ipMem R MB).coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut h.v4 =
      ok (h.v4.to_slice, back) := rfl
  have sliceLen : h.v4.to_slice.len = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, h.v4.property]
  refine ⟨places, ?_, by rw [view]; exact head⟩
  unfold Host.add4
  apply thenOk writable
  have room : ¬ (0#usize : Usize) ≥ h.address_limits.1 := not_le_of_gt capacity
  change (if ((h.v4_len >= h.v4.to_slice.len) || (h.v4_len >= h.address_limits.1))
    then _ else _) = _
  simp only [empty, sliceLen, show ¬ (0#usize : Usize) ≥ 4#usize by decide, room,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  apply thenOk get
  apply thenOk write
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (singleton_prefix (by omega) head)
  have valid : Ip.addrs_valid (ipMem R MB) addr4Slice (Std.Array.empty Cidr6).to_slice = ok true :=
    addr4_valid R MB
  exact thenOk rfl (thenOk valid rfl)

private theorem install_link4 (s : LinkLayerState.ArrayLink)
    (empty : s.addresses_len = 0#usize)
    (neighbours : s.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR) :
    ∃ places,
      fictionet_layer_link.Link.address4 linkMem s (.Install bareIpLoopbackCidr.address) =
        ok { s with addresses := places, addresses_len := 1#usize, arp_due := core.num.U64.MAX } ∧
      places.val[0]? = some bareIpLoopbackCidr.address := by
  have inside : (0#usize : Usize).val < s.addresses.to_slice.length := by
    rw [Slice.length, Array.val_to_slice, s.addresses.property]
    decide
  obtain ⟨next, write, same⟩ := Library.ok_of_spec
    (Slice.update_spec s.addresses.to_slice 0#usize bareIpLoopbackCidr.address inside)
  have values : next.val = s.addresses.val.set 0 bareIpLoopbackCidr.address := by
    rw [same, Slice.set_val_eq, Array.val_to_slice]
    rfl
  have size : next.length = 4 := by
    simp only [Slice.length, values, List.length_set, s.addresses.property]
    rfl
  let back := LinkLayerState.arrayMutBack s.addresses
  let places := back next
  let installed := { s with addresses := places, addresses_len := 1#usize }
  have view : places.val = next.val := LinkLayerState.arrayMutBack_val _ _ size
  have writable : linkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut s.addresses =
      ok (s.addresses.to_slice, back) := rfl
  have sliceLen : s.addresses.to_slice.len = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.addresses.property]
  have ours : fictionet_layer_link.Link.ours linkMem s bareIpLoopbackCidr.address = ok false := by
    rw [LinkLayerArp.ours_spec s _ (by rw [empty]; decide), empty]
    simp
  obtain ⟨due, dueCall, _, addressed⟩ := LinkLayerArp.next_arp_spec installed
  have exactDue : due = core.num.U64.MAX := by
    apply UScalar.eq_of_val_eq
    rw [LinkLayerState.u64_max_val]
    rcases (addressed (by change (1#usize : Usize).val > 0; decide)).reached with exactMax | ⟨n, present, unresolved, _⟩
    · exact exactMax
    · change n ∈ s.neighbours.val at present
      rw [neighbours, List.mem_replicate] at present
      rw [present.2] at unresolved
      unfold fictionet_layer_link.NO_NEIGHBOUR at unresolved
      cases unresolved
  have head : places.val[0]? = some bareIpLoopbackCidr.address := by
    rw [view, values, List.getElem?_set]
    simp
  refine ⟨places, ?_, head⟩
  unfold fictionet_layer_link.Link.address4
  apply thenOk ours
  change (do let (slice, put) ← linkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut s.addresses
             if s.addresses_len < slice.len then _ else _) = _
  apply thenOk writable
  change (if s.addresses_len < s.addresses.to_slice.len then _ else _) = _
  simp only [empty, sliceLen, show (0#usize : Usize) < 4#usize by decide, ↓reduceIte]
  apply thenOk write
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  exact thenOk dueCall (by rw [exactDue])

/-- Installing the single loopback IPv4 host address writes the first
address on both the IP host and the link. A /32 contributes no broadcast. -/
theorem bare_ip_loopback_install_address {R MB : Usize} (h : StackHost R MB)
    (link : LinkLayerState.ArrayLink) (broadcasts : Array U32 4#usize)
    (hostEmpty : h.v4_len = 0#usize) (capacity : 0#usize < h.address_limits.1)
    (linkEmpty : link.addresses_len = 0#usize)
    (neighbours : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR) :
    ∃ hostPlaces linkPlaces,
      Stack.configure_loop1 bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4 h link
        broadcasts 0#usize 0#usize =
      ok ({ h with v4 := hostPlaces, v4_len := 1#usize },
        { link with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX },
        broadcasts, 0#usize) ∧
      hostPlaces.val[0]? = some bareIpLoopbackCidr ∧
      linkPlaces.val[0]? = some bareIpLoopbackCidr.address := by
  obtain ⟨hostPlaces, hostRun, hostRead⟩ := install_host4 h hostEmpty capacity
  obtain ⟨linkPlaces, linkRun, linkRead⟩ := install_link4 link linkEmpty neighbours
  refine ⟨hostPlaces, linkPlaces, ?_, hostRead, linkRead⟩
  have get : Array.index_usize cidrs 0#usize = ok bareIpLoopbackCidr := by
    obtain ⟨cidr, run, read⟩ := Library.ok_of_spec (Array.index_usize_spec cidrs 0#usize (by decide))
    have exactCidr : cidr = bareIpLoopbackCidr := read.trans rfl
    rwa [exactCidr] at run
  rw [StackEffect.configure_loop1_eq]
  change (if (0#usize : Usize) < 1#usize then _ else _) = _
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
  apply thenOk get
  apply thenOk hostRun
  simp only [show ¬ bareIpLoopbackCidr.prefix < 31#u8 by decide, ↓reduceIte]
  let installedHost := { h with v4 := hostPlaces, v4_len := 1#usize }
  change (do
    let (host', broadcasts', count, addr) ←
      (do
        let (oneHost, oneBroadcasts, oneCount) ← ok (installedHost, broadcasts, 0#usize)
        ok (oneHost, oneBroadcasts, oneCount, bareIpLoopbackCidr))
    let link' ← fictionet_layer_link.Link.address4 linkMem link (.Install addr.address)
    let idx ← (0#usize : Usize) + 1#usize
    Stack.configure_loop1 cidrs 1#usize host' link' broadcasts' count idx) = _
  apply thenOk (thenOk (a := (installedHost, broadcasts, 0#usize)) rfl rfl :
    (do
      let (oneHost, oneBroadcasts, oneCount) ← ok (installedHost, broadcasts, 0#usize)
      ok (oneHost, oneBroadcasts, oneCount, bareIpLoopbackCidr)) =
        ok (installedHost, broadcasts, 0#usize, bareIpLoopbackCidr))
  apply thenOk linkRun
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  rw [StackEffect.configure_loop1_eq]
  simp [installedHost]

private theorem first_cidr {n : Usize} (a : Array Cidr4 n) (inside : 0 < n.val)
    (head : a.val[0]? = some bareIpLoopbackCidr) :
    Array.index_usize a 0#usize = ok bareIpLoopbackCidr := by
  obtain ⟨cidr, run, read⟩ := Library.ok_of_spec (Array.index_usize_spec a 0#usize (by simpa [Array.length] using inside))
  have bound : 0 < a.val.length := by rw [a.property]; exact inside
  have val : a.val[0]'bound = bareIpLoopbackCidr := by
    rw [List.getElem?_eq_getElem bound] at head
    exact Option.some.inj head
  exact run.trans (congrArg ok (read.trans val))

private theorem copy_tail {R MB : Usize} (h : StackHost R MB)
    (v4One : h.v4_len = 1#usize) (v6Empty : h.v6_len = 0#usize)
    (v4 : Array U32 4#usize) (v6 : Array U128 4#usize)
    (idx : Usize) (remaining : Nat) (start : 1 ≤ idx.val) (distance : idx.val + remaining = 4) :
    Stack.all_addresses_loop h v4 v6 idx = ok (h, v4, v6) := by
  have total : fictionet_layer_udp.memory.ADDRESSES = 4#usize := by
    unfold fictionet_layer_udp.memory.ADDRESSES
    rfl
  induction remaining generalizing idx with
  | zero =>
    have outside : ¬ idx < 4#usize := by intro small; change idx.val < 4 at small; omega
    rw [Stack.all_addresses_loop]
    simp only [total, outside, ↓reduceIte]
  | succ rest ih =>
    have inside : idx < 4#usize := by change idx.val < 4; omega
    have noV4 : ¬ idx < 1#usize := by intro small; change idx.val < 1 at small; omega
    have noV6 : ¬ idx < 0#usize := by intro small; change idx.val < 0 at small; omega
    obtain ⟨next, advance, read⟩ :=
      Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have readNext : next.val = idx.val + 1 := read
    rw [Stack.all_addresses_loop]
    simp only [total, inside, v4One, noV4, v6Empty, noV6, ↓reduceIte, Std.bind_ok, advance]
    exact ih next (by omega) (by omega)

/-- After installing the loopback address, the actual stack copy publishes it
as the IPv4 source and first address for UDP, keeping IP and link state. -/
theorem bare_ip_loopback_copy_address {R MB : Usize} (s : Stack R MB)
    (v4One : s.ip.host.v4_len = 1#usize) (v6Empty : s.ip.host.v6_len = 0#usize)
    (head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr) :
    ∃ next, Stack.copied s = ok next ∧
      next.sources = (bareIpLoopbackCidr.address, 0#u128) ∧
      next.addresses.v4.val = [bareIpLoopbackCidr.address, 0#u32, 0#u32, 0#u32] ∧
      next.addresses.v6.val = [0#u128, 0#u128, 0#u128, 0#u128] ∧
      next.addresses.any_ip = s.ip.host.config.any_ip ∧
      next.ip = s.ip ∧ next.link = s.link ∧ next.turn = s.turn ∧ next.last_now = s.last_now ∧
      next.sizes =
        (core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v4.HEADER,
         if s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then 0#usize
         else core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v6.HEADER) ∧
      next.generation = next.ip.host.six.changes ∧
      (∃ raw : U64, next.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64) := by
  have indexed := first_cidr s.ip.host.v4 (by decide) head
  let zeros4 := Array.repeat 4#usize 0#u32
  let zeros6 := Array.repeat 4#usize 0#u128
  obtain ⟨v4, write, values⟩ :=
    Library.ok_of_spec (Array.update_spec zeros4 0#usize bareIpLoopbackCidr.address (by decide))
  have v4Values : v4.val = [bareIpLoopbackCidr.address, 0#u32, 0#u32, 0#u32] := by
    rw [values, Array.set_val_eq]
    rfl
  have rest := copy_tail s.ip.host v4One v6Empty v4 zeros6 1#usize 3 (by decide) rfl
  have collected : Stack.all_addresses_loop s.ip.host zeros4 zeros6 0#usize =
      ok (s.ip.host, v4, zeros6) := by
    rw [Stack.all_addresses_loop]
    have inside : (0#usize : Usize) < fictionet_layer_udp.memory.ADDRESSES := by
      rw [fictionet_layer_udp.memory.ADDRESSES]
      decide
    simp only [inside, v4One, v6Empty, show (0#usize : Usize) < 1#usize by decide, lt_irrefl,
      ↓reduceIte, indexed, Std.bind_ok]
    apply thenOk write
    exact thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) rest
  have first : Stack.first_addresses { s with generation := s.ip.host.six.changes } =
      ok (bareIpLoopbackCidr.address, 0#u128) := by
    unfold Stack.first_addresses
    simp only [v4One, v6Empty, show (0#usize : Usize) < 1#usize by decide, lt_irrefl,
      ↓reduceIte, indexed, Std.bind_ok]
  let seeded : Stack R MB := { s with
    generation := s.ip.host.six.changes
    sources := (bareIpLoopbackCidr.address, 0#u128) }
  have all : Stack.all_addresses seeded =
      ok ⟨v4, zeros6, s.ip.host.config.any_ip⟩ := by
    unfold Stack.all_addresses
    exact thenOk collected rfl
  obtain ⟨next, run, sources, addresses, ip, link, turn, now, sizes, six, generation⟩ :=
    stack_copied_of_address_reads s _ _ first all
  refine ⟨next, run, sources, ?_, ?_, ?_, ip, link, turn, now, sizes, six, generation⟩
  · rw [addresses]; exact v4Values
  · rw [addresses]; rfl
  · rw [addresses]

#print axioms bare_ip_loopback_copy_address
#print axioms bare_ip_loopback_install_address
#print axioms bareIpLoopbackCidr
#print axioms bareIpLoopbackAddressing
#print axioms bare_ip_loopback_address_valid
#print axioms bare_ip_loopback_cidrs_split
#print axioms bare_ip_loopback_set_ip_addrs
#print axioms iface_new_given_routes

end StackGlue.Poll
