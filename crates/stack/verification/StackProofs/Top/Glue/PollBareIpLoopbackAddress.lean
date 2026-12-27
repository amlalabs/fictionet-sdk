import LinkLayer.Top.Address4
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollNativeGivenSetters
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
    ∃ a, fictionet_layer_ip.given.GivenAddrs.of bareIpLoopbackCidrs = ok (some a) ∧
      fictionet_layer_ip.given.GivenAddrs.split a =
        ok (bareIpLoopbackAddressing.v4, 1#usize, bareIpLoopbackAddressing.v6, 0#usize) := by
  obtain ⟨a, of, -, list⟩ := (IpGiven.given_addrs_of_spec bareIpLoopbackCidrs).2 (by rw [cidrs_list_length]; decide)
  obtain ⟨v4, n4, v6, n6, split, take4, drop4, count4, take6, drop6, count6⟩ :=
    IpGiven.given_addrs_split_spec a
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
  exact ⟨a, of, split⟩

/-- An interface that has no addressing and no routes given, and accepts `bareIpLoopbackAddressing` accepts
`bareIpLoopbackCidrs` from `set_ip_addrs`, as that `configure` with the list kept beside it. -/
theorem bare_ip_loopback_set_ip_addrs {R MB : Usize} {s mid : iface.InterfaceOf R MB}
    (none_ : s.cx.addressing = iface.Addressing.NONE)
    (given : s.cx.given_routes = fictionet_layer_ip.given.GivenRoutes.NONE)
    (configured : iface.InterfaceOf.configure s bareIpLoopbackAddressing = ok (true, mid)) :
    ∃ a, iface.InterfaceOf.give_ip_addrs s bareIpLoopbackCidrs =
      ok (true, { mid with cx := { mid.cx with given_addrs := a } }) := by
  obtain ⟨a, of, split⟩ := bare_ip_loopback_cidrs_split
  have shape : iface.Addressing.mk bareIpLoopbackAddressing.v4 1#usize bareIpLoopbackAddressing.v6 0#usize
      fictionet_layer_ip.given.Routing.NONE = bareIpLoopbackAddressing := by
    unfold bareIpLoopbackAddressing iface.Addressing.NONE; rfl
  refine ⟨a, set_ip_addrs_of_takes of split ⟨by decide, by decide, by intro h; simp at h⟩
    (given ▸ IpGiven.routing_none a) (.inr ⟨fun holds => ?_, shape.symm ▸ configured⟩)⟩
  have same := holds.2
  rw [none_] at same
  exact absurd (congrArg (·.n4) same) (by simp [iface.Addressing.NONE])

/-- `InterfaceOf.new` gives no routes. -/
theorem iface_new_given_routes {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')) :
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
      Host.add4 (ipMem R MB) h bareIpLoopbackCidr = ok (true, { h with
        v4 := places, v4_len := 1#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX }) ∧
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

/-- The link holds no IPv4 address, or the loopback one alone with no ARP request due. -/
def LoopbackAddressFits (link : LinkLayerState.ArrayLink) : Prop :=
  link.addresses_len = 0#usize ∨
    link.addresses_len = 1#usize ∧ link.addresses.val[0]? = some bareIpLoopbackCidr.address ∧
      link.arp_due = core.num.U64.MAX

/-- Installing the single loopback IPv4 host address writes the first address on the IP host, and the link holds it
first: asked for it, or holding it before. A /32 contributes no broadcast. -/
theorem bare_ip_loopback_install_address {R MB : Usize} (h : StackHost R MB)
    (link : LinkLayerState.ArrayLink) (broadcasts : Array U32 4#usize)
    (hostEmpty : h.v4_len = 0#usize) (capacity : 0#usize < h.address_limits.1)
    (places : LoopbackAddressFits link)
    (neighbours : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR) :
    ∃ kept hostPlaces linkPlaces,
      kept_addrs4 link bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4 = ok kept ∧
      Stack.configure_loop1 bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4 h link kept
        broadcasts 0#usize 0#usize =
      ok ({ h with v4 := hostPlaces, v4_len := 1#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX },
        { link with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX },
        broadcasts, 0#usize) ∧
      hostPlaces.val[0]? = some bareIpLoopbackCidr ∧
      linkPlaces.val[0]? = some bareIpLoopbackCidr.address := by
  have rows : link.addresses_len.val ≤ 4 := by rcases places with count | ⟨count, _⟩ <;> simp [count]
  obtain ⟨hostPlaces, hostRun, hostRead⟩ := install_host4 h hostEmpty capacity
  obtain ⟨kept, keeps⟩ := StackEffect.kept_addrs4_spec rows cidrs (len := 1#usize) (by decide)
  obtain ⟨place, found⟩ := LinkAddress4.place4_answers link bareIpLoopbackCidr.address rows
  obtain ⟨linkPlaces, linkRun, linkRead⟩ : ∃ linkPlaces,
      (if false = false ∧ kept ≤ place then
        fictionet_layer_link.Link.address4 linkMem link (.Install bareIpLoopbackCidr.address) else ok link) =
        ok { link with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX } ∧
      linkPlaces.val[0]? = some bareIpLoopbackCidr.address := by
    split
    · refine LinkAddress4.install_alone link bareIpLoopbackCidr.address (fun n member => ?_) places
      rw [neighbours, List.mem_replicate] at member
      rw [member.2]
      unfold fictionet_layer_link.NO_NEIGHBOUR
      exact fun unresolved => nomatch unresolved
    · next stays =>
      have held : place.val < kept.val := Nat.lt_of_not_le fun past => stays ⟨rfl, past⟩
      rcases places with none | ⟨one, head, quiet⟩
      · have few := keeps.le
        rw [none] at few
        exact absurd (Nat.lt_of_lt_of_le held few) (Nat.not_lt_zero _)
      · exact ⟨link.addresses, by rw [← one, ← quiet], head⟩
  refine ⟨kept, hostPlaces, linkPlaces, keeps.run, ?_, hostRead, linkRead⟩
  have get : Array.index_usize cidrs 0#usize = ok bareIpLoopbackCidr := by
    obtain ⟨cidr, run, read⟩ := Library.ok_of_spec (Array.index_usize_spec cidrs 0#usize (by decide))
    have exactCidr : cidr = bareIpLoopbackCidr := read.trans rfl
    rwa [exactCidr] at run
  have scan : contains_addr4 cidrs 0#usize bareIpLoopbackCidr.address = ok false := by
    obtain ⟨named, run, reads⟩ := contains_addr4_answers cidrs 0#usize bareIpLoopbackCidr.address
    cases named with
    | false => exact run
    | true => exact absurd (reads.mp rfl) (by simp [asked4])
  have note : StackEffect.noteBroadcast bareIpLoopbackCidr true broadcasts 0#usize = ok (broadcasts, 0#usize) := by
    rw [StackEffect.noteBroadcast, ite_eq_right fun wide => absurd wide.2.1 (by decide)]
  exact StackEffect.configure_loop1_rounds.mpr (.round _ _ (by decide) get hostRun note scan found.run linkRun
    (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) (.done (by decide)))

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
    Stack.all_addresses_loop h v4 v6 idx = ok (v4, v6) := by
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
      StackConfigGenMarked next.config_gen := by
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
      ok (v4, zeros6) := by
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
    unfold Stack.all_addresses fictionet_layer_ip.Ip.any_ip
    exact thenOk collected (by simp [seeded])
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
