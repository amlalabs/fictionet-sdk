import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollInitialIfaceReadback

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

private theorem addr4_first_byte : (bareIpLoopbackCidr.address >>> 24#i32 : Result U32) = ok 192#u32 := by
  obtain ⟨x, run, value, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec bareIpLoopbackCidr.address 24#i32 (by decide) (by decide))
  have exactByte : x = 192#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
  rwa [exactByte] at run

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
      ↓reduceIte, addr4_head, Std.bind_ok, addr4_first_byte,
      show ¬ bareIpLoopbackCidr.prefix > 32#u8 by decide,
      show (192#u32 : U32) ≠ 0#u32 by decide, show (192#u32 : U32) ≠ 127#u32 by decide,
      show ¬ (192#u32 : U32) ≥ 224#u32 by decide, decide_false, Bool.or_self, Bool.false_eq_true,
      show ¬ bareIpLoopbackCidr.prefix < 31#u8 by decide,
      check_broadcasts, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, addr4_loop_done]
  unfold Ip.addrs_valid
  apply thenOk first
  rw [Ip.addrs_valid_loop1]
  simp [initEmptySlice, Slice.len, Slice.from_val]

private def cidrs : Array Cidr4 8#usize := Array.repeat 8#usize bareIpLoopbackCidr

/-- One local IPv4 host address and empty route and IPv6 lists for the
bare-IP loopback exchange. -/
def bareIpLoopbackAddressing : iface.Addressing :=
  { iface.Addressing.NONE with v4 := cidrs, n4 := 1#usize }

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

private theorem cidrs_head : cidrs.val[0]? = some bareIpLoopbackCidr := by
  unfold cidrs
  simp [Array.repeat_val]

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

#print axioms bare_ip_loopback_install_address
#print axioms bareIpLoopbackCidr
#print axioms bareIpLoopbackAddressing
#print axioms bare_ip_loopback_address_valid

end StackGlue.Poll
