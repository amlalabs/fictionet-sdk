import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Tx.LinkIpChain

/-! The literal path of a fragment that completes a datagram, the unit that reassembly then
reads, and the slots whose time is over. Every value is the one the code computed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The stack's reassembly memory. -/
abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (fictionet_stack.IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize) (Std.Array reasm.Slot 4#usize)
    (Std.Array U8 R) (Std.Array icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array PathMtu4 61#usize)
    (Std.Array Pmtu6 61#usize)

/-- What `v6::gather` does with the headers of a first fragment: the slot keeps them, once. -/
def keepHeaders6 (gathered : StackReasm R MB) (slot start at_ : Usize) (packet data : Slice U8)
    (link : fictionet_interface_packets.LinkCast) (fragment : fictionet_proto_ip.ipv6.Fragment)
    (header : fictionet_proto_ip.ipv6.Packet) : Result (StackReasm R MB) := do
  if start = 0#usize then
    let slots ← (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots
    let found ← Slice.index_usize slots slot
    if found.head = 0#usize then
      let headers ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) packet
        { «end» := at_ }
      let kept ← reasm.Reassembly.keep_headers (ipMem R MB) gathered slot headers
      let (slots, back) ← (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut kept.slots
      let (old, put) ← Slice.index_mut_usize slots slot
      let (quote, unquote) ← lift (Array.to_slice_mut old.zero_quote)
      let after ← at_ + 8#usize
      let octets ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
        { start := at_, «end» := after }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 quote octets
      ok { kept with slots := back (put { old with
        zero := Slice.len data, cast := link, next := fragment.next_header, field := header.field,
        zero_quote := unquote copied }) }
    else ok gathered
  else ok gathered

/-- The fragment `packet` completes a datagram, and `middle` is the IP layer that
`v6::reassembled` is then called with, for `slot`: every value is the one the code computed. -/
structure Completes6 (ip middle : StackEffect.StackIp R MB) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (at_ slot : Usize) : Prop where
  path : ∃ (fragment : fictionet_proto_ip.ipv6.Fragment) (expired : StackEffect.StackIp R MB)
      (opened placed ended marked kept : StackReasm R MB) (clock : U64) (start stop after : Usize) (data : Slice U8)
      (code : U8),
    fictionet_proto_ip.ipv6.fragment_at packet at_ = ok (some fragment) ∧
    UScalar.cast .Usize fragment.offset * 8#usize = ok start ∧ at_ + 8#usize = ok after ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
      { start := after, «end» := header.end } = ok data ∧
    (0 < data.length ∧ at_.val ≤ 128 ∧ start.val + data.length ≤ ip.reasm.data_max.val) ∧ start + Slice.len data = ok stop ∧
    (if now > ip.host.now then ok now else ok ip.host.now) = ok clock ∧
    (let key : reasm.Key := ⟨header.source, header.destination, fragment.identification, .V6, 0#u8⟩
     Ip.expire_key (ipMem R MB) ip key clock = ok expired ∧
     v4.slot_for (ipMem R MB) expired.reasm key clock v6.REASSEMBLY_MS = ok (slot, opened)) ∧
    slot ≠ opened.count ∧
    reasm.Reassembly.place (ipMem R MB) opened slot start data .Refused = ok (.In, placed) ∧
    reasm.Reassembly.ends (ipMem R MB) placed slot stop fragment.more = ok (true, ended) ∧
    fictionet_proto_ip.ipv6.ecn packet = ok code ∧
    reasm.Reassembly.mark_ecn (ipMem R MB) ended slot code = ok (true, marked) ∧
    keepHeaders6 marked slot start at_ packet data link fragment header = ok kept ∧
    reasm.Reassembly.complete (ipMem R MB) kept slot = ok true ∧
    middle = { expired with host := { expired.host with now := clock }, reasm := kept }

/-- What `v4::fragment` does with the headers of a first fragment: the slot keeps them, once. -/
def keepHeaders4 (gathered : StackReasm R MB) (slot start : Usize) (packet data : Slice U8)
    (link : fictionet_interface_packets.LinkCast) (header : fictionet_proto_ip.ipv4.Header) :
    Result (StackReasm R MB) := do
  if start = 0#usize then
    let slots ← (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots
    let found ← Slice.index_usize slots slot
    if found.head = 0#usize then
      let headers ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) packet
        { «end» := header.header_len }
      let kept ← reasm.Reassembly.keep_headers (ipMem R MB) gathered slot headers
      let (slots, back) ← (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut kept.slots
      let (old, put) ← Slice.index_mut_usize slots slot
      let quoted ← if Slice.len data < 8#usize then ok (Slice.len data) else ok 8#usize
      let (quote, unquote) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) old.zero_quote { «end» := quoted }
      let octets ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
        { «end» := quoted }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 quote octets
      ok { kept with slots := back (put { old with
        zero := Slice.len data, cast := link, zero_quote := unquote copied }) }
    else ok gathered
  else ok gathered

/-- The key under which the fragments of an IPv4 datagram gather. -/
def key4 (header : fictionet_proto_ip.ipv4.Header) : reasm.Key :=
  ⟨core.convert.num.FromU128U32.from header.source, core.convert.num.FromU128U32.from header.destination,
    core.convert.num.FromU32U16.from header.identification, .V4, header.protocol⟩

/-- The key under which the fragments of an IPv6 packet gather. -/
def key6 (header : fictionet_proto_ip.ipv6.Packet) (fragment : fictionet_proto_ip.ipv6.Fragment) : reasm.Key :=
  ⟨header.source, header.destination, fragment.identification, .V6, 0#u8⟩

/-- The IPv4 fragment `packet` completes a datagram, and `middle` is the IP layer that
`v4::reassembled` is then called with, for `slot`. -/
structure Completes4 (ip middle : StackEffect.StackIp R MB) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (packet : Slice U8) (slot : Usize) : Prop where
  path : ∃ (header : fictionet_proto_ip.ipv4.Header) (expired : StackEffect.StackIp R MB)
      (opened ended marked placed kept : StackReasm R MB) (clock : U64) (start stop : Usize) (data : Slice U8),
    v4.taken_ingress packet = ok (some header) ∧
    UScalar.cast .Usize header.fragment_offset * 8#usize = ok start ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) packet
      { start := header.header_len, «end» := header.total_len } = ok data ∧
    start + Slice.len data = ok stop ∧
    (if now > ip.host.now then ok now else ok ip.host.now) = ok clock ∧
    Ip.expire_key (ipMem R MB) ip (key4 header) clock = ok expired ∧
    v4.slot_for (ipMem R MB) expired.reasm (key4 header) clock expired.host.config.reassembly_timeout_ms =
      ok (slot, opened) ∧
    slot ≠ opened.count ∧
    reasm.Reassembly.ends (ipMem R MB) opened slot stop header.more_fragments = ok (true, ended) ∧
    reasm.Reassembly.mark_ecn (ipMem R MB) ended slot (header.tos &&& 3#u8) = ok (true, marked) ∧
    reasm.Reassembly.place_ipv4 (ipMem R MB) marked slot start stop data = ok (.In, placed) ∧
    keepHeaders4 placed slot start packet data link header = ok kept ∧
    reasm.Reassembly.complete (ipMem R MB) kept slot = ok true ∧
    middle = { expired with host := { expired.host with now := clock }, reasm := kept }

/-- The IPv4 datagram that slot `slot` holds, as `v4::reassembled` reads it. -/
def Unit4 (gathered : StackReasm R MB) (slot : Usize) (whole : Slice U8) : Prop :=
  ∃ found unit back octet code joined, reasm.Reassembly.slot (ipMem R MB) gathered slot = ok found ∧
    reasm.Reassembly.unit_mut (ipMem R MB) gathered slot = ok (unit, back) ∧
    Slice.index_usize unit 1#usize = ok octet ∧ reasm.ecn_of found.ecn octet = ok code ∧
    fictionet_proto_ip.ipv4.rejoin unit found.head code = ok (true, joined) ∧
    reasm.Reassembly.unit (ipMem R MB) (back joined) slot = ok whole

/-- The IPv6 packet that slot `slot` holds, as `v6::reassembled` reads it, and the frame of its
first fragment. -/
def Unit6 (gathered : StackReasm R MB) (slot : Usize) (cast : fictionet_interface_packets.LinkCast)
    (whole : Slice U8) : Prop :=
  ∃ found unit back ecn code joined, reasm.Reassembly.slot (ipMem R MB) gathered slot = ok found ∧
    found.cast = cast ∧ reasm.Reassembly.unit_mut (ipMem R MB) gathered slot = ok (unit, back) ∧
    fictionet_proto_ip.ipv6.ecn unit = ok ecn ∧ reasm.ecn_of found.ecn ecn = ok code ∧
    fictionet_proto_ip.ipv6.rejoin unit found.field found.next code = ok (true, joined) ∧
    reasm.Reassembly.unit (ipMem R MB) (back joined) slot = ok whole

/-- `Ip::expire` from `gathered` at slot `at_` comes to `there` at slot `slot`: each slot before
was asked, and one whose time was over was freed. -/
inductive ExpireReaches (now : U64) : StackReasm R MB → Usize → StackReasm R MB → Usize → Prop
  | here (gathered : StackReasm R MB) (slot : Usize) : ExpireReaches now gathered slot gathered slot
  | kept {gathered there : StackReasm R MB} {at_ next slot : Usize} (active : at_ < gathered.count)
      (live : reasm.Reassembly.expired (ipMem R MB) gathered at_ now = ok false) (step : at_ + 1#usize = ok next)
      (rest : ExpireReaches now gathered next there slot) : ExpireReaches now gathered at_ there slot
  | ended {gathered freed there : StackReasm R MB} {at_ next slot : Usize} (active : at_ < gathered.count)
      (over : reasm.Reassembly.expired (ipMem R MB) gathered at_ now = ok true)
      (free : reasm.Reassembly.free (ipMem R MB) gathered at_ = ok freed) (step : at_ + 1#usize = ok next)
      (rest : ExpireReaches now freed next there slot) : ExpireReaches now gathered at_ there slot

end StackGlue.Poll
