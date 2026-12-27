import IpLayer.Effect.Constants
import IpLayer.Effect.V4.Echo
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.ProtoReply
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.V4.Echo.EchoReply
import IpLayer.Lemmas.V4.Route.SourceRouteFraming
import IpLayer.Top.Error4.Send
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Top.Form.Taken

/-! # What `v4.echo` answers, given the next hop

`v4_echo_answer`: with the next hop of the reply in hand, `v4.echo` drops the request, or it sends the reply with
`v4.send`, and either is what the rules allow. It reads no invariant, so it serves a host with static routes and one
without, for an address the host holds and for one it takes in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

/-- The datagram `w` with the header `h` is a whole Echo Request that the host `cfg` accepts, to an address of one host
that it counts as its own. -/
structure EchoAsked (cfg : HostConfig) (e4 : List Cidr4) (w : List UInt8) (link : StackBoundary.LinkCast)
    (h : fictionet_proto_ip.ipv4.Header) (request : fictionet_proto_ip.icmp.Echo) : Prop where
  well : WellFormed4 w
  whole : Whole4 w
  clean : Clean4 w
  addressed : Addressed4 cfg w link
  allowed : SourceRouteAllowed4 ipChoices w
  protocol : v4Protocol w = 1
  header_len : h.header_len.val = v4HeaderLen w
  total_len : h.total_len.val = v4TotalLength w
  source : h.source.val = v4Src w
  destination : h.destination.val = v4Dst w
  datagram : ∃ d, ipv4Meaning w = some d ∧ d.payload = payload4 w
  long : 8 ≤ (payload4 w).length
  checks : ChecksumVerifies (payload4 w)
  kind : byteAt (payload4 w) 0 = 8
  message : ∃ code, icmp4Meaning (payload4 w) =
    some (.echo code request.identifier.bv request.sequence.bv ((payload4 w).drop 8))
  own : cfg.local4 (natBytes 4 h.destination.val) = true
  single : SingleHost4 e4 h.destination

variable {w : List UInt8} {link : StackBoundary.LinkCast} {h : fictionet_proto_ip.ipv4.Header}
  {request : fictionet_proto_ip.icmp.Echo} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
  {g6 : List U128} {sel : Option U32} {address : TakenAddress} {paths : HostPaths} {t : Nat}

/-- What the rules read of the request. -/
private theorem EchoAsked.reads {cfg : HostConfig} (asked : EchoAsked cfg e4 w link h request) :
    ∃ d code, ipv4Meaning w = some d ∧ d.header.src = h.source.bv ∧ d.header.dst = h.destination.bv ∧
      icmp4Meaning d.payload =
        some (.echo code request.identifier.bv request.sequence.bv ((payload4 w).drop 8)) ∧
      (∀ e, ¬ Icmp4HasError d.payload e) ∧ d.header.options.find? Ipv4Option.isSourceRoute = none := by
  obtain ⟨d, meaning, payload⟩ := asked.datagram
  obtain ⟨code, message⟩ := asked.message
  have long := asked.long
  have ends : d.header.src = h.source.bv ∧ d.header.dst = h.destination.bv := by
    have read := meaning
    unfold ipv4Meaning at read
    dsimp only at read
    split at read
    · split at read
      · cases read
        exact ⟨BitVec.eq_of_toNat_eq (by simp [← asked.source]), BitVec.eq_of_toNat_eq (by simp [← asked.destination])⟩
      · cases read
    · cases read
  refine ⟨d, code, meaning, ends.1, ends.2, by rw [payload]; exact message, fun e wrong => ?_,
    ipv4Meaning_no_source_route w d asked.clean meaning asked.allowed⟩
  rw [payload] at wrong
  cases e with
  | truncated =>
    unfold Icmp4HasError icmpType at wrong
    rw [asked.kind, show icmp4MinLength 8 = 8 by decide] at wrong
    omega
  | badChecksum => exact wrong.2 asked.checks
  | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at wrong; rw [asked.kind] at wrong; simp at wrong
  | undefinedCode =>
    unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at wrong; rw [asked.kind] at wrong; simp at wrong
  | shortQuote => unfold Icmp4HasError icmpType at wrong; rw [asked.kind] at wrong; simp at wrong

private theorem EchoAsked.octets {cfg : HostConfig} (asked : EchoAsked cfg e4 w link h request) :
    destination4 w = natBytes 4 h.destination.val :=
  (IpLayerWireFacts.destination4_natBytes w (by have := asked.well.fields.len_ge_20; omega) h.destination
    asked.destination).symm

/-- An action the rules allow for the request is an answer to it. -/
private theorem EchoAsked.answer
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) address) e4 w link h request) {act : Icmp4Action}
    {owe : List StackBoundary.Frame}
    (response : ∀ d, d.header.src = h.source.bv → d.header.options.find? Ipv4Option.isSourceRoute = none →
      (∃ code, icmp4Meaning d.payload =
        some (.echo code request.identifier.bv request.sequence.bv ((payload4 w).drop 8))) →
      let routed := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address
      (act = .discard ∧ owe = [] ∧ (v4IsThisNetwork d.header.src ∨
        v4ReplyTargetForbidden (hostAddresses routed) (v4ReplyTarget d))) ∨
      ∃ out, act = .reply out ∧ Ipv4HostMaySend (hostAddresses routed) false true false out ∧
        ¬ (hostAddresses routed).directedBroadcast out.header.dst ∧
        EchoReplyFor h.destination.bv (some (min routed.mtu4 (paths.sendLimit routed (key4Datagram out)))) d out ∧
        (Carries4Reply (min routed.mtu4 (paths.sendLimit routed (key4Datagram out))) out owe ∨
          (owe = [] ∧ ¬ ∃ hop, FirstHop routed paths (key4Datagram out) hop))) :
    Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address) ipChoices t paths w link
      act owe paths := by
  obtain ⟨d, code, meaning, source, destination, message, clean, plain⟩ := asked.reads
  have octets := asked.octets
  have named : addr4 ((some (destination4 w)).getD []) = h.destination.bv := by
    show addr4 (destination4 w) = _
    rw [octets, addr4_natBytes]
  have accepted : IcmpAccepted4 (hostConfigTaking (hostOf c e4 e6 g4 g6) address) w link :=
    ⟨⟨asked.well, asked.whole, asked.addressed, asked.clean⟩, asked.protocol,
      fun _ => ⟨asked.checks, asked.long, .inr (.inr (.inl asked.kind))⟩⟩
  have specific : SpecDest (hostConfigTaking (hostOf c e4 e6 g4 g6) address) false (destination4 w)
      (some (destination4 w)) := by
    have far : broadcastTo4 (hostConfigTaking (hostOf c e4 e6 g4 g6) address) (destination4 w) = false :=
      Bool.eq_false_iff.mpr fun wide => asked.single.narrow
        ((broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp (by rw [← octets]; exact wide))
    have lone : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, octets, multicast4_natBytes]; have := asked.single.low; omega)
    unfold SpecDest
    simp only [Bool.false_eq_true, ↓reduceIte, far, lone, Bool.or_self]
  refine ⟨fun _ => ⟨d, meaning, fun _ => ?_, fun ⟨e, wrong⟩ => (clean e wrong).elim⟩, fun no => absurd accepted no⟩
  have both : ((∃ a, (hostAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) address)).ownAddress a) →
      (hostAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) address)).ownAddress
        (addr4 ((some (destination4 w)).getD []))) ∧
      addr4 ((some (destination4 w)).getD []) = d.header.dst :=
    ⟨fun _ => by rw [named]; exact asked.own, by rw [named, destination]⟩
  rcases response d source plain ⟨code, message⟩ with ⟨rfl, rfl, why⟩ | ⟨out, rfl, may, single, reply, outcome⟩
  · exact Answer4ResponseFields.spec (now := t) {
      x := .echo code request.identifier.bv request.sequence.bv ((payload4 w).drop 8)
      dest_spec := some (destination4 w), meaning := message, spec_dest := specific, frag_reply := false
      received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
      allowed := ⟨both.1, fun _ => both.2, message, .inr ⟨rfl, .inr why⟩⟩, outcome := ⟨rfl, rfl⟩ }
  · exact Answer4ResponseFields.spec (now := t) {
      x := .echo code request.identifier.bv request.sequence.bv ((payload4 w).drop 8)
      dest_spec := some (destination4 w), meaning := message, spec_dest := specific, frag_reply := false
      received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
      allowed := ⟨both.1, fun _ => both.2, message, .inl ⟨out, rfl, may, single, by rw [named]; exact reply⟩⟩
      outcome := ⟨outcome.imp_left fun carries => ⟨carries, nofun⟩, rfl⟩ }

/-- The rules let the host drop a request from this network, or one whose reply must not be sent. -/
private theorem EchoAsked.discarded
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) address) e4 w link h request)
    (why : v4IsThisNetwork h.source.bv ∨ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv) :
    Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address) ipChoices t paths w link
      .discard [] paths :=
  asked.answer fun d source plain _ => .inl ⟨rfl, rfl, by unfold v4ReplyTarget; rw [plain, source]; exact why⟩

/-- `sent` is the data of an echo as the rules want it back: whole, or cut to fill the MTU. -/
def EchoData (mtu : Nat) (data sent : List UInt8) : Prop :=
  if 28 + data.length ≤ mtu then sent = data else sent <+: data ∧ 28 + sent.length = mtu

/-- The reply `out` answers the request, sent in one frame or with no first hop to go to. -/
private theorem EchoAsked.replied
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) address) e4 w link h request)
    (hops : 0 < c.hop_limit.val) (known : ¬ v4IsThisNetwork h.source.bv)
    (open_ : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv) {sent : List UInt8}
    (data : EchoData c.mtu.val ((payload4 w).drop 8) sent) {out : Ipv4Datagram} {bytes : Bytes}
    (reply : EchoReply4Out h.destination h.source c.hop_limit request.identifier.bv request.sequence.bv sent out bytes)
    {owe : List StackBoundary.Frame}
    (outcome : (∃ f, owe = [f] ∧ Carries4 out f ∧ f.bytes.length ≤ c.mtu.val) ∨
      (owe = [] ∧ ¬ ∃ hop, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address)
        paths ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ hop)) :
    Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address) ipChoices t paths w link
      (.reply out) owe paths := by
  obtain ⟨narrow, low, notZero, notLoop⟩ := asked.single
  have limit : min (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address).mtu4
      (paths.sendLimit (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address)
        (key4Datagram out)) = c.mtu.val := by
    show min (hostOf c e4 e6 g4 g6).mtu4 (paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)) = _
    rw [sendLimit_hostOf c e4 e6 g4 g6 paths]
    simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf,
      RfcFormIpReading.ipHostOf, min_self]
  have key : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
    unfold key4Datagram; rw [reply.header_src, reply.header_dst, reply.header_tos]; rfl
  unfold v4ReplyTargetForbidden at open_
  simp only [not_or] at open_
  obtain ⟨_, back, limited, directed, group⟩ := open_
  have from_ : MaySendOwnSourceFields (hostAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) address))
      out.header.src := {
    own := by rw [reply.header_src]; exact asked.own
    not_this_network := by
      unfold v4IsThisNetwork; rw [reply.header_src]; change ¬ h.destination.val / 2 ^ 24 = 0; omega
    not_limited_broadcast := by
      unfold v4IsLimitedBroadcast; rw [reply.header_src]; exact fun top => narrow (.inl (by simpa using top))
    not_directed_broadcast := by
      rw [reply.header_src]
      show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
      rw [broadcast4_hostOf_iff]
      exact fun wide => narrow (.inr (.inr wide))
    not_multicast := by unfold v4IsMulticast; rw [reply.header_src]; change ¬ h.destination.val / 2 ^ 28 = 14; omega }
  refine asked.answer fun d source plain ⟨code, message⟩ => .inr ⟨out, rfl, Ipv4HostMaySendFields.spec {
      ttl_ne := by rw [reply.header_ttl]; omega
      source_ok := .inl from_.spec
      dest_not_this_network := by rw [reply.header_dst]; exact known
      loopback_off_network := fun _ => ⟨by
        unfold v4IsLoopback; rw [reply.header_src]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
        by rw [reply.header_dst]; exact back⟩
      link_broadcast_ok := nofun }, by rw [reply.header_dst]; exact directed, ?_, ?_⟩
  · rw [limit]
    exact EchoReplyForFields.spec {
      encodes := ⟨_, reply.encodes⟩, whole := reply.whole, ttl_pos := by rw [reply.header_ttl]; exact hops
      req_src_not_this_network := by rw [source]; exact known
      dst_not_this_network := by rw [reply.header_dst]; exact known
      dst_not_loopback := by rw [reply.header_dst]; exact back
      dst_not_limited_broadcast := by rw [reply.header_dst]; exact limited
      dst_not_multicast := by rw [reply.header_dst]; exact group
      c := code, id := request.identifier.bv, sq := request.sequence.bv, data := (payload4 w).drop 8, data' := sent
      request := message, src_specific := reply.header_src, protocol_icmp := reply.header_protocol
      payload_encodes := reply.icmp
      data_fits := by rw [reply.header_ihl, reply.header_total_length]; exact data
      return_route := by unfold ReturnRouteRule; rw [plain, source]; exact reply.header_dst }
  · rw [limit, key]
    exact outcome.imp_left fun ⟨f, one, carries, fits⟩ => .inl ⟨f, one, carries, fits⟩

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

open scoped Classical in
/-- `v4.echo` drops a request from this network. Else it answers with the data of the request. -/
private theorem echo_reads (request : fictionet_proto_ip.icmp.Echo) {p : Slice U8} (well : WellFormed4 (wire p.val))
    (header : h.header_len.val = v4HeaderLen (wire p.val)) (total : h.total_len.val = v4TotalLength (wire p.val))
    (long : 8 ≤ (payload4 (wire p.val)).length) :
    ∃ data, wire data.val = (payload4 (wire p.val)).drop 8 ∧ v4.echo mem host h request p =
      if v4IsThisNetwork h.source.bv then ok host else IpEffect.directEchoReply mem host h request data := by
  obtain ⟨network, readSource, value⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, is, _⟩; rw [is, Nat.shiftRight_eq_div_pow])
  have head := well.fields.header_le_total
  have inside := well.fields.total_le_len
  have length : (payload4 (wire p.val)).length = v4TotalLength (wire p.val) - v4HeaderLen (wire p.val) := by
    unfold payload4 slice v4HeaderLen at *; simp only [List.length_take, List.length_drop]; omega
  rw [wire_length] at inside
  obtain ⟨start, add, startIs⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  change start.val = h.header_len.val + 8 at startIs
  have ordered : start.val ≤ h.total_len.val := by omega
  have within : h.total_len.val ≤ p.length := by simp only [Slice.length]; omega
  obtain ⟨data, slice_, dataIs⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start, «end» := h.total_len }
        ⦃ sl => sl.val = p.val.slice start.val h.total_len.val ⦄ by
    step as ⟨sl, value⟩
    exact value)
  refine ⟨data, ?_, ?_⟩
  · rw [dataIs, startIs, header, total]
    unfold payload4 slice v4HeaderLen
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    congr 1
  · rw [IpEffect.echo_effect _ _ _ _ _ _ readSource, add, bind_ok, slice_, bind_ok]
    refine if_congr ⟨fun zero => ?_, fun zero => UScalar.eq_of_val_eq (value.trans zero)⟩ rfl rfl
    change h.source.val / 2 ^ 24 = 0
    rw [← value, zero]; rfl

/-- The reply to a target that is not forbidden is sent with the data cut to the MTU. -/
private theorem reply_cut (low : 28 ≤ c.mtu.val) (high : c.mtu.val ≤ 65535) (size : c.mtu.val ≤ host.icmp.size.val)
    (most : host.payload_max.1.val = c.mtu.val - 20)
    (open_ : v4.reply_target_forbidden mem host h.source = ok false)
    (sends : Host.sends_from4 mem host h.destination = ok true) (data : Slice U8) :
    ∃ cut, IpEffect.directEchoReply mem host h request data =
        v4.send mem host (h.destination, h.source) (.V4EchoReply request) cut ∧
      28 + cut.length ≤ c.mtu.val ∧ EchoData c.mtu.val (wire data.val) (wire cut.val) := by
  have choose (a b : Usize) : (if a < b then ok a else ok b) = ok (if a < b then a else b) := by split <;> rfl
  unfold IpEffect.directEchoReply
  rw [open_, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, sends, lift, bind_ok, choose]
  generalize room_ : core.num.Usize.saturating_sub (if (UScalar.cast .Usize host.payload_max.1 : Usize) <
    core.num.Usize.saturating_sub host.icmp.size v4.HEADER then UScalar.cast .Usize host.payload_max.1 else
    core.num.Usize.saturating_sub host.icmp.size v4.HEADER) 8#usize = room
  have space : room.val = c.mtu.val - 28 := by
    have path : (UScalar.cast .Usize host.payload_max.1 : Usize).val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, most, Nat.mod_eq_of_lt]
      have : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl bits => simp [UScalarTy.numBits, bits]
        | inr bits => simp [UScalarTy.numBits, bits]
      omega
    have slot : (core.num.Usize.saturating_sub host.icmp.size v4.HEADER).val = host.icmp.size.val - 20 := by
      rw [CodecMeaning.usize_sat_sub_val, IpEffect.v4_HEADER_eq]; rfl
    rw [← room_, CodecMeaning.usize_sat_sub_val]
    change _ - 8 = _
    split
    · rw [path]; omega
    · rename_i more
      have : ¬ (UScalar.cast .Usize host.payload_max.1 : Usize).val <
        (core.num.Usize.saturating_sub host.icmp.size v4.HEADER).val := more
      omega
  unfold EchoData
  simp only [wire_length]
  by_cases long : data.len > room
  · have long' : c.mtu.val - 28 < data.length := by rw [← space]; exact long
    obtain ⟨cut, run, value, length⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room } ⦃ sl =>
          sl.val = data.val.slice 0 room.val ∧ sl.length = room.val ⦄ by
      step as ⟨sl, value, length⟩; exact ⟨value, length⟩)
    simp only [Slice.length] at length long' ⊢
    refine ⟨cut, by rw [ite_eq_left long, run, bind_ok], by omega, ?_⟩
    rw [ite_eq_right (by omega), value, List.slice, List.drop_zero, wire_take]
    exact ⟨List.take_prefix _ _, by rw [List.length_take]; omega⟩
  · have short : ¬ room.val < data.length := long
    simp only [Slice.length] at short ⊢
    exact ⟨data, by rw [ite_eq_right long, bind_ok], by omega, by rw [ite_eq_left (by omega)]⟩

/-- **`v4.echo` answers an Echo Request as the rules allow.** It drops the request, or it sends the reply with `v4.send`,
which is no answer only where the queue is full. -/
theorem v4_echo_answer (laws : MemLaws mem) (config : host.config = c) (low : 28 ≤ c.mtu.val)
    (high : c.mtu.val ≤ 65535) (hops : 0 < c.hop_limit.val) {owed : List StackBoundary.Frame}
    (owes : Owes mem host.icmp owed) (size : c.mtu.val ≤ host.icmp.size.val)
    (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) (most : host.payload_max.1.val = c.mtu.val - 20)
    (table : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4 ∧
      host.v4_len.val ≤ s4.length ∧ s4.val.take host.v4_len.val = e4) {p : Slice U8}
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) address) e4 (wire p.val) link h request)
    (sends : Host.sends_from4 mem host h.destination = ok true) {hop : Option U32}
    (next : Host.next_hop4_for mem host h.destination h.source 0#u8 =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)))
    (lost : hop = none → ¬ ∃ hop,
      FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address) paths
        ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ hop) (t : Nat) :
    let answers := Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address) ipChoices t
      paths (wire p.val) link
    ∃ h', v4.echo mem host h request p = ok h' ∧
      ((h' = host ∧ answers .discard [] paths) ∨
        ∃ data owe, Sent4 mem c host owed h.destination h.source (.V4EchoReply request)
            (.echoReply 0 request.identifier.bv request.sequence.bv (wire data.val)) data data hop h' owe ∧
          ((owe = [] ∧ host.icmp.len.val = host.icmp.count.val) ∨ ∃ act, answers act owe paths)) := by
  intro answers
  obtain ⟨data, octets, ran⟩ := echo_reads (mem := mem) (host := host) request asked.well asked.header_len asked.total_len
    asked.long
  rw [ran]
  by_cases here : v4IsThisNetwork h.source.bv
  · exact ⟨host, ite_eq_left here, .inl ⟨rfl, asked.discarded (.inl here)⟩⟩
  rw [ite_eq_right here]
  obtain ⟨_, read, fits, same⟩ := table
  obtain ⟨forbidden, asks, told⟩ := ok_of_spec
    (reply_target_forbidden_spec mem c e4 e6 g4 g6 host _ read fits same h.source)
  cases forbidden with
  | true => exact ⟨host, by simp [IpEffect.directEchoReply, asks], .inl ⟨rfl, asked.discarded (.inr (told.mp rfl))⟩⟩
  | false =>
    have open_ : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv :=
      fun yes => nomatch told.mpr yes
    obtain ⟨cut, run, small, sent⟩ := reply_cut (request := request) low high size most asks sends data
    rw [octets] at sent
    obtain ⟨h', owe, post⟩ := v4_send_hop laws config low high owes size half h.destination h.source
      (.V4EchoReply request) (.inl (Eq.refl cut)) (.echoReply 0 request.identifier.bv request.sequence.bv (wire cut.val))
      rfl trivial (small.trans (by scalar_tac)) next
    refine ⟨h', run.trans post.run, .inr ⟨cut, owe, post, ?_⟩⟩
    rcases post.outcome with ⟨none_, _, big | noHop | full⟩ | ⟨_, f, out, one, _, frame, _⟩
    · omega
    · obtain ⟨out, bytes, reply⟩ := direct_echo_reply_witness h.destination h.source c.hop_limit request.identifier.bv
        request.sequence.bv (wire cut.val) (by rw [wire_length]; exact small.trans high)
      exact .inr ⟨_, asked.replied hops here open_ sent reply (.inr ⟨none_, lost noHop⟩)⟩
    · exact .inl ⟨none_, full⟩
    · have carries := frame.carries.carries small
      exact .inr ⟨_, asked.replied hops here open_ sent ⟨carries.1, frame.unfragmented, frame.ihl_eq,
        by rw [frame.total_length_eq, wire_length], frame.tos_zero, frame.ttl_eq, frame.protocol_icmp, frame.src_eq,
        frame.dst_eq, frame.payload_encodes⟩ (.inl ⟨f, one, carries, frame.fits⟩)⟩

/-- A host that no longer sends from the address asked gives no answer, and nothing changes. -/
theorem v4_echo_silent (table : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4 ∧
      host.v4_len.val ≤ s4.length) (request : fictionet_proto_ip.icmp.Echo) {p : Slice U8}
    (well : WellFormed4 (wire p.val)) (header : h.header_len.val = v4HeaderLen (wire p.val))
    (total : h.total_len.val = v4TotalLength (wire p.val)) (long : 8 ≤ (payload4 (wire p.val)).length)
    (ended : Host.sends_from4 mem host h.destination = ok false) : v4.echo mem host h request p = ok host := by
  obtain ⟨data, _, ran⟩ := echo_reads (mem := mem) (host := host) request well header total long
  obtain ⟨s4, read, fits⟩ := table
  obtain ⟨forbidden, asks, _⟩ := ok_of_spec
    (reply_target_forbidden_spec mem host.config _ ⟨[], []⟩ [] [] host s4 read fits rfl h.source)
  rw [ran]
  split
  · rfl
  · unfold IpEffect.directEchoReply
    rw [asks, bind_ok]
    cases forbidden <;> simp [ended]

end IpLayerV4
