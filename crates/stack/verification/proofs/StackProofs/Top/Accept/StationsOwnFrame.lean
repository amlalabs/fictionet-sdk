import LinkLayer.Top.Written
import IpLayer.Top.FrontWritten
import LinkLayer.Top.LookupsKept
import LinkLayer.Top.PreparedFrame
import LinkLayer.Top.PreparedRows
import LinkLayer.Top.StationKept
import StackProofs.Top.Accept.StationsRest
import StackProofs.Top.Accept.StationsTransportFrame
import StackProofs.Top.Accept.SynInFrame
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import StackProofs.Top.Glue.PollNetTraceWriteProducer
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # The station of the frame of a message of IP's own

A lower step writes a frame of Link's own, of ARP or of Neighbor Discovery, or one of a message that IP owes. The
second goes to the station of the hop that the message has (`LowerProduced.sent`), which is the right one (`LowerProduced.station`).
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerWire
open LinkLayerTop LinkEffect
open RfcFormIpReading (ipWire)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open Classical in
/-- An IPv4 message that IP owes is not for the host itself, and goes to the hop that the routes gave at `made`. This is now, or for
an ICMP message a time since the packet it answers came. A message of IGMP goes to its group, whatever the routes. -/
structure OwedRight (g : Program) (step : Step) (e4 : List Cidr4) (f : StackBoundary.Frame) (made : Int) : Prop where
  somewhere : v4Dst f.bytes ≠ 0
  away : v4Dst f.bytes ∉ (netsOf e4).map Prod.fst
  goes : ∃ hop : U32, f.nextHop = natBytes 4 hop.val ∧
    if GoesDirect (netsOf e4) (v4Src f.bytes) (v4Dst f.bytes) then hop.val = v4Dst f.bytes
    else NextHop (netsOf e4) g.routes made (v4Src f.bytes) (v4Dst f.bytes) hop.val ∧ bcastHop4 e4 hop = false
  timely : made = step.now ∨ (v4MF f.bytes = true → 48 ≤ (payload4 f.bytes).length) ∧
    ∃ came ∈ g.got ++ step.read.map (step.now, ·), ∃ packet,
      _root_.Link.Eth.carried (came.2.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
      IpLayerTop.Answers4 packet f.bytes ∧ came.1 ≤ made ∧ made ≤ step.now

variable {im : IpMemory} {s : stackOn! lm im}

/-- What Link has when IP is asked for its message, after Link had no frame of its own or only its clock went on. -/
private theorem entry_link {entry : stackOn! lm im} (called : LinkCalled .DEFAULT False s.link)
    (entered : tx.Stack.prepare_link lm.mem im.mem s = ok (none, entry) ∨
      ∃ link, fictionet_layer_link.Link.advance lm.mem s.link s.last_now = ok link ∧
        entry = { s with link := link }) :
    LinkCalled .DEFAULT False entry.link ∧ entry.link.medium = s.link.medium ∧
      (entry.link.ipv4_broadcasts = s.link.ipv4_broadcasts ∧ entry.link.broadcasts_len = s.link.broadcasts_len) ∧
      ∀ row ∈ LinkLearn.rows entry.link, LinkLearn.Live row entry.link.now →
        ∃ old ∈ LinkLearn.rows s.link, LinkLearn.Live old (advancedNow s.link.now s.last_now) ∧
          old.address = row.address ∧ old.link = row.link := by
  rcases entered with idle | ⟨_, ran, rfl⟩
  · obtain ⟨_, ran, -⟩ := prepare_link_native idle
    exact ⟨called.prepare ran, (StationLater.prepare ran).medium, (LookupsKept.prepare ran).broadcast_list,
      fun _ => prepare_row called ran⟩
  · cases Library.ok_inj ((advance_eq _ _ _).symm.trans ran)
    exact ⟨called.advance ran, rfl, ⟨rfl, rfl⟩, fun row member live => ⟨row, member, live, rfl, rfl⟩⟩

/-- What holds of the message `f` that IP writes next, if it is of IPv4, when `last` was the last one it wrote. -/
structure Front (e4 : List Cidr4) (last : Option StackBoundary.Frame) (f : StackBoundary.Frame) : Prop where
  long : 20 ≤ f.bytes.length
  legal : ∀ hop : U32, f.nextHop = natBytes 4 hop.val → bcastHop4 e4 hop = true → hop.val = v4Dst f.bytes
  /-- A later fragment is of ICMP and has the hop of the fragment before it. -/
  follows : v4FragmentOffset f.bytes ≠ 0 → v4Protocol f.bytes = 1 ∧ ∃ g, last = some g ∧ Host.key4 f.bytes = Host.key4 g.bytes ∧
    v4MF g.bytes = true ∧ g.nextHop = f.nextHop

/-- The IPv4 message `f` of IP's own has the hop the routes gave, if it is from an address of the interface and no later fragment.
-/
def HopRight (g : Program) (step : Step) (e4 : List Cidr4) (f : StackBoundary.Frame) : Prop :=
  v4FragmentOffset f.bytes = 0 → v4Src f.bytes ∈ (heldBy step.addressing false).map Prod.fst → ∃ made, OwedRight g step e4 f made

/-- The call that writes the message at the front of the ring sends that message. -/
private theorem sent_emit {room written : Slice U8} {now : U64} {ip after : StackEffect.StackIp im} {head}
    (front : Host.front (ipMem im) ip.host = ok (some head)) {f : StackBoundary.Frame}
    (hop : addrOf head.requested.next_hop = f.nextHop) (bytes : wire written.val = f.bytes) (tos : head.requested.tos.val = f.tos) :
    ipCallsSent [⟨.emit room written, now, ip, after⟩] = [(after.host.now.val, f)] := by
  obtain ⟨_, _, _⟩ := f
  cases hop; cases bytes; cases tos
  simp only [ipCallsSent, List.filterMap_cons, List.filterMap_nil, front, Result.match.ok]
  cases head.requested.next_hop <;> rfl

/-- **What a lower step writes on Ethernet** is a frame of Link's own, of ARP or of Neighbor Discovery, or carries the message that
IP owed first to the station of its hop. `owes`: `P` holds of the message that IP writes next. -/
theorem LowerProduced.sent {D : Type} {s' : stackOn! lm im} {now at_ : fictionet_core.Time} {calls : List (IpCallAt im)}
    {went : iface.Went} {write : DeviceTransmitFrame D} (made : LowerProduced s s' now calls went [.wrote at_ write])
    (writes : ipCallsWriting calls ≠ []) (called : LinkCalled .DEFAULT False s.link) (ethernet : s.link.medium = .Ethernet)
    (broadcasts : BroadcastsOf s.link (liveAddrs4 s.ip)) {claimed : List (Nat × List U8)}
    (heard : ∀ row ∈ LinkLearn.rows s.link, LinkLearn.Live row (advancedNow s.link.now s.last_now) →
      (row.address.val, row.link.val) ∈ claimed)
    {P : StackBoundary.Frame → Prop} (owes : ∀ {plan ready}, tx.Stack.prepare_lower lm.mem im.mem s = ok (some (.Ip plan), ready) →
      IpLayerTop.NextOwed (ipMem im) ready.ip P) :
    (word write.operation.emitted.val 12 ≠ 0x0800 ∧ (word write.operation.emitted.val 12 = 0x86DD →
        octet write.operation.emitted.val 20 = 0 ∨ octet write.operation.emitted.val 20 = 58)) ∧
        ipCallsSent (ipCallsWriting calls) = [] ∨
      ∃ t f, ipCallsSent (ipCallsWriting calls) = [(t, f)] ∧ P f ∧
        (∀ i, octet write.operation.emitted.val (14 + i) = byteAt f.bytes i) ∧
        (word write.operation.emitted.val 12 = 0x0800 → f.nextHop.length = 4) ∧
        (f.nextHop.length = 4 → 20 ≤ f.bytes.length → Has f write.operation.emitted.val ∧ ∃ hop : U32, f.nextHop = natBytes 4
            hop.val ∧
          GoesToStation (netsOf (liveAddrs4 s.ip)) claimed hop.val write.operation.emitted.val) := by
  cases made with
  | unwritten _ none_ => exact absurd none_ writes
  | link prepared one _ _ emit _ is =>
    cases prepare_lower_spec prepared with
    | link _ _ _ prep => exact .inl ⟨is ▸ ⟨emit_not_ipv4 prep emit, emit_next6 prep emit⟩, by rw [one]; rfl⟩
  | @ip write _ plan room written framed wire_ prepared one used fits ran behind wrapped _ carries _ is =>
    obtain ⟨entry, planned, -, -, -, link⟩ := native_prepare_lower_owed_plan_with_entry prepared
    obtain ⟨called, medium, ⟨same, count⟩, rows⟩ := entry_link called (link.imp (·.2) (·.2))
    rw [ethernet] at medium
    obtain ⟨_, linkHeader, ipRan, headed, request, linkLen, size⟩ := planned.headers
    have linkFits : plan.link_len.val ≤ plan.total.val := planned.linkFits
    have asked : room.length = plan.total.val - plan.link_len.val := by
      rw [Slice.length, used, List.length_drop, List.length_take, Nat.min_eq_left fits]
    have filled : framed.length = plan.total.val := by
      have same : written.val.length = _ := (IpLayerTop.emit_length ran).trans asked
      rw [Slice.length, behind, List.length_append, same, List.length_take, Nat.min_eq_left (linkFits.trans fits)]
      omega
    obtain ⟨f, holds, hop, bytes, tos⟩ := owes prepared (.of_prepare ipRan) (asked.trans size) ran
    have offset : plan.link_len.val = 14 := by
      rw [linkLen, native_link_header_payload_offset headed, (StationLater.header headed).medium, medium]
    have headerFits : 14 ≤ wire_.val.length := by
      have same : wire_.val.length = _ := (LinkLayerTop.Written.wrap wrapped).length.trans filled
      omega
    have typed : word write.emitted.val 12 = word wire_.val 12 := by
      rw [is, word, word, octet_append _ (by omega), octet_append _ (by omega)]
    have carried : write.emitted.val.drop 14 = written.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
      rw [is, List.drop_append_of_le_length headerFits, ← offset, carries]
    refine .inr ⟨s'.ip.host.now.val, f, ?_, holds, fun i => ?_, fun ipv4 => ?_, fun four long => ?_⟩
    · rw [one]; exact sent_emit ((IpLayerTop.Offered.of_prepare ipRan).front StackDriven.ipMem_laws) hop bytes tos
    · change octet write.emitted.val _ = _
      rw [← octet_drop, carried, octet_zeros, ← bytes]; exact (byteAt_ipWire ..).symm
    · obtain ⟨to_, isV4⟩ := wrap_ipv4 called medium headed wrapped (typed.symm.trans ipv4)
      rw [← hop, ← request, isV4]
      simp [addrOf]
    · obtain ⟨to_, isV4⟩ : ∃ to_, plan.request.next_hop = .V4 to_ := by
        rw [← hop, ← request] at four
        cases to_ : plan.request.next_hop with
        | V4 a => exact ⟨a, rfl⟩
        | V6 a => rw [to_] at four; simp [addrOf] at four
      refine ⟨⟨long, typed.trans (wrap_ipv4_type called medium headed wrapped isV4), _, by
        rw [← bytes]; exact (congrArg ipWire carried).trans (wire_append ..)⟩, core.num.U32.from_be_bytes to_, ?_, ?_⟩
      · rw [← hop, ← request, isV4]; exact (u32_from_be_bytes_wire to_).symm
      obtain ⟨_, history⟩ := called.told
      have station := wrap_station history medium isV4 headed (by omega) wrapped
      refine goesTo_of_station (link := entry.link) (by rw [BroadcastsOf, same, count]; exact broadcasts)
          (fun row member live => ?_)
        (by change LinkLayerTop.Station _ _ _ (write.emitted.val.take 6); rwa [is, List.take_append_of_le_length (by omega)])
      obtain ⟨old, member, live, address, link⟩ := rows row member live
      rw [← address, ← link]; exact heard old member live

/-- **An IPv4 frame of a lower step goes to the right station.** `owes`: the message that IP writes next has the hop the routes gave
(`HopRight`), or that of the fragment before it (`Front`), which one of the frames `sent` carried (`left`). `single`: no router is a
group; `set_routes` refuses such a route. -/
theorem LowerProduced.station {D : Type} {s' : stackOn! lm im} {now at_ : fictionet_core.Time} {calls : List (IpCallAt im)}
    {went : iface.Went} {write : DeviceTransmitFrame D} (made : LowerProduced s s' now calls went [.wrote at_ write])
    (writes : ipCallsWriting calls ≠ [])
    (called : LinkCalled .DEFAULT False s.link) (ethernet : s.link.medium = .Ethernet) {g : Program} {step : Step}
    (settings : HasSettings s (heldBy step.addressing false) g.routes)
    (heard : ∀ row ∈ LinkLearn.rows s.link, LinkLearn.Live row (advancedNow s.link.now s.last_now) →
      (row.address.val, row.link.val) ∈ toldBy g step)
    {last : Option StackBoundary.Frame} {before : List (List U8)} (left : LastLeft (toldBy g step) (g.sent.map Prod.snd ++ before)
        last)
    (owes : ∀ {plan ready}, tx.Stack.prepare_lower lm.mem im.mem s = ok (some (.Ip plan), ready) →
      IpLayerTop.NextOwed (ipMem im) ready.ip
        fun f => f.nextHop.length = 4 → Front (liveAddrs4 s.ip) last f ∧ HopRight g step (liveAddrs4 s.ip) f)
    (ipv4 : word write.operation.emitted.val 12 = 0x0800)
    (own : long write.operation.emitted.val 26 ∈ (heldBy step.addressing false).map Prod.fst)
    (single : ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14) :
    RightStation g step before write.operation.emitted.val := by
  obtain ⟨⟨other, -⟩, -⟩ | ⟨_, f, -, holds, -, four, carries⟩ :=
      LowerProduced.sent made writes called ethernet settings.broadcasts heard owes
  · exact absurd ipv4 other
  obtain ⟨front, right⟩ := holds (four ipv4)
  obtain ⟨has, hop, same, station⟩ := carries (four ipv4) front.long
  obtain ⟨-, -, pad, octets⟩ := id has
  have long_ := front.long
  have source : long _ 26 = v4Src f.bytes := long_carried (i := 12) octets (by omega)
  have destination : long _ 30 = v4Dst f.bytes := long_carried (i := 16) octets (by omega)
  have offset : word _ 20 % 2 ^ 13 = v4FragmentOffset f.bytes := congrArg (· % 2 ^ 13) (word_carried (i := 6) octets (by omega))
  by_cases first : v4FragmentOffset f.bytes = 0
  · obtain ⟨made, right⟩ := right first (source ▸ own)
    obtain ⟨chosen, hopIs, goes⟩ := right.goes
    obtain rfl : hop = chosen := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (same.symm.trans hopIs))
    rw [← source, ← destination] at goes
    exact rightStation_of_hop (offset.trans first) settings.held settings.valid station (destination ▸ right.somewhere)
      (by rw [settings.held, destination]; exact right.away) goes
      (right.timely.imp_right fun ⟨long, came, there, _, came_, replies, since, before⟩ =>
        ⟨(octet_carried (i := 9) octets (by omega)).trans replies.1.1, came, there,
          repliesTo_of_answers came_ octets front.long long first replies, since, before⟩) single
  · obtain ⟨own, e, rfl, datagram, more, hops⟩ := front.follows first
    unfold RightStation
    simp only [offset, ne_eq, first, not_false_eq_true, ↓reduceIte, settings.held]
    exact left.goesAlong datagram more hops has own same station fun all =>
      (front.legal hop same ((bcastHop4_iff _ _).mpr all)).trans destination.symm

#print axioms LowerProduced.sent
#print axioms LowerProduced.station

end StackAccept
