import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Written
import IpLayer.Top.FrontWritten
import LinkLayer.Top.LookupsKept
import LinkLayer.Top.PreparedFrame
import LinkLayer.Top.PreparedRows
import LinkLayer.Top.StationKept
import StackProofs.Top.Accept.StationsReplies
import StackProofs.Top.Accept.StationsTransportFrame
import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import StackProofs.Top.Glue.PollNetTraceWriteProducer
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # The station of the frame of a message of IP's own

A lower step writes a frame of Link's own, of ARP or of Neighbor Discovery, or one of a message that IP owes. The
second goes to the station of the hop that the message has (`LowerProduced.station`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerWire
open LinkLayerTop LinkEffect
open RfcFormIpReading (ipWire)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open Classical in
/-- An IPv4 message that IP owes goes to the hop that the routes gave at `made`. This is now, or for an ICMP message a
time since the packet it answers came. A message of IGMP goes to its group, whatever the routes. -/
structure OwedRight (g : Program) (step : Step) (e4 : List Cidr4) (f : StackBoundary.Frame) (made : Int) : Prop where
  somewhere : v4Dst f.bytes ≠ 0
  goes : ∃ hop : U32, f.nextHop = natBytes 4 hop.val ∧
    if Straight (netsOf e4) (v4Src f.bytes) (v4Dst f.bytes) ∨ v4Dst f.bytes = 0 ∨ ToAll (netsOf e4) (v4Dst f.bytes) ∨
        v4Dst f.bytes / 2 ^ 28 = 14 then hop.val = v4Dst f.bytes
    else NextHop (netsOf e4) g.routes made (v4Src f.bytes) (v4Dst f.bytes) hop.val ∧ bcastHop4 e4 hop = false
  timely : made = step.now ∨ (v4MF f.bytes = true → 48 ≤ (payload4 f.bytes).length) ∧
    ∃ came ∈ g.got ++ step.read.map (step.now, ·), ∃ packet,
      _root_.Link.Eth.carried (came.2.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
      IpLayerTop.Answers4 packet f.bytes ∧ came.1 ≤ made ∧ made ≤ step.now

variable {R MB : Usize} {s : stackOn! lm R MB}

/-- What Link has when IP is asked for its message, after Link had no frame of its own or only its clock went on. -/
private theorem entry_link {entry : stackOn! lm R MB} (called : LinkCalled .DEFAULT False s.link)
    (entered : tx.Stack.prepare_link lm.mem s = ok (none, entry) ∨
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

/-- An IPv4 message `f` of IP's own is whole, and has the hop the routes gave if it is from an address of the interface. -/
def HopRight (g : Program) (step : Step) (e4 : List Cidr4) (f : StackBoundary.Frame) : Prop :=
  f.nextHop.length = 4 → 20 ≤ f.bytes.length ∧
    (v4Src f.bytes ∈ (heldBy step.addressing false).map Prod.fst → ∃ made, OwedRight g step e4 f made)

/-- **An IPv4 frame of a lower step goes to the right station.** `owes`: the message that IP writes next has the hop
the routes gave (`HopRight`). `single`: no router is a group; `set_routes` refuses such a route. -/
theorem LowerProduced.station {D : Type} {s' : stackOn! lm R MB} {now at_ : time.Instant} {calls : List (IpCallAt R MB)}
    {went : iface.Went} {write : DeviceTransmitFrame D} (made : LowerProduced s s' now calls went [.wrote at_ write])
    (writes : ipCallsWriting calls ≠ [])
    (called : LinkCalled .DEFAULT False s.link) (ethernet : s.link.medium = .Ethernet) {g : Program} {step : Step}
    (settings : HasSettings s (heldBy step.addressing false) g.routes)
    (heard : ∀ row ∈ LinkLearn.rows s.link, LinkLearn.Live row (advancedNow s.link.now s.last_now) →
      (row.address.val, row.link.val) ∈ g.named ++ (g.got.map Prod.snd ++ step.read).filterMap claims)
    (owes : ∀ {plan ready}, tx.Stack.prepare_lower lm.mem s = ok (some (.Ip plan), ready) →
      IpLayerTop.NextOwed (ipMem R MB) ready.ip (HopRight g step (liveAddrs4 s.ip)))
    (ipv4 : word write.operation.emitted.val 12 = 0x0800)
    (own : long write.operation.emitted.val 26 ∈ (heldBy step.addressing false).map Prod.fst)
    (single : ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14) :
    RightStation g step write.operation.emitted.val := by
  cases made with
  | unwritten _ none_ => exact absurd none_ writes
  | link prepared _ _ _ emit _ is =>
    cases prepare_lower_spec prepared with
    | link _ _ _ prep => exact absurd (is ▸ ipv4) (emit_not_ipv4 prep emit)
  | @ip write _ plan room written framed wire_ prepared _ used fits ran behind wrapped _ carries _ is =>
    change word write.emitted.val 12 = 0x0800 at ipv4
    change RightStation g step write.emitted.val
    obtain ⟨entry, planned, -, -, -, link⟩ := native_prepare_lower_owed_plan_with_entry prepared
    obtain ⟨called, medium, ⟨same, count⟩, rows⟩ := entry_link called (link.imp (·.2) (·.2))
    rw [ethernet] at medium
    obtain ⟨_, linkHeader, -, front, headed, request, linkLen, size⟩ := planned.headers
    have linkFits : plan.link_len.val ≤ plan.total.val := planned.linkFits
    have asked : room.length = plan.total.val - plan.link_len.val := by
      rw [Slice.length, used, List.length_drop, List.length_take, Nat.min_eq_left fits]
    have filled : framed.length = plan.total.val := by
      have same : written.val.length = _ := (IpLayerTop.emit_length ran).trans asked
      rw [Slice.length, behind, List.length_append, same, List.length_take, Nat.min_eq_left (linkFits.trans fits)]
      omega
    obtain ⟨f, answers, hop, bytes⟩ := owes prepared front (asked.trans size) ran
    have offset : plan.link_len.val = 14 := by
      rw [linkLen, native_link_header_payload_offset headed, (StationLater.header headed).medium, medium]
    have headerFits : 14 ≤ wire_.val.length := by
      have same : wire_.val.length = _ := (LinkLayerTop.Written.wrap wrapped).length.trans filled
      omega
    have typed : word wire_.val 12 = 0x0800 := by
      rwa [is, word, octet_append _ (by omega), octet_append _ (by omega)] at ipv4
    obtain ⟨to_, isV4⟩ := wrap_ipv4 called medium headed wrapped typed
    rw [← request, isV4] at hop
    obtain ⟨header, answers⟩ := answers (by rw [← hop]; simp [addrOf])
    have carried : ipWire (write.emitted.val.drop 14) =
        f.bytes ++ ipWire (List.replicate (plan.frame_len.val - plan.total.val) 0#u8) := by
      rw [is, List.drop_append_of_le_length headerFits, ← offset, carries, ← bytes]; exact wire_append ..
    have source : long write.emitted.val 26 = v4Src f.bytes := long_carried (i := 12) carried (by omega)
    obtain ⟨made, right⟩ := answers (source ▸ own)
    obtain ⟨chosen, hopIs, goes⟩ := right.goes
    have destination : long write.emitted.val 30 = v4Dst f.bytes := long_carried (i := 16) carried (by omega)
    obtain rfl : core.num.U32.from_be_bytes to_ = chosen := UScalar.eq_of_val_eq
      (natBytes4_inj _ _ (u32_lt _) (u32_lt _) ((u32_from_be_bytes_wire to_).trans (hop.trans hopIs)))
    obtain ⟨_, history⟩ := called.told
    have station := wrap_station history medium isV4 headed (by omega) wrapped
    rw [← source, ← destination] at goes
    refine rightStation_of_hop (link := entry.link) settings.held settings.valid ?_ (fun row member live => ?_)
      (by rwa [is, List.take_append_of_le_length (by omega)]) (destination ▸ right.somewhere) goes
      (right.timely.imp_right fun ⟨long, came, there, _, came_, replies, since, before⟩ =>
        ⟨(octet_carried (i := 9) carried (by omega)).trans replies.1.1, came, there,
          repliesTo_of_answers came_ carried header long replies, since, before⟩) single
    · rw [BroadcastsOf, same, count]; exact settings.broadcasts
    · obtain ⟨old, member, live, address, link⟩ := rows row member live
      rw [← address, ← link]; exact heard old member live

#print axioms LowerProduced.station

end StackAccept
