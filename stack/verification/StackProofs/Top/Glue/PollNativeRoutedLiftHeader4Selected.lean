import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollAnyIpSendEvent

/-! Native readback of an IPv4 header the host refuses for its route or its
size, on the routed IP invariant with any installed static routes: the earliest
longest-prefix row, the hop it gives, and the datagram the request describes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The route row behind a native IPv4 refusal: the earliest longest-prefix row
at the header clock gives no usable hop for `NoRoute`, and a hop for
`TooLarge`. No other refusal reads a route. -/
def NativeNever4Selected (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (rq : IpSend U32 Unit) (clock : U64)
    (why : fictionet_interface_datagrams.SendRefusal) (selected : Option U32) : Prop :=
  ∃ (sa da : Array U8 4#usize) (hop : Option U32),
    rq.source = .V4 sa ∧ rq.destination = .V4 da ∧
    OrderedRoute4Match r4 (core.num.U32.from_be_bytes da).bv clock.val selected ∧
    senderHop4 c e4 r4 redir clock selected (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos = hop ∧
    ((why = .NoRoute ∧ hop = none) ∨ ∃ most nextHop, why = .TooLarge most ∧ hop = some nextHop)

private theorem header4_never_readback
    {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit} {src dst : U32}
    {address : Option addresses.Address} {why : fictionet_interface_datagrams.SendRefusal}
    (header : Host.header4 (ipMem R MB) s.host rq src dst address = ok (.Never why)) :
    (why = .NoRoute ∧ address = none) ∨ ∃ most hop, why = .TooLarge most ∧ address = some hop := by
  unfold fictionet_layer_ip.Host.header4 at header
  obtain ⟨most, _, tail⟩ := CodecMeaning.bind_eq_ok header
  obtain ⟨answer, offered, tail⟩ := CodecMeaning.bind_eq_ok tail
  cases answer with
  | Now hd =>
    simp only [bind_ok, ↓reduceIte] at tail
    obtain ⟨df, _, tail⟩ := CodecMeaning.bind_eq_ok tail
    cases df with
    | Set => simp at tail
    | Clear =>
      simp only [bind_ok, ↓reduceIte] at tail
      obtain ⟨wake, _, tail⟩ := CodecMeaning.bind_eq_ok tail
      cases wake <;> simp at tail
  | Later => simp at tail
  | Never f =>
    have same : f = why := by simpa using tail
    subst same
    cases (IpEffect.header_to_effect rq v4.HEADER most address (.Never f)).mp offered with
    | noRoute => exact .inl ⟨rfl, rfl⟩
    | tooLarge _ => exact .inr ⟨_, _, rfl, rfl⟩

/-- An IPv4 header refused for its route or its size has legal arguments, and
its refusal is the one the selected row gives. -/
theorem ipNativeRouted_header4_never_selected {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}
    {sa da : Array U8 4#usize} {why : fictionet_interface_datagrams.SendRefusal}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why))
    (legal : why ≠ .Arguments) :
    let src := core.num.U32.from_be_bytes sa
    let dst := core.num.U32.from_be_bytes da
    (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
    (SendSource4 c e4 r4 s.host.now rq src dst) ∧
    dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
    ∃ selected, NativeNever4Selected c e4 r4 (redirOf s.host) rq s.host.now why selected := by
  intro src dst
  have top (x : U32) : ∃ r, x >>> 24#i32 = ok r ∧ r.val = x.val / 2 ^ 24 :=
    ok_of_spec (show x >>> 24#i32 ⦃ r => r.val = x.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨s24, hs24, hs24v⟩ := top src
  obtain ⟨d24, hd24, hd24v⟩ := top dst
  have ttl (nonzero : IpEffect.ttl4 s.host rq ≠ 0#u8) : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
    intro zero
    apply nonzero
    unfold IpEffect.ttl4
    rw [inv.stored]
    exact UScalar.eq_of_val_eq (by rw [zero]; rfl)
  have routed (sourceOk : s24 ≠ 0#u32 → e4.any (fun e => e.address == src) = true ∨
        takenSender4 c e4 r4 s.host.now src = true)
      (run : IpEffect.Route4 (ipMem R MB) s.host rq s24 src dst (.Never why)) :
      dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
      ∃ selected, NativeNever4Selected c e4 r4 (redirOf s.host) rq s.host.now why selected := by
    cases run with
    | badDestination _ _ => exact absurd rfl legal
    | @routed _ hop _ _ first notZero notLoopback found made refused =>
      cases Library.ok_inj (first.symm.trans hd24)
      obtain ⟨selected, ordered, native⟩ := ipNativeRouted_hop4_selected inv hs24v sourceOk found
      refine ⟨fun h => notZero (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl)),
        fun h => notLoopback (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl)),
        selected, sa, da, hop, source, destination, ordered, native, ?_⟩
      rcases header4_never_readback refused with ⟨reason, address⟩ | ⟨most, _, reason, address⟩ <;>
        subst address <;> cases made
      · exact .inl ⟨reason, rfl⟩
      · exact .inr ⟨most, _, reason, rfl⟩
  have run := (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Never why)).mp header
  cases run with
  | mixed _ src6 => rw [source] at src6; cases src6
  | zeroTtl _ _ _ => exact absurd rfl legal
  | unspecifiedRefused _ _ _ _ _ _ => exact absurd rfl legal
  | unowned _ _ _ _ _ _ _ => exact absurd rfl legal
  | unspecified dest srcEq nonzero shifted zero initial run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (shifted.symm.trans hs24)
    rw [IpEffect.initialization4_eq] at initial
    have boot : (rq.initializing && decide (rq.protocol = UDP) &&
        decide (src = 0#u32) && decide (dst = core.num.U32.MAX)) = true := Library.ok_inj initial
    simp only [Bool.and_eq_true, decide_eq_true_eq] at boot
    obtain ⟨⟨⟨initializing, protocol⟩, srcZero⟩, dstMax⟩ := boot
    exact ⟨ttl nonzero, Or.inl ⟨by rw [← hs24v, zero]; rfl, initializing,
      by rw [protocol]; unfold UDP; rfl, by rw [srcZero]; rfl, by rw [dstMax]; rfl⟩,
      routed (fun h => absurd zero h) run⟩
  | held dest srcEq nonzero shifted assigned holds run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (shifted.symm.trans hs24)
    obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
    obtain ⟨answer, ran, value⟩ := ok_of_spec (holds4_spec (ipMem R MB) s.host addrs read bound src)
    rw [Library.ok_inj (ran.symm.trans holds), entries] at value
    have held : e4.any (fun e => e.address == src) = true := by
      rw [show (e4.any fun e => e.address == src) = e4.any fun e => decide (e.address = src) from
        List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]]
      exact value.symm
    exact ⟨ttl nonzero, Or.inr ⟨fun h => assigned (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl)), .inl held⟩,
      routed (fun _ => .inl held) run⟩
  | @anyIp _ _ top _ dest srcEq nonzero shifted assigned holds ours run =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    cases addresses.Address.V4.inj (srcEq.symm.trans source)
    cases Library.ok_inj (shifted.symm.trans hs24)
    obtain ⟨is, route⟩ := inv.taken_of_anyIp (top := s24) holds ours run (fun same => by cases same; exact legal rfl)
    exact ⟨ttl nonzero, Or.inr ⟨fun h => assigned (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl)), .inr is⟩,
      routed (fun _ => .inr is) route⟩
  | v6 dest _ _ | v6Refused dest _ => rw [destination] at dest; cases dest

/-- The datagram of a legal IPv4 request that fits 65535 octets, with its exact
total length. -/
theorem ipNativeRouted_datagram4 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ttl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (sourceOk : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (defined : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (notLoopback : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool) (pay : List UInt8) (fits : 20 + pay.length ≤ 65535) :
    ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq pay) dg (floorHeld := floorHeld) ∧
      dg.header.totalLength.toNat = 20 + pay.length := by
  have bound : 20 + pay.length ≤ Usize.max := by
    have limit : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
    change 65535 ≤ Usize.max at limit
    omega
  let buf := mkBuf 20 pay bound
  have size : buf.length = 20 + pay.length := mkBuf_length 20 pay bound
  obtain ⟨_, dg, written⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) inv.cfgOk rq sa da buf 0
    source destination (by omega) (by omega) ttl sourceOk defined notLoopback floorHeld
  have payload : wire (buf.val.drop 20) = pay := by rw [wire_drop]; exact mkBuf_drop 20 pay bound
  exact ⟨dg, by simpa only [payload] using written.built, by rw [written.total_length, size]⟩

/-- On the reached cache, which holds no IPv4 route but the active Redirect, the
first hops of an IPv4 request are exactly the native hop of the selected row. -/
theorem ipNativeRouted_firstHop4_selected {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}
    {sa da : Array U8 4#usize} {selected : Option U32} {clock : U64}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (ordered : OrderedRoute4Match r4 (core.num.U32.from_be_bytes da).bv clock.val selected)
    (pay hop : List UInt8) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderOf c e4 e6 r4 r6 clock rq)) q.paths (sendKey (sendOf rq pay)) hop ↔
      ∃ y, senderHop4 c e4 r4 (redirOf s.host) clock selected (core.num.U32.from_be_bytes sa)
        (core.num.U32.from_be_bytes da) rq.tos = some y ∧ hop = natBytes 4 y.val := by
  have noRow : r4 = [] → selected = none := by
    intro empty
    cases selected with
    | none => rfl
    | some gateway =>
      have row := ordered.toLongestPrefixRoute4
      rw [empty] at row
      obtain ⟨_, member, _⟩ := row
      cases member
  have key : sendKey (sendOf rq pay) = ⟨false, natBytes 4 (core.num.U32.from_be_bytes sa).val,
      natBytes 4 (core.num.U32.from_be_bytes da).val, rq.tos.val⟩ := by
    simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, source, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire]
  rw [key, senderOf_v4 source destination]
  exact firstHop4_sender (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed inv.paths
    inv.redirUsable noStale selected noRow _ _ _ hop)

/-- One event from a step under the selected IPv4 row of the reached state, at the host with the
source of the request among its own. -/
theorem ipNativeEvolvedStep_routed4_of_selected
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {st : IpEvolvedState} {rq : IpSend U32 Unit} {sa da : Array U8 4#usize}
    {ev : Whole.Ev} {dst : BitVec 32} {selected : Option U32} {clock : U64}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (anyIp : st.anyIp = c.any_ip)
    (addressed : st.addrs4 = e4) (rows : st.routes4 = r4)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (steady : ¬ ev.Reconfig) (plain : sendsError6 ev = false) (datagram : arrivingDatagram ev = none)
    (aged : clock.val = st.q.aged) (ordered : OrderedRoute4Match r4 dst clock.val selected)
    (step : Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      (senderOf c e4 e6 r4 r6 clock rq)) ipChoices st.q ev st.q) :
    IpNativeEvolvedStep c₀ st
      (sendEv ev clock (senderOf c e4 e6 r4 r6 clock rq) selected none) st := by
  refine sendEv_step (q' := st.q) steady plain aged ?_ datagram ?_ (fun _ h => nomatch h) (by rw [host]; exact step)
  · rw [senderOf_v4 source destination]
    exact senderAddress4_taking anyIp addressed rows host
  · rintro gateway rfl
    exact ⟨dst, by rw [rows]; exact ordered.toLongestPrefixRoute4⟩

#print axioms ipNativeRouted_header4_never_selected
#print axioms ipNativeRouted_datagram4
#print axioms ipNativeRouted_firstHop4_selected
#print axioms ipNativeEvolvedStep_routed4_of_selected

end StackGlue.Poll
