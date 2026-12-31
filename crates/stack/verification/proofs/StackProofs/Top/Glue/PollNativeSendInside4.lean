import IpLayer.Top.Inside.Answer
import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.Inside.HeaderSource
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Inside.Send4
import IpLayer.Top.Inside.Wrap
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Wrap
import StackProofs.Top.Glue.PollNativeArriveInside
import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4HeaderReplay

/-! # An IPv4 datagram that a transport sends to the host itself goes on IP's record

`wrap_inside` returns when `header_inside` gave a header, and what it wrote is on its way inside the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
      {but : List UInt8 → Prop}

/-- An IPv4 send to the host itself has addresses and a hop limit that are allowed. -/
def MaySend4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (s : StackDriven.IpState im) (rq : IpSend U32 Unit)
    (dst : U32) : Prop :=
  ∃ sa, rq.source = .V4 sa ∧ (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
    SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) dst ∧
    (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127)

/-- What may be sent may still be sent when IP's clock goes on, since IP's clock is already there when it holds a route. -/
theorem IpNativeEvolvedInv.maySend4_at {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (settled : HasRoutes s → s.host.now = now) {dst : U32} (may : MaySend4 c e4 r4 s rq dst) :
    MaySend4 c e4 r4 { s with host := { s.host with now } } rq dst := by
  obtain ⟨sa, source, ttl, from_, top⟩ := may
  refine ⟨sa, source, ttl, from_.imp id (.imp id (.imp id fun takes => ?_)), top⟩
  rwa [settled (.of_routes4 fun none_ => by
    rw [← inv.routes4Take, none_, takenSender4_nil] at takes; cases takes)] at takes

/-- What the host sends from is a source that a send may have. -/
theorem IpNativeEvolvedInv.sendSource4 {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {src dst : U32}
    (sends : SendsFrom4 (ipAdmissionView s.host) rq src dst) : SendSource4 c e4 r4 s.host.now rq src dst := by
  obtain ⟨rfl, booting, protocol, rfl⟩ | ⟨set, own⟩ := sends
  · exact .inl ⟨rfl, booting, by rw [protocol]; unfold UDP; rfl, rfl, rfl⟩
  · obtain ⟨takes, holds, takesRun, holdsRun, wideRun, holdsIs, is⟩ := inv.takenSender4_run src
    have reads := inv.sender_reads.1
    rw [IpAdmissionView.sends4, Library.ok_inj ((reads.holds4_run _).symm.trans holdsRun),
      Library.ok_inj ((reads.takes4_run _).symm.trans takesRun),
        Library.ok_inj ((reads.broadcast4_run _).symm.trans wideRun)] at own
    refine .inr ⟨set, ?_⟩
    cases holds with
    | true => exact .inl (inv.held4 holdsRun)
    | false => exact .inr (by rw [is]; simpa using own)

/-- An IPv4 send inside the host that is not refused for its arguments may be sent, if the host receives datagrams of its length. -/
theorem IpNativeEvolvedInv.header_inside4 {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (destination : rq.destination = .V4 da) {answer} (header : Ip.header_inside (ipMem im) s rq = ok answer)
    (legal : answer ≠ .Never .Arguments := by nofun) :
    MaySend4 c e4 r4 s rq (core.num.U32.from_be_bytes da) ∧
      ∃ most : U32, most.val + 20 = receives4 (hostOf c e4 e6 g4 g6) q ∧ SizedAnswer rq most answer := by
  obtain ⟨sa, most, source, ttl, from_, -, zero, loopback, limit, sized⟩ := inv.sender_reads.1.header_inside4 destination header
      legal
  rw [inv.cfgEq] at ttl
  exact ⟨⟨sa, source, fun none_ => ttl (UScalar.eq_of_val_eq none_), inv.sendSource4 from_, ⟨zero, loopback⟩⟩,
    most, inv.routed.receives4 (destination ▸ limit), sized⟩

/-- The source of a send that gets a header inside the host is an address of the host itself. -/
private theorem IpNativeUnifiedAt.source_self4
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (destination : rq.destination = .V4 da)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.source) := by
  obtain ⟨_, _, -, -, -, own | all, -⟩ := atSt.inv.sender_reads.1.header_inside4 destination header nofun
  · obtain ⟨_, ran, same⟩ := atSt.routedAt.takes_itself rq.source
    exact ipAddrOf_eq _ ▸ same.mp (Library.ok_inj (ran.symm.trans own))
  · have single := atSt.routedAt.self_single4 (d := core.num.U32.from_be_bytes da) (by
      rw [u32_from_be_bytes_wire]; rwa [destination] at self)
    rw [all] at single
    exact absurd single (by decide)

/-- **An IPv4 datagram to an address of the host itself is written, and its send goes on the record.** It arrives next. -/
theorem IpNativeUnifiedAt.sends_inside4
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow now = now) (here : s.host.now = now)
    (destination : rq.destination = .V4 da) (may : MaySend4 c e4 r4 s rq (core.num.U32.from_be_bytes da))
    (fits : 20 + rq.payload.val ≤ receives4 (hostOf c e4 e6 st.groups4 st.groups6) st.q)
    (self : st.ToSelf c₀ now.val (RfcFormIpReading.ipAddrOf rq.destination)) (other : rq.protocol.val ≠ 1) {out : Slice U8}
    (length : out.length = 20 + rq.payload.val) :
    ∃ host out' sent4 sent, Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      WentInside sent now rq (out.val.drop 20) out'.val ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l sent now ∧ host.now = now ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with host } (l ++ sent)
          (h ++ [.above (.unit rq (out.val.drop 20))])
        { st with q := { st.q with sent4 } } (.sent now.val ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩
            []) but ∧
      Simple4 (wire out'.val) ∧ v4Protocol (wire out'.val) = rq.protocol.val ∧
      source4 (wire out'.val) = RfcFormIpReading.ipAddrOf rq.source ∧
      destination4 (wire out'.val) = RfcFormIpReading.ipAddrOf rq.destination := by
  obtain ⟨sa, source, ttl, from_, zero, loopback⟩ := may
  have short := atSt.inv.routed.receives4_le
  obtain ⟨host, out', dg, run, wrote⟩ := ipNativeRoutedInv_wrap4_written (rq := wholeInside rq) atSt.inv atSt.aged
    source destination ttl from_ zero
    loopback (by change rq.payload.val ≤ _; omega) now out length
  obtain ⟨_, -, built⟩ := wrote.built
  replace built := built_inside built
  have wraps : Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') := by
    obtain ⟨_, is, ran⟩ := IpLayerTop.wrap_iff.mp run
    cases is
    exact wrap_inside_eq.trans ran
  have clock : host.now = now := UScalar.eq_of_val_eq (by
    rw [wrote.clock, here, show callTime now = (callNow now).val from (callNow_val now).symm, within, Nat.max_self])
  have inv := wrote.inv
  rw [clock, ← atSt.hostConfig_eq] at inv
  have step := inHost_send4 (now := now) (atSt.aged.trans (congrArg _ here)).le
    (senderOf_taking (clock := now) (rq := rq) (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq atSt.inv.six.held
      atSt.hostConfig_eq) self (by rw [atSt.hostConfig_eq]; rw [here] at built; exact built)
    (by rw [atSt.hostConfig_eq]; rfl) (by rw [atSt.hostConfig_eq, wrote.total]; exact fits)
    (by rw [atSt.hostConfig_eq]; exact wrote.hands _ fits) (by rw [atSt.hostConfig_eq]; simp [hostOf, RfcFormIpReading.ipHostOf])
  have ids := (wrote.ids (RfcFormIpReading.ipSendOf rq (wire (out.val.drop 20))) (RfcFormIpReading.ipAddrOf rq.destination)
    ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩).of_key (c₀ := c₀) (by rw [atSt.cfgBase])
  rw [clock, ← atSt.hostConfig_eq] at ids
  have fitted := SameFitted.of ((wrap_reads StackDriven.ipMem_laws run).mono fun _ _ => Wrapped.fitted)
  have at_ := atSt.routedAt
  have fields := built.fields
  have encodes : Ipv4Encodes dg (wire out'.val) :=
    ((wrote.hands (cfg := { hostOf c e4 e6 g4 g6 with mtu4 := _ }) [] le_rfl).2 (dg, _) (.head _)).2.1
  obtain ⟨plain, protocol, from_, to_⟩ := simple4_of_encodes encodes (by
    rw [fields.payload_eq]
    change _ = 20 + (wire (out.val.drop 20)).length
    simp only [wire_length, List.length_drop, wrote.length]
    change out.val.length = _ at length
    change out.val.length = _
    omega) fields.mf_clear fields.offset_zero
  replace protocol := protocol.trans fields.protocol_eq
  obtain ⟨record, tail, onTime⟩ := atSt.on_record (s' := { s with host }) (t := now.val)
    (xs := [.above (.unit rq (out.val.drop 20))]) quiet
    (atSt.control.crossed.next (.sent (rest := []) free rfl) (by rintro - ⟨_, _, no⟩; cases no)
      (sends := by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨.inl plain, plain.unreachable (protocol.trans_ne other)⟩)) atSt.control.own.still
    (.one step ids)
    (.snoc (log := []) (.nil rfl) (judgedStep_plain step (by rintro _ ⟨⟩; rfl)))
    { below := rfl
      above := by
        simp [tookAbove, RfcFormIpReading.ipReading, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps, ipSendOf_eq,
          ipWire_eq_ev]
      up := .nil, down := .nil, quiet := by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside], quiet4 := rfl, crosses := by simp }
    (IpNativeRoutedInv.at_ inv at_.stored at_.unfinished at_.host at_.anyIp at_.addresses4 at_.routes4 at_.routes6
      (by rw [wrote.redirect]; exact atSt.noStale4) atSt.clean6 at_.idKey)
    rfl ⟨fitted.settled, wrap_groups run⟩ fitted.limit4_eq wrote.redirect rfl
    (by rw [IpLayerTop.latest_append, ← atSt.now_eq, here, clock, latest_singleton_some _ _ _ rfl, Nat.max_self])
    (by rw [clock, ← here]; exact atSt.aged)
    at_inHost fun plain _ =>
      have old := atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside)
      ⟨old.stored, ⟨old.routes.gateway, old.routes.learned⟩, old.hops.left .of_q fun _ inside _ => inside⟩
  have time : callTime now = now.val := by rw [show callTime now = (callNow now).val from (callNow_val now).symm, within]
  refine ⟨host, out', st.q.sent4 ++ [(now.val, (st.hostConfig c₀).mdl, dg)], _, wraps, wrote.length, wrote.payload,
    ⟨_, _, _, by rw [time]; exact .head _, .inl ⟨dg, by rw [time]; rfl⟩⟩, ⟨tail, at_inHost, onTime, rfl⟩, clock, record, plain, protocol, ?_, ?_⟩
  · rw [from_, fields.src_eq]
    exact natBytes_addr4 _ fields.source_len
  · rw [to_, fields.dst_eq]
    exact natBytes_addr4 _ fields.destination_len

/-- An IPv4 datagram that arrived and went up is on its way back. -/
private theorem arrivedBy_up4 {t : Nat} {ev : Whole.Ev} {p : List UInt8} {u : Whole.Up}
    (below : ipEvolvedBelow c₀ (.normal ev) = [.input (.ipv4 p .unicast)]) (up : ipEvolvedUp c₀ (.normal ev) = [u]) :
    StackAccept.arrivedBy t ev = .up t p := by
  cases ev with
  | recv4 _ _ out | icmp4 _ _ _ out =>
    cases out <;> simp_all [ipEvolvedBelow, ipEvolvedUp, StackAccept.arrivedBy, StackAccept.passedUp, Whole.whole, Rfc.ofSteps]
  | frag4 | discardOverlap4 => cases below; cases up
  | _ => cases below

/-- **An IPv4 datagram to an address of the host itself is written and taken in**, and both are on the record. When a transport
hands it back, that call returns too, and is on the record. -/
theorem IpNativeUnifiedAt.crosses_inside4
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow now = now) (ready : IpTurnReadyAt now s)
    (destination : rq.destination = .V4 da) (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) (other : rq.protocol.val ≠ 1)
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) {out : Slice U8} (length : out.length = hd.requested.bytes.val) :
    ∃ host out', Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      CrossesInside c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 st s l₀ l h now rq (out.val.drop hd.len.val) host out' but := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  have behind := ready.ceiling.trans there.le
  have settled := fun routes => UScalar.eq_of_val_eq ((ready.settled routes).trans there)
  have size := (header_inside_size header).1
  have twenty : hd.len.val = 20 := by
    rcases size.family with ⟨_, _, _, _, is⟩ | ⟨_, _, six, -⟩
    · exact is
    · cases destination.symm.trans six
  rw [size.whole, twenty] at length
  rw [twenty]
  obtain ⟨q, owed, moved⟩ := atSt.at_clock quiet free behind (by rw [← within, callNow_val]; scalar_tac)
  obtain ⟨-, table, es, before, came⟩ := moved
  obtain ⟨may, _, most, sized⟩ := atSt.inv.header_inside4 destination header
  replace may := atSt.inv.maySend4_at settled may
  have fits : 20 + rq.payload.val ≤ receives4 (hostOf c e4 e6 st.groups4 st.groups6) st.q := by have := sized.fits; omega
  obtain ⟨host, out', sent4, sent, wrote, same, body, went, came', clock, record, plain, protocol, from_, to_⟩ :=
    before.sends_inside4 came.tail nofun within rfl destination may
        (fits.trans_eq (atSt.inv.routed.receives_same before.inv.routed rfl _).1.symm)
        (atSt.toSelf_at before table settled self) other length
  have ran : Host.wrap (ipMem im) s.host now (wholeInside rq) out = ok (host, out') :=
    (IpLayerTop.host_wrap_at_clock (by rwa [within]) (wholeInside rq) out).symm.trans
      (by rw [within]; exact wrap_of_inside wrote)
  have wraps := wrap_inside_eq.trans ran
  have head : HeadReady (ipMem im) now.val host := (there ▸ ready.head).wrapped ran (congrArg _ clock).le
  have own := atSt.toSelf_at record table settled self
  have back := atSt.toSelf_at record table settled (atSt.source_self4 destination header self)
  rw [← within, ← to_] at own
  rw [← within, ← from_] at back
  rw [← protocol] at other
  obtain ⟨a, taken, ev, address, run, arrives, up⟩ := record.routedAt.arrive_simple4 (by rw [clock, within]) plain other own back
  obtain ⟨_, d, goes, is_⟩ := arrives.brings_transport4 plain own back other
  obtain rfl := UScalar.eq_of_val_eq (is_.trans protocol)
  have four : (frameKey ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩).ipv6 = false := by
    have version := plain.formed.2.1
    unfold frameKey
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]; rfl
  rw [within] at arrives
  have still (errs : OnlyErrors c₀ st now.val) : OnlyErrors c₀ { st with q := { q with sent4 } } now.val :=
    errs.still (atSt.same_self record table) owed
  obtain ⟨routed, arrived, back⟩ := record.arrives_inside .refl within clock head run
    (by simpa only [StackAccept.arrivalOf, four, Bool.false_eq_true, ↓reduceIte] using arrives)
        (fun six => by cases four.symm.trans six) fun is => by
      obtain ⟨no, -⟩ | ⟨_, _, _, passed, -⟩ := arrives.up
      · cases is.symm.trans no
      · rw [up is]; exact arrivedBy_up4 arrives.below passed
    fun b own => aims b (record.toSelf_at atSt table.symm (fun _ => clock) (by rwa [clock]))
  rw [List.append_assoc l es sent] at record arrived back
  refine ⟨host, out', wraps, same, body, es ++ sent, { q with sent4 }, _, table, went.mono (List.subset_append_right ..),
    came.append came', clock, record, a, taken,
    run, routed, ⟨d, goes⟩, arrived.imp fun _ => .imp_right fun keep => ⟨fun _ errs => keep.1 (still errs), keep.2.after (atSt.same_self record table) owed⟩,
        fun is holds =>
      (back is holds).imp fun _ => .imp fun _ => .imp_right (.imp_right fun keep =>
        ⟨fun udp errs => keep.1 (fun same => ?_) (still errs), keep.2.after (atSt.same_self record table) owed⟩)⟩
  · rw [up (is.trans (congrArg _ same))]; exact .inl ⟨plain, protocol.trans udp⟩

#print axioms IpNativeUnifiedAt.crosses_inside4

end StackGlue.Poll
