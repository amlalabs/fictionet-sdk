import IpLayer.Top.Inside.Answer
import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Inside.Send6
import IpLayer.Top.Inside.Wrap
import IpLayer.Top.Inside.Written6
import IpLayer.Top.Wrap
import StackProofs.Top.Glue.PollNativeArriveInside
import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap6Header

/-! # An IPv6 packet that a transport sends to the host itself goes on IP's record

`wrap_inside` returns when `header_inside` gave a header, and what it wrote is on its way inside the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
      {but : List UInt8 → Prop}

/-- An IPv6 send to the host itself has arguments that are allowed. -/
def MaySend6 (c : Config) (e6 : Addresses6) (r6 : List routes.Route6) (s : StackDriven.IpState im) (rq : IpSend U32 Unit)
    (da : Array U8 16#usize) : Prop :=
  ∃ sa, SendArguments6 c e6 r6 s.host.now rq sa da

/-- What may be sent may still be sent when IP's clock goes on, since IP's clock is already there when it holds a route. -/
theorem IpNativeEvolvedInv.maySend6_at {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (settled : HasRoutes s → s.host.now = now) (may : MaySend6 c e6 r6 s rq da) :
    MaySend6 c e6 r6 { s with host := { s.host with now } } rq da := by
  obtain ⟨sa, args⟩ := may
  refine ⟨sa, { args with from_ := args.from_.imp id (.imp id (.imp id fun takes => ?_)) }⟩
  rwa [settled (.of_routes6 fun none_ => by
    rw [← inv.routes6Take, none_, takenSender6_nil] at takes; cases takes)] at takes

/-- An IPv6 send inside the host that neither waits nor is refused for its arguments may be sent, if the host receives
packets of its length. -/
theorem IpNativeEvolvedInv.header_inside6 {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (destination : rq.destination = .V6 da) {answer} (header : Ip.header_inside (ipMem im) s rq = ok answer)
    (legal : answer ≠ .Never .Arguments := by nofun) (now : answer ≠ .Later := by nofun) :
    MaySend6 c e6 r6 s rq da ∧
      ∃ most : U32, most.val + 40 = receives6 (hostOf c e4 e6 g4 g6) q ∧ SizedAnswer rq most answer := by
  obtain ⟨sa, most, args, from_, -, limit, sized⟩ := inv.sender_reads.1.header_inside6 destination header legal now
  rw [inv.cfgEq] at args
  exact ⟨⟨sa, { args with from_ := inv.sendSource6 destination from_ }⟩, most, inv.routed.receives6 (destination ▸ limit), sized⟩

/-- The source of a send that gets a header inside the host is an address of the host itself. -/
private theorem IpNativeUnifiedAt.source_self6
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (destination : rq.destination = .V6 da)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd)) :
    st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.source) := by
  obtain ⟨_, ran, same⟩ := atSt.routedAt.takes_itself rq.source
  obtain ⟨_, _, -, -, own, -⟩ := atSt.inv.sender_reads.1.header_inside6 destination header nofun nofun
  exact ipAddrOf_eq _ ▸ same.mp (Library.ok_inj (ran.symm.trans own))

/-- **An IPv6 packet to an address of the host itself is written, and its send goes on the record.** It arrives next. -/
theorem IpNativeUnifiedAt.sends_inside6
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow now = now) (here : s.host.now = now)
    (may : MaySend6 c e6 r6 s rq da) (fits : 40 + rq.payload.val ≤ receives6 (hostOf c e4 e6 st.groups4 st.groups6) st.q)
    (self : st.ToSelf c₀ now.val (RfcFormIpReading.ipAddrOf rq.destination)) (other : rq.protocol.val ≠ 58) {out : Slice U8}
    (length : out.length = 40 + rq.payload.val) :
    ∃ host out' q sent, Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop 40 = out.val.drop 40 ∧
      WentInside sent now rq (out.val.drop 40) out'.val ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l sent now ∧ host.now = now ∧
      q.six = st.q.six ∧ q.owed = st.q.owed ∧ IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with host } (l ++ sent)
          (h ++ [.above (.unit rq (out.val.drop 40))])
        { st with q := q } (.sent now.val ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩ []) but ∧
      Simple6 (wire out'.val) rq.protocol.val ∧ destination6 (wire out'.val) = RfcFormIpReading.ipAddrOf rq.destination ∧
      source6 (wire out'.val) = RfcFormIpReading.ipAddrOf rq.source := by
  obtain ⟨sa, args⟩ := may
  have time : callTime now = now.val := by rw [show callTime now = (callNow now).val from (callNow_val now).symm, within]
  obtain ⟨host, out', run, wrote⟩ := ipNativeRoutedInv_wrap6_written atSt.inv args (by unfold receives6 at fits; omega) now
    (by rw [time, here]) out length
  have wraps : Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') := by
    obtain ⟨_, is, ran⟩ := IpLayerTop.wrap_iff.mp run
    cases is
    exact (wrap_inside_six args.source args.destination).trans ran
  have clock : host.now = now := UScalar.eq_of_val_eq (by rw [wrote.clock, here, time, Nat.max_self])
  have step := inHost_send6 (now := now) (atSt.aged.trans (congrArg _ here)).le
    (senderOf_taking (clock := now) (rq := rq) (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq atSt.inv.six.held
      atSt.hostConfig_eq) self (by rw [atSt.hostConfig_eq, ← here]; exact wrote.built _) (wrote.honored _) (wrote.neighbor _)
    wrote.key (by rw [atSt.hostConfig_eq, wire_length]; exact (wrote.length.trans length).trans_le fits) wrote.tos
  have fitted := SameFitted.of ((wrap_reads StackDriven.ipMem_laws run).mono fun _ _ => Wrapped.fitted)
  have at_ := atSt.routedAt
  obtain ⟨-, -, -, -, _, _, encodes, -⟩ := wrote.built []
  have plain : Simple6 (wire out'.val) rq.protocol.val := wrote.next ▸ simple6_of_encodes encodes (by
    rw [wrote.next]; simp [IpLayerOwedSource.UpperHeader, args.p0, args.p43, args.p44, args.p50, args.p51, args.p59, args.p60])
  obtain ⟨record, tail, onTime⟩ := atSt.on_record (s' := { s with host }) (t := now.val)
    (xs := [.above (.unit rq (out.val.drop 40))]) quiet
    (atSt.control.crossed.next (.sent (rest := []) free rfl) (by rintro - ⟨_, _, no⟩; cases no)
      (sends := by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨.inr ⟨_, plain⟩, plain.unreachable other⟩)) atSt.control.own.still
    (.one step (.kept rfl wrote.ident4 (clock.trans here.symm)))
    (.snoc (log := []) (.nil rfl) (judgedStep_plain step (by rintro _ ⟨⟩; rfl)))
    { below := rfl
      above := by
        simp [tookAbove, RfcFormIpReading.ipReading, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps, ipSendOf_eq,
          ipWire_eq_ev]
      up := .nil, down := .nil, quiet := by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside], quiet4 := rfl, crosses := by simp }
    (IpNativeRoutedInv.at_ wrote.inv at_.stored at_.unfinished at_.host at_.anyIp at_.addresses4 at_.routes4 at_.routes6
      (by rw [wrote.redirect]; exact atSt.noStale4) atSt.clean6 at_.idKey)
    rfl ⟨fitted.settled, wrap_groups run⟩ fitted.limit4_eq wrote.redirect rfl
    (by rw [IpLayerTop.latest_append, ← atSt.now_eq, here, clock, latest_singleton_some _ _ _ rfl, Nat.max_self])
    (by rw [clock, ← here]; exact atSt.aged)
    at_inHost fun plain _ =>
      have old := atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside)
      ⟨old.stored, ⟨old.routes.gateway, old.routes.learned⟩, old.hops.left .of_q fun _ inside _ => inside⟩
  exact ⟨host, out', { st.q with sent6 := st.q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] }, _,
    wraps, wrote.length, wrote.payload, ⟨_, _, _, by rw [time]; exact .head _, .inr (by rw [time]; rfl)⟩,
        ⟨tail, at_inHost, onTime, rfl⟩,
    clock, rfl, rfl, record,
    plain, congrArg PathKey.destination wrote.key, congrArg PathKey.source wrote.key⟩

/-- An IPv6 packet that arrived and went up is on its way back. -/
private theorem arrivedBy_up6 {t : Nat} {ev : Whole.Ev} {p : List UInt8} {u : Whole.Up}
    (below : ipEvolvedBelow c₀ (.normal ev) = [.input (.ipv6 p false)]) (up : ipEvolvedUp c₀ (.normal ev) = [u]) :
    StackAccept.arrivedBy t ev = .up t p := by
  cases ev with
  | recv6 _ _ out | icmp6 _ _ _ out =>
    cases out <;> simp_all [ipEvolvedBelow, ipEvolvedUp, StackAccept.arrivedBy, StackAccept.passedUp, Whole.whole, Rfc.ofSteps]
  | frag6 | reject6 => cases below; cases up
  | _ => cases below

/-- **An IPv6 packet to an address of the host itself is written and taken in**, and both are on the record. When a transport hands
it back, that call returns too, and is on the record. -/
theorem IpNativeUnifiedAt.crosses_inside6
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow now = now) (ready : IpTurnReadyAt now s)
    (destination : rq.destination = .V6 da) (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) (other : rq.protocol.val ≠ 58)
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) {out : Slice U8} (length : out.length = hd.requested.bytes.val) :
    ∃ host out', Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      CrossesInside c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 st s l₀ l h now rq (out.val.drop hd.len.val) host out' but := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  have behind := ready.ceiling.trans there.le
  have settled := fun routes => UScalar.eq_of_val_eq ((ready.settled routes).trans there)
  have size := (header_inside_size header).1
  have forty : hd.len.val = 40 := by
    rcases size.family with ⟨_, _, four, _⟩ | ⟨_, _, _, _, is⟩
    · cases destination.symm.trans four
    · exact is
  rw [size.whole, forty] at length
  rw [forty]
  obtain ⟨_, owed, moved⟩ := atSt.at_clock quiet free behind (by rw [← within, callNow_val]; scalar_tac)
  obtain ⟨-, table, es, before, came⟩ := moved
  obtain ⟨may, _, most, sized⟩ := atSt.inv.header_inside6 destination header
  replace may := atSt.inv.maySend6_at settled may
  have fits : 40 + rq.payload.val ≤ receives6 (hostOf c e4 e6 st.groups4 st.groups6) st.q := by have := sized.fits; omega
  obtain ⟨host, out', _, sent, wrote, same, body, went, came', clock, table', owed', record, plain, to_, from_⟩ :=
    before.sends_inside6 came.tail nofun within rfl may
      (fits.trans_eq (atSt.inv.routed.receives_same before.inv.routed rfl _).2.symm)
      (atSt.toSelf_at before table settled self) other
        length
  have ran : Host.wrap (ipMem im) s.host now (wholeInside rq) out = ok (host, out') :=
    (IpLayerTop.host_wrap_at_clock (by rwa [within]) (wholeInside rq) out).symm.trans
      (by rw [within]; exact wrap_of_inside wrote)
  have wraps := wrap_inside_eq.trans ran
  have head : HeadReady (ipMem im) now.val host := (there ▸ ready.head).wrapped ran (congrArg _ clock).le
  have itself {address} := before.toSelf_at (address := address) record table' fun _ => rfl
  have own := itself (atSt.toSelf_at before table settled self)
  have back := itself (atSt.toSelf_at before table settled (atSt.source_self6 destination header))
  rw [← within, ← to_] at own
  rw [← within, ← from_] at back
  obtain ⟨a, taken, ev, address, run, arrives, up⟩ := record.routedAt.arrive_simple6 (by rw [clock, within]) plain other own back
  obtain ⟨_, d, goes, is_⟩ := arrives.brings_transport6 plain own back other
  obtain rfl := UScalar.eq_of_val_eq is_
  have six : (frameKey ⟨RfcFormIpReading.ipAddrOf rq.destination, wire out'.val, rq.tos.val⟩).ipv6 = true := by
    unfold frameKey
    rw [ite_eq_left (by simpa using And.intro plain.formed.1 plain.formed.2.1)]; rfl
  have mtu : 1280 ≤ c₀.mtu.val := by
    rw [destination] at self
    rw [show c₀.mtu = c.mtu by rw [atSt.cfgBase]]
    exact atSt.routedAt.self6_mtu (d := core.num.U128.from_be_bytes da) (by rw [u128_from_be_bytes_wire]; exact self)
  rw [within] at arrives
  have still (errs : OnlyErrors c₀ st now.val) := errs.still (atSt.same_self record (table'.trans table)) (owed'.trans owed)
  obtain ⟨routed, arrived, handed⟩ := record.arrives_inside .refl within clock head run
    (by simpa only [StackAccept.arrivalOf, six, ↓reduceIte] using arrives) (fun _ => mtu) fun is => by
      obtain ⟨no, -⟩ | ⟨_, _, _, passed, -⟩ := arrives.up
      · cases is.symm.trans no
      · rw [up is]; exact arrivedBy_up6 arrives.below passed
    fun b own => aims b (record.toSelf_at atSt (table'.trans table).symm (fun _ => clock) (by rwa [clock]))
  rw [List.append_assoc l es sent] at record arrived handed
  refine ⟨host, out', wraps, same, body, es ++ sent, _, _, table'.trans table, went.mono (List.subset_append_right ..),
    came.append came', clock, record, a, taken,
    run, routed, ⟨d, goes⟩, arrived.imp fun _ => .imp_right fun keep => ⟨fun _ errs => keep.1 (still errs),
      keep.2.after (atSt.same_self record (table'.trans table)) (owed'.trans owed)⟩,
        fun is holds =>
      (handed is holds).imp fun _ => .imp fun _ => .imp_right (.imp_right fun keep =>
        ⟨fun udp errs => keep.1 (fun same => ?_) (still errs),
          keep.2.after (atSt.same_self record (table'.trans table)) (owed'.trans owed)⟩)⟩
  · rw [up (is.trans (congrArg _ same))]; exact .inr (udp ▸ plain)

#print axioms IpNativeUnifiedAt.crosses_inside6

end StackGlue.Poll
