import IpLayer.Top.Inside.ArrivesPlain
import IpLayer.Top.Inside.WrapsInside
import StackProofs.Top.Glue.PollNativeArriveInside

/-! # A datagram that a transport sends to the host itself goes on IP's record

`wrap_inside` returns when `header_inside` gave a header, and what it wrote is on its way inside the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {rq : IpSend U32 Unit} {but : List UInt8 → Prop}

/-- What IP wrote for the host itself goes on the record, and arrives next. -/
private theorem IpNativeUnifiedAt.sent_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (clock : st.clock now = now.val) {limits : fictionet_layer_ip.memory.Limits} {k : Carried}
    (here : CallsAt (ipMem im) c₀ limits ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ k s st) (counted : k.errors4 = errorTimes4 l)
    {payload packet : List U8} {host keep4 keep6 ev address q i}
    (sends : SendsWhole now.val rq (wire payload) (wire packet) ev)
    (alone : (Simple4 (wire packet) ∨ ∃ protocol, Simple6 (wire packet) protocol) ∧
      ∀ {told}, UnreachableTold told (wire packet))
    (steps : RoutedIdsRun c₀ st k.ids [.evolved (.normal (.age now.val keep4 keep6)), .inHost now.val ev address] { st with q } i)
    (after : CallsAt (ipMem im) c₀ limits ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ { k with ids := i, offered := none }
      { s with host } { st with q })
    (aged : q.aged = now.val) (reasm : q.reasm = st.q.reasm) (owed : q.owed = st.q.owed) :
    let sent := [.evolved (.normal (.age now.val keep4 keep6)), .inHost now.val ev address]
    WentInside sent now rq payload packet ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l sent now ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with host } (l ++ sent) (h ++ [.above (.unit rq payload)])
        { st with q } (.sent now.val ⟨addrOf rq.destination, wire packet, rq.tos.val⟩ []) but := by
  have time : callTime now = now.val := (callNow_val _).symm.trans (congrArg _ within)
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now.val
      [.evolved (.normal (.age now.val keep4 keep6)), .inHost now.val ev address] := fun e inside t when => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact (Option.some.inj when).symm
  rcases sends with ⟨_, rfl⟩ | rfl
  all_goals
    have record := atSt.goes_on (xs := [.above (.unit rq payload)]) here after steps
      { below := rfl
        above := by
          simp [tookAbove, RfcFormIpReading.ipReading, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps, ipSendOf_eq,
            ipWire_eq_ev]
        up := .nil, down := .nil }
      (aged.trans (clock ▸ atSt.timed nofun (by
        rw [clock]; exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_singleton.mpr rfl⟩)))
      (by rw [errorTimes4_append]; exact counted.trans (List.append_nil _).symm)
      (atSt.redirects_on here fun _ => id) (atSt.hops_after steps.runs)
      (atSt.control.covered
        (by
          rw [← List.singleton_append, ← List.append_assoc]
          exact (atSt.control.crossed.outside rfl).next (.sent (rest := []) nofun rfl) (by rintro - ⟨_, _, no⟩; cases no)
            (sends := by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨alone.1, alone.2⟩))
        (atSt.control.own.still reasm (by rw [owed]) (by rw [owed]; exact id))
        (runs_step_mem steps.runs fun e inside _ _ one => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> exact judgedStep_plain one (by rintro _ ⟨⟩; rfl)))
      (atSt.passed.append (by simp)) (runs_same_loopback steps.runs rfl)
    have came : CameOn c₀ e4₀ g4 g6 six₀ l₀ l _ now :=
      ⟨quiet.append (by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside]), timed, atSt.onTime record timed, rfl⟩
  · exact ⟨⟨_, _, _, by rw [time]; exact .tail _ (.head _), .inl ⟨_, by rw [time]; rfl⟩⟩, came, record⟩
  · exact ⟨⟨_, _, _, by rw [time]; exact .tail _ (.head _), .inr (by rw [time]; rfl)⟩, came, record⟩

/-- A datagram that arrived and went up is on its way back. -/
private theorem arrivedBy_up {t : Nat} {ev : Whole.Ev} {f : StackBoundary.Frame} {u : Whole.Up}
    (below : ipEvolvedBelow c₀ (.normal ev) = [StackAccept.arrivalOf f]) (up : ipEvolvedUp c₀ (.normal ev) = [u]) :
    StackAccept.arrivedBy t ev = .up t f.bytes := by
  unfold StackAccept.arrivalOf at below
  split at below
  · cases ev with
    | recv6 _ _ out | icmp6 _ _ _ out => cases below; cases out <;> first | rfl | cases up
    | frag6 | reject6 => cases below; cases up
    | _ => cases below
  · cases ev with
    | recv4 _ _ out | icmp4 _ _ _ out => cases below; cases out <;> first | rfl | cases up
    | frag4 | discardOverlap4 => cases below; cases up
    | _ => cases below

/-- **A datagram to an address of the host itself is written and taken in**, and both are on the record. When a transport hands it
back, that call returns too, and is on the record. -/
theorem IpNativeUnifiedAt.crosses_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (ready : IpTurnReadyAt now s)
    {hd : layer.Header (Frame U32)} (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd))
    (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination)) (not4 : rq.protocol.val ≠ 1) (not6 : rq.protocol.val ≠ 58)
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) {out : Slice U8} (length : out.length = hd.requested.bytes.val) :
    ∃ host out', Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      CrossesInside c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 st s l₀ l h now rq (out.val.drop hd.len.val) host out' but := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  obtain ⟨clock, settled⟩ := atSt.settles ready.toIpEgressClockReadyAt within
  have own := atSt.self_at (fun routes => (ready.settled routes).trans there) self
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨host, out', _, keep4, keep6, ev, q, _, ran, whole, payload, -, sends, plain, steps, after, aged, table, reasm, owed,
    back⟩ := here.wraps_inside now (clock ▸ settled) header (clock ▸ own) length
  rw [clock] at sends steps aged back
  obtain ⟨went, came, record⟩ := atSt.sent_inside quiet within clock here counted sends (by
    rcases plain with ⟨plain, protocol, -⟩ | ⟨plain, -⟩
    · exact ⟨.inl plain, plain.unreachable (protocol.trans_ne not4)⟩
    · exact ⟨.inr ⟨_, plain⟩, plain.unreachable not6⟩) steps after aged reasm owed
  have now_ : host.now = now := UScalar.eq_of_val_eq (record.aged.symm.trans aged)
  have head : HeadReady (ipMem im) now.val host := (there ▸ ready.head).wrapped (wrap_inside_eq.symm.trans ran) (congrArg _ now_).le
  have same {t address} := atSt.same_self record table (t := t) (address := address)
  obtain ⟨_, _, here', counted'⟩ := record.calls
  obtain ⟨a, taken, ev', address', _, run, arrives, ids, after', brings, up, mtu⟩ := here'.arrives_plain (now := now)
    (by rw [within]; exact aged) (f := ⟨addrOf rq.destination, wire out'.val, rq.tos.val⟩) rfl plain not4 not6
    (by rw [within]; exact same.mpr own) (by rw [within]; exact same.mpr back)
  rw [within] at arrives ids
  have still (errs : OnlyErrors c₀ st now.val) := errs.still same owed
  obtain ⟨routed, arrived, handed⟩ := record.arrives_inside .refl within now_ head here' counted' after' ids run arrives
    (fun six => (mtu six).trans_eq (by rw [atSt.cfgBase]))
    (fun is => by
      obtain ⟨no, -⟩ | ⟨_, _, _, passed, -⟩ := arrives.up
      · cases is.symm.trans no
      · rw [up is]; exact arrivedBy_up arrives.below passed)
    fun b own => aims b (same.mp own)
  exact ⟨host, out', ran, whole, payload, _, _, _, table, went, came, now_, record, a, taken, run, routed, brings,
    arrived.imp fun _ => .imp_right fun keep => ⟨fun _ errs => keep.1 (still errs), keep.2.after same owed⟩,
    fun is holds => (handed is holds).imp fun _ => .imp fun _ => .imp_right (.imp_right fun keep =>
      ⟨fun udp errs => keep.1 (fun goes => up (is.trans (congrArg _ goes)) ▸ plain.udp udp) (still errs),
        keep.2.after same owed⟩)⟩

#print axioms IpNativeUnifiedAt.crosses_inside

end StackGlue.Poll
