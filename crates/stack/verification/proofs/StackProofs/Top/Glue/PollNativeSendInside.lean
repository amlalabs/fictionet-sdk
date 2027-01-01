import IpLayer.Top.Inside.ArrivesPlain
import IpLayer.Top.Inside.WrapsInside
import StackProofs.Top.Glue.PollNativeArriveInside
import StackProofs.Top.Glue.PollNativeIpEgressFixedClock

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
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow s.host.now = s.host.now) (not4 : rq.protocol.val ≠ 1)
    (not6 : rq.protocol.val ≠ 58) {header : Nat} {out out' : Slice U8} {host ev address q}
    (wrote : WrittenInside (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ st s rq header out host out' ev address q) :
    let sent := [.inHost s.host.now.val ev address]
    WentInside sent s.host.now rq (out.val.drop header) out'.val ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l sent s.host.now ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with host } (l ++ sent)
        (h ++ [.above (.unit rq (out.val.drop header))])
        { st with q } (.sent s.host.now.val ⟨addrOf rq.destination, wire out'.val, rq.tos.val⟩ []) but := by
  have time : callTime s.host.now = s.host.now.val := (callNow_val _).symm.trans (congrArg _ within)
  have run := wrap_iff.mpr ⟨host, rfl, wrap_of_inside wrote.run⟩
  have fitted := SameFitted.of ((wrap_reads StackDriven.ipMem_laws run).mono fun _ _ => Wrapped.fitted)
  have step := wrote.step
  have ids := wrote.ids
  have left := wrote.left
  have sends : (Simple4 (wire out'.val) ∨ ∃ protocol, Simple6 (wire out'.val) protocol) ∧
      ∀ {told}, UnreachableTold told (wire out'.val) := by
    rcases wrote.plain with ⟨plain, protocol, -⟩ | ⟨plain, -⟩
    · exact ⟨.inl plain, plain.unreachable (protocol.trans_ne not4)⟩
    · exact ⟨.inr ⟨_, plain⟩, plain.unreachable not6⟩
  obtain ⟨sent4, sent6, rfl⟩ : ∃ sent4 sent6, q = { st.q with sent4, sent6 } := ⟨_, _, wrote.kept⟩
  rcases wrote.event with ⟨_, rfl⟩ | rfl
  all_goals
    obtain ⟨record, tail, onTime⟩ := atSt.on_record (s' := { s with host }) (t := s.host.now.val)
      (xs := [.above (.unit rq (out.val.drop header))]) quiet
      (atSt.control.crossed.next (.sent (rest := []) free rfl) (by rintro - ⟨_, _, no⟩; cases no)
        (sends := by rintro _ _ _ _ ⟨⟩ ⟨⟩; exact ⟨sends.1, sends.2⟩)) atSt.control.own.still
      (.one step ids) (.snoc (log := []) (.nil rfl) (judgedStep_plain step (by rintro _ ⟨⟩; rfl)))
      { below := rfl
        above := by
          simp [tookAbove, RfcFormIpReading.ipReading, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Rfc.ofSteps, ipSendOf_eq,
            ipWire_eq_ev]
        up := .nil, down := .nil, quiet := by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside], quiet4 := rfl, crosses := by simp }
      left rfl ⟨fitted.settled, wrap_groups run⟩ fitted.limit4_eq wrote.redirect rfl
      (by rw [IpLayerTop.latest_append, ← atSt.now_eq, wrote.clock, latest_singleton_some _ _ _ rfl, Nat.max_self])
      (atSt.aged.trans (congrArg _ wrote.clock.symm))
      at_inHost fun plain _ =>
        have old := atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside)
        ⟨old.stored, ⟨old.routes.gateway, old.routes.learned⟩, old.hops.left .of_q fun _ inside _ => inside⟩
  · exact ⟨⟨_, _, _, by rw [time]; exact .head _, .inl ⟨_, by rw [time]; rfl⟩⟩, ⟨tail, at_inHost, onTime, rfl⟩, record⟩
  · exact ⟨⟨_, _, _, by rw [time]; exact .head _, .inr (by rw [time]; rfl)⟩, ⟨tail, at_inHost, onTime, rfl⟩, record⟩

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
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (free : ∀ now f rest, was ≠ .sent now f rest) (within : callNow now = now) (ready : IpTurnReadyAt now s)
    {hd : layer.Header (Frame U32)} (header : Ip.header_inside (ipMem im) s rq = ok (.Now hd))
    (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination)) (not4 : rq.protocol.val ≠ 1) (not6 : rq.protocol.val ≠ 58)
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) {out : Slice U8} (length : out.length = hd.requested.bytes.val) :
    ∃ host out', Host.wrap_inside (ipMem im) s.host now rq out = ok (host, out') ∧ out'.length = out.length ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      CrossesInside c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 st s l₀ l h now rq (out.val.drop hd.len.val) host out' but := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  have behind := ready.ceiling.trans there.le
  have settled := fun routes => UScalar.eq_of_val_eq ((ready.settled routes).trans there)
  obtain ⟨_, owed, -, table, es, before, came⟩ := atSt.at_clock quiet free behind (by rw [← within, callNow_val]; scalar_tac)
  have own := atSt.toSelf_at before table settled self
  obtain ⟨⟨host, out', ev, address, q, wrote⟩, back⟩ :=
    atSt.routedAt.wraps_inside before.routedAt settled before.aged within header own length
  obtain ⟨went, came', record⟩ := before.sent_inside came.tail nofun within not4 not6 wrote
  have ran : Host.wrap (ipMem im) s.host now (wholeInside rq) out = ok (host, out') :=
    (IpLayerTop.host_wrap_at_clock (by rwa [within]) (wholeInside rq) out).symm.trans
      (by rw [within]; exact wrap_of_inside wrote.run)
  have head : HeadReady (ipMem im) now.val host := (there ▸ ready.head).wrapped ran (congrArg _ wrote.clock).le
  have table' : q.six = st.q.six := by rw [wrote.kept]; exact table
  have owed' : q.owed = st.q.owed := by rw [wrote.kept]; exact owed
  have same {t address} := atSt.same_self record table' (t := t) (address := address)
  have itself {address} (is : ({ st with q := _ } : IpEvolvedState).ToSelf c₀ now.val address) :=
    same.mpr ((atSt.same_self before table).mp is)
  obtain ⟨a, taken, ev', address', run, arrives, brings, up, mtu⟩ := record.routedAt.arrives_plain within
    (congrArg _ wrote.clock).le
    (f := ⟨addrOf rq.destination, wire out'.val, rq.tos.val⟩) rfl wrote.plain not4 not6 (itself own) (itself back)
  have still (errs : OnlyErrors c₀ st now.val) := errs.still same owed'
  obtain ⟨routed, arrived, handed⟩ := record.arrives_inside .refl within wrote.clock head run arrives
    (fun six => (mtu six).trans_eq (by rw [atSt.cfgBase]))
    (fun is => by
      obtain ⟨no, -⟩ | ⟨_, _, _, passed, -⟩ := arrives.up
      · cases is.symm.trans no
      · rw [up is]; exact arrivedBy_up arrives.below passed)
    fun b own => aims b (record.toSelf_at atSt table'.symm (fun _ => wrote.clock) (by rwa [wrote.clock]))
  rw [List.append_assoc l es] at record arrived handed
  exact ⟨host, out', wrap_inside_eq.trans ran, wrote.length, wrote.payload, es ++ _, _, _, table',
    went.mono (List.subset_append_right ..), came.append came', wrote.clock, record, a, taken, run, routed, brings,
    arrived.imp fun _ => .imp_right fun keep => ⟨fun _ errs => keep.1 (still errs), keep.2.after same owed'⟩,
    fun is holds => (handed is holds).imp fun _ => .imp fun _ => .imp_right (.imp_right fun keep =>
      ⟨fun udp errs => keep.1 (fun goes => up (is.trans (congrArg _ goes)) ▸ wrote.plain.udp udp) (still errs),
        keep.2.after same owed'⟩)⟩

#print axioms IpNativeUnifiedAt.crosses_inside

end StackGlue.Poll
