import StackProofs.Top.Glue.PollLowerMatch
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving
import LayerJoin.ChainOutput

/-! Read the lower retry calls from the live Link and IP relations. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open StackDriven.Prepare (chainPrepare ipLayer ipTakes linkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
variable {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

/-- When Link refuses an IP offer, use each layer's live prepare receipt
to recover the unsent writeback, the second Link prepare and, if it
offers a frame, the exact Link emit. -/
theorem lower_live_ip_refused_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Machines.Calls.Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (empty : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (refusal : linkTakes.LayerInst.header link unit.requested = ok (.Never why, headed))
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨linkOffer, idleLink, _, linkPrep, idleLive, _⟩ := linkSpec.prepare tick linkLive
  obtain ⟨rfl, sameLink⟩ := Prod.mk.inj (Library.ok_inj (linkPrep.symm.trans empty))
  subst idleLink
  obtain ⟨ipOffer, preparedIp, _, ipPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
  obtain ⟨rfl, sameIp⟩ := Prod.mk.inj (Library.ok_inj (ipPrep.symm.trans prepared))
  subst preparedIp
  obtain ⟨nextIp, _, unsent, _⟩ := (ipOffers unit rfl).2.2.2.2.1 why
  have read := LinkEffect.header_answer_of_ok linkMem link headed unit.requested (.Never why) refusal
  have unchanged := LinkEffect.header_without_destination linkMem link unit.requested (.Never why)
    ((LinkEffect.header_effect linkMem link unit.requested (.Never why)).mp read)
    (fun _ impossible => by cases impossible)
  obtain ⟨offer, nextLink, _, second, _, _, linkOffers, _⟩ := linkSpec.prepare tick idleLive
  obtain ⟨native, chain⟩ := prepare_lower_ip_refused_any before.concrete.ifaceState.stack link nextLink
    ip nextIp unit why offer before.control.networkPending cache linkClock ipClock
    empty prepared unchanged unsent second
  refine lower_reprepare_to_call related native chain rfl rfl ?_ ?_ deviceSize returned
  · intro header selected
    cases selected
    exact link_prepare_least_zero link nextLink tick header second
  · intro header selected buffer len
    obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (linkOffers header selected).2.2.2.1 buffer len
    exact ⟨sent, bytes, wrote, preserved⟩

#print axioms lower_live_ip_refused_to_call

private theorem link_retry_after_want
    {s waiting : StackDriven.LinkState} {tick : U64}
    {request : fictionet_interface_packets.Frame U32} {wake : U64}
    (want : linkTakes.LayerInst.want s tick request = ok waiting)
    (wakes : linkTakes.LayerInst.wake waiting = ok wake) :
    ∃ retry, linkTakes.LayerInst.want_retry s tick request = ok (some retry, waiting) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want linkMem s tick request = _ at want
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake linkMem waiting = _ at wakes
  change ∃ retry, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    linkMem s tick request = ok (some retry, waiting)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  rw [want, Std.bind_ok, wakes, Std.bind_ok]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- When Link needs to resolve the next hop, read the resolution and
retry from the live Link calls and the IP deferral from the join laws. -/
theorem lower_live_ip_deferred_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link headed : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Machines.Calls.Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : Machines.Calls.JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (empty : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (later : linkTakes.LayerInst.header link unit.requested = ok (.Later, headed))
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨linkOffer, idleLink, _, linkPrep, idleLive, _⟩ := linkSpec.prepare tick linkLive
  obtain ⟨rfl, sameLink⟩ := Prod.mk.inj (Library.ok_inj (linkPrep.symm.trans empty))
  subst idleLink
  obtain ⟨ipOffer, preparedIp, _, ipPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
  obtain ⟨rfl, sameIp⟩ := Prod.mk.inj (Library.ok_inj (ipPrep.symm.trans prepared))
  subst preparedIp
  have read := LinkEffect.header_answer_of_ok linkMem link headed unit.requested .Later later
  have unchanged := LinkEffect.header_without_destination linkMem link unit.requested .Later
    ((LinkEffect.header_effect linkMem link unit.requested .Later).mp read)
    (fun _ impossible => by cases impossible)
  obtain ⟨waiting, _, want, waitingLive, _⟩ := linkSpec.want tick unit.requested idleLive
  obtain ⟨firstWake, wakes, _⟩ := linkSpec.wake waitingLive
  obtain ⟨retry, requested⟩ := link_retry_after_want want wakes
  obtain ⟨token, resolving, _⟩ := LinkEffect.resolving_v6_read waiting unit.requested
  obtain ⟨offer, nextLink, _, second, nextLive, _, linkOffers, _⟩ := linkSpec.prepare tick waitingLive
  obtain ⟨wake, finalWake, _⟩ := linkSpec.wake nextLive
  obtain ⟨deferredIp, _, deferred, deferredRel, _⟩ := (ipOffers unit rfl).2.2.2.2.2
  obtain ⟨nextIp, deferredFor, _⟩ := retryCalls.defer deferred ⟨_, deferredRel.1⟩
    (lowerRetryAfterPrepare offer retry tick wake)
  obtain ⟨native, chain⟩ := prepare_lower_ip_deferred_any before.concrete.ifaceState.stack link waiting nextLink
    ip nextIp unit offer before.control.networkPending retry wake cache linkClock ipClock
    empty prepared unchanged requested token resolving second finalWake deferredFor
  refine lower_reprepare_to_call related native chain rfl rfl ?_ ?_ deviceSize returned
  · intro header selected
    cases selected
    exact link_prepare_least_zero waiting nextLink tick header second
  · intro header selected buffer len
    obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (linkOffers header selected).2.2.2.1 buffer len
    exact ⟨sent, bytes, wrote, preserved⟩

#print axioms lower_live_ip_deferred_to_call

/-- Every returned lower step agrees with the joined prepare and any
ensuing device call. The cases follow the live layer answers in the
same order as lower_step. -/
private theorem lower_live_step_to_call_exact
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Machines.Calls.Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : Machines.Calls.JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (sizeBound : linkBound + ipBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨linkOffer, nextLink, _, linkPrep, nextLive, _⟩ := linkSpec.prepare tick linkLive
  cases linkOffer with
  | some offer =>
    exact lower_live_link_ready_to_call linkSpec linkLive related cache linkClock linkPrep deviceSize returned
  | none =>
    obtain ⟨ipOffer, nextIp, _, ipPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
    cases ipOffer with
    | none =>
      obtain ⟨control, joined, step, kept⟩ :=
        lower_both_idle_to_call related cache linkClock ipClock linkPrep ipPrep returned
      exact ⟨control, joined, none, step, kept⟩
    | some unit =>
      obtain ⟨decision, headed, header, _, _, ready, _⟩ := linkSpec.header unit.requested nextLive
      cases decision with
      | Now offer =>
        have linkFits := (ready offer rfl).1
        have ipFits := (ipOffers unit rfl).1
        obtain ⟨total, added, _⟩ := Library.ok_of_spec
          (Usize.add_spec (x := offer.len) (y := unit.len) (by omega))
        exact lower_ip_ready_to_call related cache linkClock ipClock linkPrep ipPrep header added deviceSize returned
      | Never why =>
        exact lower_live_ip_refused_to_call linkSpec ipSpec linkLive ipLive related cache linkClock ipClock
          linkPrep ipPrep header deviceSize returned
      | Later =>
        exact lower_live_ip_deferred_to_call linkSpec ipSpec retryCalls linkLive ipLive related cache linkClock ipClock
          linkPrep ipPrep header deviceSize returned

/-- Match lower prepare and emit under row agreement, keeping the native
socket set and the joined TCP table through the call. -/
theorem lower_live_step_to_call
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Machines.Calls.Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : Machines.Calls.JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (sizeBound : linkBound + ipBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr := { before.concrete.sockets with tcp := { before.concrete.sockets.tcp with
    host := { before.concrete.sockets.tcp.host with rows := before.joined.upper.first.rows } } }
  let view : Point := { before with concrete := { before.concrete with sockets } }
  have exactView : Related view.concrete.ifaceState view.concrete.sockets view.control view.joined :=
    related.2
  obtain ⟨control, joined, frame, call, kept⟩ :=
    lower_live_step_to_call_exact (tcp := tcp) (udp := udp) (before := view) linkSpec ipSpec retryCalls linkLive ipLive
      exactView cache linkClock ipClock sizeBound deviceSize returned
  have layout := call.withSockets before.concrete.sockets
  have written : joined.upper.first.rows = before.joined.upper.first.rows :=
    congrArg (fun state => state.upper.first.rows) kept
  refine ⟨control, joined, frame, ?_, ⟨?_, ?_⟩⟩
  · cases before
    exact layout
  · rw [written]
    exact related.1
  · rw [written]
    exact kept

#print axioms lower_live_step_to_call

end StackGlue.Poll
