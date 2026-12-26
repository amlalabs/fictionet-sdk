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

/-- A lower call can defer IP without asking Link for the next hop. The
regular Link prepare still runs, and any Link frame goes through lower send. -/
def LowerLookupPutOff (driver : device.Device D) (now : time.Instant)
    (s out : Stack R MB) (dev outDev : D) (answer : iface.Went) : Prop :=
  ∃ (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (nextLink : StackDriven.LinkState) (wake : U64) (nextIp : StackDriven.IpState R MB),
    let input := { s with
      link := link, ip := ip
      link_due := if link.due < link.arp_due then link.due else link.arp_due }
    let after := { input with
      link := nextLink, ip := nextIp, lookups := .PutOff
      link_due := if nextLink.due < nextLink.arp_due then nextLink.due else nextLink.arp_due }
    let plan := offer.map fun h => tx.LowerStep.Link ⟨h.len, if h.len < h.least then h.least else h.len⟩
    linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link) ∧
    (ipLayer R MB).prepare s.ip s.last_now = ok (some unit, ip) ∧
    StackEffect.Tx.askRetry input unit.requested =
      ok ({ input with lookups := .PutOff }, some .OnLowerProgress) ∧
    linkTakes.LayerInst.prepare link s.last_now = ok (offer, nextLink) ∧
    linkTakes.LayerInst.wake nextLink = ok wake ∧
    (ipLayer R MB).deferred_for ip s.last_now
      (lowerRetryAfterPrepare offer .OnLowerProgress s.last_now wake) = ok nextIp ∧
    tx.Stack.prepare_lower s = ok (plan, after) ∧
    (match plan with
     | none => ok (.Nothing, after, dev)
     | some step => iface.egress.InterfaceOf.lower_send driver after now dev step) =
      ok (answer, out, outDev)

/-- Follow the native ask. On the asked path it gives the joined call. On the
put-off path it gives IP's deferral and the separate Link prepare. -/
theorem lower_ip_deferred_call_of_offer
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Machines.Calls.Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (idleLive : linkRel link linkLogs linkHistory)
    (defer : ∀ retry, ∃ next, (ipLayer R MB).deferred_for ip before.concrete.ifaceState.stack.last_now retry = ok next)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (cache : before.concrete.ifaceState.stack.link_due.val =
      min before.concrete.ifaceState.stack.link.due.val before.concrete.ifaceState.stack.link.arp_due.val)
    (linkClock : before.concrete.ifaceState.stack.link.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (ipClock : before.concrete.ifaceState.stack.ip.host.now.val ≤ before.concrete.ifaceState.stack.last_now.val)
    (empty : linkTakes.LayerInst.prepare before.concrete.ifaceState.stack.link
      before.concrete.ifaceState.stack.last_now = ok (none, link))
    (prepared : (ipLayer R MB).prepare before.concrete.ifaceState.stack.ip
      before.concrete.ifaceState.stack.last_now = ok (some unit, ip))
    (later : linkTakes.LayerInst.header link unit.requested = ok (.Later, link))
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    (∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined) ∨
    LowerLookupPutOff driver now before.concrete.ifaceState.stack out before.concrete.dev deviceOut answer := by
  let s := before.concrete.ifaceState.stack
  let tick := s.last_now
  have actual := returned
  unfold iface.egress.InterfaceOf.lower_step at actual
  obtain ⟨⟨_, _⟩, lower, _⟩ := Library.bind_ok_inv actual
  obtain ⟨asked, retry, asks⟩ := prepare_lower_ip_ask_of_run cache linkClock ipClock empty prepared later lower
  have live : ∃ log history, linkRel asked.link log history := by
    rcases StackEffect.Tx.askRetry_ran asks with ⟨waiting, request, written⟩ | ⟨written, _⟩
    · obtain ⟨waited, _, wanted, kept, _⟩ := linkSpec.want tick unit.requested idleLive
      obtain ⟨_, woke, _⟩ := linkSpec.wake kept
      obtain ⟨other, askedAgain⟩ := link_retry_after_want wanted woke
      have same := (Library.ok_pair_inj (request.symm.trans askedAgain)).2
      rw [written]
      exact ⟨_, _, same.symm ▸ kept⟩
    · rw [written]
      exact ⟨_, _, idleLive⟩
  obtain ⟨_, _, live⟩ := live
  obtain ⟨token, resolving, _⟩ := LinkEffect.resolving_v6_read asked.link unit.requested
  obtain ⟨offer, nextLink, _, second, nextLive, _, linkOffers, _⟩ := linkSpec.prepare tick live
  obtain ⟨wake, wakes, _⟩ := linkSpec.wake nextLive
  obtain ⟨nextIp, wrote⟩ := defer (lowerRetryAfterPrepare offer retry tick wake)
  obtain ⟨native, arms⟩ := prepare_lower_ip_deferred_any s link nextLink asked
    ip nextIp unit offer before.control.networkPending retry wake cache linkClock ipClock
    empty prepared later asks token resolving second wakes wrote
  rcases arms with ⟨_, written, chain⟩ | ⟨written, rfl⟩
  · have turn : asked.turn = s.turn := congrArg (·.turn) written
    have clock : asked.last_now = s.last_now := congrArg (·.last_now) written
    refine .inl (lower_reprepare_to_call related native chain turn clock ?_ ?_ deviceSize returned)
    · intro header selected
      cases selected
      exact link_prepare_least_zero asked.link nextLink tick header second
    · intro header selected buffer len
      obtain ⟨sent, bytes, _, wrote, preserved, _⟩ := (linkOffers header selected).2.2.2.1 buffer len
      exact ⟨sent, bytes, by simpa only [clock] using wrote, preserved⟩
  · rw [written] at asks second native
    have finished := returned
    unfold iface.egress.InterfaceOf.lower_step at finished
    rw [native, Std.bind_ok] at finished
    exact .inr ⟨link, ip, unit, offer, nextLink, wake, nextIp, empty, prepared, asks, second, wakes,
      wrote, native, finished⟩

/-- Read the deferral from the live Link and IP calls. -/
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
    (∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined) ∨
    LowerLookupPutOff driver now before.concrete.ifaceState.stack out before.concrete.dev deviceOut answer := by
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
  obtain ⟨deferredIp, _, deferred, deferredRel, _⟩ := (ipOffers unit rfl).2.2.2.2.2
  exact lower_ip_deferred_call_of_offer linkSpec idleLive
    (fun retry => by
      obtain ⟨next, ran, _⟩ := retryCalls.defer deferred ⟨_, deferredRel.1⟩ retry
      exact ⟨next, ran⟩)
    related cache linkClock ipClock empty prepared unchanged deviceSize returned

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
    (∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        Related next.concrete.ifaceState next.concrete.sockets next.control next.joined) ∨
    LowerLookupPutOff driver now before.concrete.ifaceState.stack out before.concrete.dev deviceOut answer := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨linkOffer, nextLink, _, linkPrep, nextLive, _⟩ := linkSpec.prepare tick linkLive
  cases linkOffer with
  | some offer =>
    exact .inl (lower_live_link_ready_to_call linkSpec linkLive related cache linkClock linkPrep deviceSize returned)
  | none =>
    obtain ⟨ipOffer, nextIp, _, ipPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
    cases ipOffer with
    | none =>
      obtain ⟨control, joined, step, kept⟩ :=
        lower_both_idle_to_call related cache linkClock ipClock linkPrep ipPrep returned
      exact .inl ⟨control, joined, none, step, kept⟩
    | some unit =>
      obtain ⟨decision, headed, header, _, _, ready, _⟩ := linkSpec.header unit.requested nextLive
      cases decision with
      | Now offer =>
        have linkFits := (ready offer rfl).1
        have ipFits := (ipOffers unit rfl).1
        obtain ⟨total, added, _⟩ := Library.ok_of_spec
          (Usize.add_spec (x := offer.len) (y := unit.len) (by omega))
        exact .inl (lower_ip_ready_to_call related cache linkClock ipClock linkPrep ipPrep header added deviceSize returned)
      | Never why =>
        exact .inl (lower_live_ip_refused_to_call linkSpec ipSpec linkLive ipLive related cache linkClock ipClock
          linkPrep ipPrep header deviceSize returned)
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
    (∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now tcp udp before answer frame next ∧
        RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          next.concrete.ifaceState next.concrete.sockets next.control next.joined) ∨
    LowerLookupPutOff driver now before.concrete.ifaceState.stack out before.concrete.dev deviceOut answer := by
  let sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr := { before.concrete.sockets with tcp := { before.concrete.sockets.tcp with
    host := { before.concrete.sockets.tcp.host with rows := before.joined.upper.first.rows } } }
  let view : Point := { before with concrete := { before.concrete with sockets } }
  have exactView : Related view.concrete.ifaceState view.concrete.sockets view.control view.joined :=
    related.2
  have result := lower_live_step_to_call_exact (tcp := tcp) (udp := udp) (before := view) linkSpec ipSpec retryCalls linkLive ipLive
    exactView cache linkClock ipClock sizeBound deviceSize returned
  rcases result with ⟨control, joined, frame, call, kept⟩ | putOff
  swap
  · exact .inr putOff
  have layout := call.withSockets before.concrete.sockets
  have written : joined.upper.first.rows = before.joined.upper.first.rows :=
    congrArg (fun state => state.upper.first.rows) kept
  refine .inl ⟨control, joined, frame, ?_, ⟨?_, ?_⟩⟩
  · cases before
    exact layout
  · rw [written]
    exact related.1
  · rw [written]
    exact kept

#print axioms lower_live_step_to_call

end StackGlue.Poll
