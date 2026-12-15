import StackProofs.Top.Glue.PollLowerMatch
import LinkLayer.Effect.Header

/-! Read the lower retry calls from the live Link and IP relations. -/

open Aeneas Aeneas.Std Result fictionet_stack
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
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait}
    (linkSpec : Machines.Calls.MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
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

end StackGlue.Poll
