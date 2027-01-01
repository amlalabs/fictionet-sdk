import IpLayer.Top.Rfc.NoticeDoneAddress
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Arrive.ReportMoves
import IpLayer.Lemmas.V6.Arrive.V6ArriveCarried
import IpLayer.Step.V4.Arrive

/-! # The link's reports on IP's configured IPv6 addresses

`notice_address`: a report (`ToIp::Address`, RFC 4862 5.4, 5.4.5, 5.5.4) meets
`Machines.Calls.MeetsRfc`'s `arrive` clause (`IpArrives`). A report that changes what the link
last reported of a configured address (unique or not, deprecated or preferred) reconfigures IP; any
other leaves the RFC state as it was (`notice_address_done`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- A report of the link on a configured IPv6 address (`ToIp::Address`). -/
theorem notice_address (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now (.Address r_) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  obtain ⟨still, moved⟩ := notice_address_done mem H c₀ e4 g4 g6 hH hc hrq now r_
  by_cases same : (q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = q.six.configured
  · obtain ⟨_, done, -⟩ := still same
    exact done.arrives hc
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, done, -⟩ := moved same
    exact done.arrives (by unfold GatewayOf at hc ⊢; conv_lhs => rw [hc])

end IpLayerTop

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- What the arrival `below` may have done to the Redirect in force on `h`: an IPv4 packet brought one, or a report of
the link ended it. -/
abbrev bringsRedirect (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet (.Ipv4 p _) => IpLayerTop.BringsRedirect4 (wire p.val) h
  | .Packet _ => False
  | _ => IpLayerHost.redirOf h = none

/-- The arrival `below` may have opened an IPv4 reassembly: only an IPv4 fragment does. -/
abbrev bringsFragment4 : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet (.Ipv4 p _) => ¬ Whole4 (wire p.val)
  | _ => False

theorem ip_arrive_moves (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {out}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
      mem ip now below = ok out) :
    LinkMoves mem (Machines.callNow now) ip out.2 (bringsRedirect out.2.host below ∧ out.1 = .Done) (bringsFragment4 below) ∧
      match below with
      | .Packet _ => IpMoves mem (Machines.callNow now) ip out.2 (bringsRedirect out.2.host below ∧ out.1 = .Done)
          (bringsFragment4 below)
      | _ => out.1 = .Done ∧ ∀ hop, out.2.retry ≠ some (hop, .OnLowerProgress) := by
  have both : ∀ {b learns opens4}, IpMoves mem (Machines.callNow now) ip b learns opens4 →
      LinkMoves mem (Machines.callNow now) ip b learns opens4 ∧ IpMoves mem (Machines.callNow now) ip b learns opens4 :=
    fun moves => ⟨moves.link, moves⟩
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive at ran
  rw [Machines.call_time_eq, bind_ok] at ran
  have clocked : ∀ {c : Bool} {h} {opens4 : Prop}, (if c then Host.set_now mem ip.host (Machines.callNow now) else ok ip.host) = ok h →
      IpMoves mem (Machines.callNow now) ip { ip with host := h } False opens4 := by
    intro c h opens4 ran
    split at ran
    · exact .of_host (host_set_now_moves ran) rfl
    · cases Library.ok_inj ran; exact .refl _
  split at ran
  · split at ran
    · obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
      exact both ((clocked clock).trans (v4_arrive_moves laws ran))
    · obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      exact both ((clocked clock).trans ((v6_arrive_moves laws ran).imp False.elim id))
    · cases Library.ok_inj ran; exact both (.refl _)
  · obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨(ip_address6_moves first).after (ip_lower_progress_moves next), rfl, IpEffect.ip_lower_progress_timed next⟩
  · obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, silence, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    have silence := ip_silence_moves silence
    have ended := LinkMoves.before ((ip_unreachable_moves first).imp silence.moves.host.keeps.trans id) silence
    have moved := ended.progressed (learns := (IpLayerHost.redirOf · = none)) next
    exact ⟨⟨moved.moves.imp (⟨·, rfl⟩) id, moved.places⟩,
      rfl, IpEffect.ip_lower_progress_timed next⟩
  · obtain ⟨h, link, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨(LinkMoves.sized (payload_max := h.payload_max) (.before
      (.of_host (b := { ip with host := h }) (host_link_parameters_moves link) rfl) (ip_router6_moves first))).after
      (ip_lower_progress_moves next), rfl, IpEffect.ip_lower_progress_timed next⟩

end IpLayerMoves
