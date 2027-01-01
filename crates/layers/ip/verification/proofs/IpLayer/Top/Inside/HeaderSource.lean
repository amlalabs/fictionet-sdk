import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.Inside.Event
import IpLayer.Top.Inside.HeaderSize
import IpLayer.Top.SourceHeld

/-! # The source of a send that stays inside the host

It is an address of the host itself, so one that a send on the link may have too (`header_now_source`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {e4 : List Cidr4} {e6 : Addresses6}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {view : IpAdmissionView}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- An IPv4 address of the host itself is one it holds, or one it takes in that is no broadcast address. -/
theorem IpAdmissionReads.takes_local4 (reads : IpAdmissionReads mem host view) {octets : Std.Array U8 4#usize}
    (own : Host.takes_local mem host (.V4 octets) = ok true) :
    Host.holds4 mem host (core.num.U32.from_be_bytes octets) = ok true ∨
      v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes octets) = ok true ∧
        v4.broadcast4 mem host (core.num.U32.from_be_bytes octets) = ok false := by
  rw [reads.takes_local_run] at own
  have own := Library.ok_inj own
  simp only [IpAdmissionView.takesLocal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at own
  rw [reads.holds4_run, reads.takes4_run, reads.broadcast4_run]
  refine own.imp (congrArg ok) fun ⟨⟨off, _⟩, takes⟩ => ⟨congrArg ok takes, congrArg ok (bcast4_off_net ?_ off)⟩
  simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes
  exact takes.1.2

private theorem check_send6_source (addresses : HoldsAddresses mem host e4 e6) {d : Std.Array U8 16#usize}
    {hop : Option fictionet_core.addresses.Address} (aim : rq.destination = .V6 d)
    (run : Host.check_send6 mem host rq (core.num.U128.from_be_bytes d) false = ok (.Ok hop)) :
    rq.initializing = true ∨ host.config.any_ip = true ∨ HeldSource e4 e6 rq.source := by
  cases (check_send6_effect ..).mp run with
  | checked source _ _ _ _ _ _ pick =>
    rw [source]
    cases pick with
    | unspecified _ asked => exact .inl (initializing_of_asked6 aim asked)
    | cached _ no => cases no
    | sender _ _ sender =>
      cases sender with
      | held holds => exact .inr (.inr (addresses.source6 holds))
      | anyIp _ ours => exact .inr (.inl (IpLayerRoutes.any_ip_ours6_taken mem ours).1)

/-- **A send that gets a header inside the host** is an initializing host's, or `any_ip` is on, or its source is an address
the host holds. -/
theorem header_inside_source (reads : IpAdmissionReads mem s.host view) (addresses : HoldsAddresses mem s.host e4 e6)
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Ip.header_inside mem s rq = ok (.Now head)) :
    rq.initializing = true ∨ s.host.config.any_ip = true ∨ HeldSource e4 e6 rq.source := by
  obtain ⟨_, -, run⟩ := (header_inside_effect ..).mp run
  cases run with
  | unspecified _ _ _ _ _ asked =>
    rw [initialization4_eq] at asked
    have yes := Library.ok_inj asked
    simp only [initializing4, Bool.and_eq_true] at yes
    exact .inl yes.1.1.1
  | held _ source _ _ _ own =>
    rw [source] at own ⊢
    exact .inr ((reads.takes_local4 own).symm.imp (fun ours => (IpLayerRoutes.any_ip_ours4_taken mem ours.1).1) addresses.source4)
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 aim found => cases found with | passed check => exact check_send6_source addresses aim check
  | v6Refused _ found =>
    cases found with
    | refused check => rcases check_send6_refuses check with no | no <;> cases no

end IpLayerTop
