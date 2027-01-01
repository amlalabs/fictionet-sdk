import IpLayer.Effect.Deprecate6
import FictionetLayerIp.Groups.Ip_address6_loop0

/-! # `Ip::address6`, by what its scan answers

`address6` scans the configured addresses for the reported one (`address6_loopN`, one scan per kind
of report), puts the table the scan answers in IP's place, and runs `apply6` when a mark that decides
which addresses IP holds changed. A scan keeps the addresses (`address6_loopN_places`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop0_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop0 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop0.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop1_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop1 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop1.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop2_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop2 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop2.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The report that `address` is unique: IP configured again when a mark changed. -/
theorem address6_assigned {address : U128} {addresses len assigned deprecated refused duplicate gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop0 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Assigned address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- The report that `address` is a duplicate: IP configured again when a mark changed. -/
theorem address6_duplicate {address : U128} {d} {addresses len assigned deprecated refused duplicate gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop1 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Duplicate address d) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- The report that `address` is no longer valid: IP configured again when a mark changed. -/
theorem address6_invalid {address : U128} {addresses len assigned deprecated refused duplicate gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop2 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Invalid address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- A report of an address sets marks of the IPv6 table, not its addresses, and may configure IP again. -/
theorem address6_ran {report : fictionet_interface_packets.AddressReport}
    (ran : Ip.address6 mem ip now report = ok ip') :
    ∃ six, (six.addresses = ip.host.six.addresses ∧ six.len = ip.host.six.len) ∧
      (Ip.apply6 mem { ip with host := { ip.host with six } } now = ok ip' ∨
        ip' = { ip with host := { ip.host with six } }) := by
  have scanned := ran
  unfold Ip.address6 at scanned
  cases report
  case Deprecated => exact deprecate6_ran scanned
  case Preferred => exact deprecate6_ran scanned
  all_goals
    obtain ⟨⟨addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes, changed⟩, scan, -⟩ := Library.bind_ok_inv scanned
    first
      | rw [address6_assigned scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes }, address6_loop0_places scan, ?_⟩
      | rw [address6_duplicate scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes }, address6_loop1_places scan, ?_⟩
      | rw [address6_invalid scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes }, address6_loop2_places scan, ?_⟩
    cases changed
    · exact .inr (Library.ok_inj ran).symm
    · exact .inl ran

end IpLayerSix
