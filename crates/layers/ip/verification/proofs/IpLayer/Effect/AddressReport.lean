import IpLayer.Effect.Address6
import IpLayer.Effect.Address6Marks
import RfcFormIpReading

/-! # `Ip::address6`, for every kind of report

`address6` sets the report's marks in IP's table and runs `apply6` on it when an address became one
IP holds, is no longer one, or changed between preferred and deprecated. That is exactly when the
report changes the configured addresses `rfc/ip` has (`Whole.Six.report`; RFC 4862 5.4, 5.4.5, 5.5.4).
Otherwise at most the marks of the refused addresses change, which `rfc/ip` does not have. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `address6` on the report `r_`: `six1` is IP's table with the report's marks, and `ch` whether it
runs `apply6` on it. -/
structure AddressReported (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (r_ : fictionet_interface_packets.AddressReport) (six1 : Configured6) (ch : Bool) : Prop where
  addresses : six1.addresses = s.host.six.addresses
  len : six1.len = s.host.six.len
  gateway : six1.gateway = s.host.six.gateway
  router : six1.router = s.host.six.router
  changes : six1.changes = s.host.six.changes
  run : Ip.address6 mem s now r_ =
    if ch then Ip.apply6 mem { s with host := { s.host with six := six1 } } now
    else ok { s with host := { s.host with six := six1 } }
  reads : ∀ v : Whole.Six, v.configured = configuredOf s.host.six →
    (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured = configuredOf six1
  quiet : ch = false → six1 = { s.host.six with refused := six1.refused }
  moved : ch = true → configuredOf six1 ≠ configuredOf s.host.six

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {r_ : fictionet_interface_packets.AddressReport}

/-- A report that says whether `a` is unique and whether duplicate, from what its scan answers. -/
private theorem unique_reported {a : U128} {unique dup : Bool} {answer : Result ScanAnswer}
    (small : s.host.six.len.val ≤ 8) (marks : ScanMarks s.host.six a unique dup 0 false answer)
    (run : ∀ {addresses len assigned deprecated refused duplicate gateway router changes changed},
      answer = ok (addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes, changed) →
      Ip.address6 mem s now r_ =
        if changed then Ip.apply6 mem { s with host := { s.host with
          six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } } now
        else ok { s with host := { s.host with
          six := { addresses, len, assigned, deprecated, refused, duplicate, gateway, router, changes } } })
    (reading : ∀ v : Whole.Six, (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured =
      v.configured.map fun e =>
        if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := unique, duplicate := dup } else e) :
    ∃ six1 ch, AddressReported mem s now r_ six1 ch := by
  obtain ⟨asg, ref, dupArr, ch, scan, marked, markedDup, told⟩ := marks
  have reads := configuredOf_marked small marked markedDup
  refine ⟨{ s.host.six with assigned := asg, refused := ref, duplicate := dupArr }, ch, rfl, rfl, rfl, rfl, rfl, run scan,
    fun v same => by rw [reading, same]; exact reads.symm, fun still => ?_, fun changed => ?_⟩
  · have same : asg = s.host.six.assigned := by
      apply Std.Array.ext
      apply List.ext_getElem?
      intro j
      rw [marked]
      split
      · rename_i here
        by_contra other
        exact absurd (told.mpr (.inr ⟨j, here.1, here.2.1, here.2.2, .inl (Ne.symm other)⟩)) (by simp [still])
      · rfl
    have sameDup : dupArr = s.host.six.duplicate := by
      apply Std.Array.ext
      apply List.ext_getElem?
      intro j
      rw [markedDup]
      split
      · rename_i here
        by_contra other
        exact absurd (told.mpr (.inr ⟨j, here.1, here.2.1, here.2.2, .inr (Ne.symm other)⟩)) (by simp [still])
      · rfl
    rw [same, sameDup]
  · obtain ⟨j, -, inside, named, other⟩ := (told.mp changed).resolve_left (by simp)
    exact fun same => configuredOf_mark_changes small inside named other (reads.symm.trans same)

/-- A report that says whether `a` is deprecated. -/
private theorem deprecated_reported {a : U128} {d : Bool} (small : s.host.six.len.val ≤ 8)
    (run : Ip.address6 mem s now r_ = Ip.deprecate6 mem s now a d)
    (reading : ∀ v : Whole.Six, (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured =
      v.configured.map fun e =>
        if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with deprecated := d } else e) :
    ∃ six1 ch, AddressReported mem s now r_ six1 ch := by
  obtain ⟨dep, ch, scan⟩ := deprecate6_loop_ok a d _ s.host.six false 0#usize small rfl
  obtain ⟨marked, told⟩ := deprecate6_loop_marks a d _ s.host.six false 0#usize small rfl
    _ _ _ _ _ _ _ _ _ _ scan
  have reads := configuredOf_deprecated small marked
  refine ⟨{ s.host.six with deprecated := dep }, ch, rfl, rfl, rfl, rfl, rfl,
    run.trans (deprecate6_run scan), fun v same => by rw [reading, same]; exact reads.symm,
    fun still => ?_, fun changed => ?_⟩
  · subst still
    rw [(deprecate6_loop_unchanged a d _ s.host.six false 0#usize small rfl _ _ _ _ _ _ _ _ _ scan).2.1]
  · obtain ⟨j, -, inside, named, other⟩ := (told changed).resolve_left (by simp)
    exact fun same => configuredOf_deprecate_changes small inside named other (reads.symm.trans same)

/-- `address6` on a report of any kind. -/
theorem address6_report (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (r_ : fictionet_interface_packets.AddressReport) (small : s.host.six.len.val ≤ 8) :
    ∃ six1 ch, AddressReported mem s now r_ six1 ch := by
  cases r_ with
  | Assigned a => exact unique_reported small (address6_loop0_marks a _ small) address6_assigned fun _ => rfl
  | Duplicate a d => exact unique_reported small (address6_loop1_marks a _ small) address6_duplicate fun _ => rfl
  | Invalid a => exact unique_reported small (address6_loop2_marks a _ small) address6_invalid fun _ => rfl
  | Deprecated a => exact deprecated_reported (a := a) (d := true) small rfl fun _ => rfl
  | Preferred a => exact deprecated_reported (a := a) (d := false) small rfl fun _ => rfl

end IpLayerSix
