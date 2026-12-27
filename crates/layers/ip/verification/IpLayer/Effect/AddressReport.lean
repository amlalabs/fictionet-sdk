import IpLayer.Effect.Address6Marks
import IpLayer.Effect.Deprecate6
import RfcFormIpReading

/-! # `Ip::address6`, for every kind of report

`address6` sets the report's marks in IP's table and runs `apply6` on it, when a mark changed; when
none did it leaves IP as it was. A mark changes exactly when the report changes the configured
addresses `rfc/ip` has (`Whole.Six.report`; RFC 4862 5.4, 5.4.5, 5.5.4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `address6` on the report `r_`, from a table that reads as the configured addresses of `v`:
`six1` is IP's table with the report's marks, and `ch` whether it runs `apply6` on it. -/
theorem address6_report (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (r_ : fictionet_interface_packets.AddressReport) {v : Whole.Six}
    (small : s.host.six.len.val ≤ 8) (reads : v.configured = configuredOf s.host.six) :
    ∃ (six1 : Configured6) (ch : Bool),
      six1.addresses = s.host.six.addresses ∧ six1.len = s.host.six.len ∧
      six1.gateway = s.host.six.gateway ∧ six1.router = s.host.six.router ∧
      six1.changes = s.host.six.changes ∧
      (Ip.address6 mem s now r_ =
        if ch then Ip.apply6 mem { s with host := { s.host with six := six1 } } now
        else ok { s with host := { s.host with six := six1 } }) ∧
      (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured = configuredOf six1 ∧
      (ch = false → six1 = s.host.six) ∧
      (ch = true → (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured ≠ v.configured) := by
  cases r_ with
  | Assigned a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop0_ok a _ s.host.six false 0#usize small rfl
    obtain ⟨hm, hch⟩ := address6_loop0_marks a _ s.host.six false 0#usize small rfl
      _ _ _ _ _ _ _ _ hloop
    refine ⟨{ s.host.six with assigned := asg }, ch,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold Ip.address6; simp only [hloop, bind_ok]; rfl
    · show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := true } else e) = _
      rw [reads, configuredOf_marked small (fun j => hm j)]
    · intro hf; subst hf
      obtain ⟨-, hasg, -⟩ := address6_loop0_unchanged a _ s.host.six false 0#usize small rfl
        _ _ _ _ _ _ _ hloop
      rw [hasg]
    · intro ht
      show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := true } else e) ≠ _
      rw [reads]
      rcases hch ht with h0 | ⟨j, -, hj, hja, hjb⟩
      · cases h0
      · exact configuredOf_mark_changes small hj hja hjb
  | Duplicate a d =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop1_ok a _ s.host.six false 0#usize small rfl
    obtain ⟨hm, hch⟩ := address6_loop1_marks a _ s.host.six false 0#usize small rfl
      _ _ _ _ _ _ _ _ hloop
    refine ⟨{ s.host.six with assigned := asg }, ch,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold Ip.address6; simp only [hloop, bind_ok]; rfl
    · show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := false } else e) = _
      rw [reads, configuredOf_marked small (fun j => hm j)]
    · intro hf; subst hf
      obtain ⟨-, hasg, -⟩ := address6_loop1_unchanged a _ s.host.six false 0#usize small rfl
        _ _ _ _ _ _ _ hloop
      rw [hasg]
    · intro ht
      show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := false } else e) ≠ _
      rw [reads]
      rcases hch ht with h0 | ⟨j, -, hj, hja, hjb⟩
      · cases h0
      · exact configuredOf_mark_changes small hj hja hjb
  | Invalid a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop2_ok a _ s.host.six false 0#usize small rfl
    obtain ⟨hm, hch⟩ := address6_loop2_marks a _ s.host.six false 0#usize small rfl
      _ _ _ _ _ _ _ _ hloop
    refine ⟨{ s.host.six with assigned := asg }, ch,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold Ip.address6; simp only [hloop, bind_ok]; rfl
    · show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := false } else e) = _
      rw [reads, configuredOf_marked small (fun j => hm j)]
    · intro hf; subst hf
      obtain ⟨-, hasg, -⟩ := address6_loop2_unchanged a _ s.host.six false 0#usize small rfl
        _ _ _ _ _ _ _ hloop
      rw [hasg]
    · intro ht
      show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := false } else e) ≠ _
      rw [reads]
      rcases hch ht with h0 | ⟨j, -, hj, hja, hjb⟩
      · cases h0
      · exact configuredOf_mark_changes small hj hja hjb
  | Deprecated a =>
    obtain ⟨dep, ch, hloop⟩ := deprecate6_loop_ok a true _ s.host.six false 0#usize small rfl
    obtain ⟨hm, hch⟩ := deprecate6_loop_marks a true _ s.host.six false 0#usize small rfl
      _ _ _ _ _ _ _ _ hloop
    refine ⟨{ s.host.six with deprecated := dep }, ch,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl
    · show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with deprecated := true } else e) = _
      rw [reads, configuredOf_deprecated small (fun j => hm j)]
    · intro hf; subst hf
      obtain ⟨-, hdep, -⟩ := deprecate6_loop_unchanged a true _ s.host.six false 0#usize small rfl
        _ _ _ _ _ _ _ hloop
      rw [hdep]
    · intro ht
      show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with deprecated := true } else e) ≠ _
      rw [reads]
      rcases hch ht with h0 | ⟨j, -, hj, hja, hjb⟩
      · cases h0
      · exact configuredOf_deprecate_changes small hj hja hjb
  | Preferred a =>
    obtain ⟨dep, ch, hloop⟩ := deprecate6_loop_ok a false _ s.host.six false 0#usize small rfl
    obtain ⟨hm, hch⟩ := deprecate6_loop_marks a false _ s.host.six false 0#usize small rfl
      _ _ _ _ _ _ _ _ hloop
    refine ⟨{ s.host.six with deprecated := dep }, ch,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl
    · show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with deprecated := false } else e) = _
      rw [reads, configuredOf_deprecated small (fun j => hm j)]
    · intro hf; subst hf
      obtain ⟨-, hdep, -⟩ := deprecate6_loop_unchanged a false _ s.host.six false 0#usize small rfl
        _ _ _ _ _ _ _ hloop
      rw [hdep]
    · intro ht
      show (v.configured.map fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with deprecated := false } else e) ≠ _
      rw [reads]
      rcases hch ht with h0 | ⟨j, -, hj, hja, hjb⟩
      · cases h0
      · exact configuredOf_deprecate_changes small hj hja hjb

end IpLayerSix
