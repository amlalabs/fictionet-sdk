import DhcpClientObligations

/-! # A reply type under a request 'op' is not received

Two payloads that differ only in the DHCP message type: the protocol
spec's example DHCPDISCOVER (`Dhcp.Examples.discover`, 'op' BOOTREQUEST),
and the same packet with message type DHCPOFFER. The second has a reading
with the deviation `opMismatch` (RFC 2131 section 3: 'op' must agree with
the message type's direction), so it is not deliverable, and the
translated `Received::new` returns `none`. The first is deliverable, and
`Received::new` returns its message. Both are evaluated by the spec's
decoder with `decide +kernel`. Nothing imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Examples

/-- The example DHCPDISCOVER with message type DHCPOFFER. -/
def mismatched : Dhcp.Bytes := Dhcp.Examples.packet [53, 1, 2, 255]

theorem mismatched_reading :
    (match Dhcp.decode mismatched with
      | .ok rd => decide (Dhcp.Deviation.opMismatch ∈ rd.deviations)
      | .error _ => false) = true := by
  decide +kernel

theorem mismatched_not_deliverable (w : Dhcp.Message) :
    ¬ DhcpEngineSpec.Interface.Deliverable mismatched w := by
  rintro ⟨rd, hd, -, hn⟩
  have h := mismatched_reading
  rw [hd] at h
  exact hn (of_decide_eq_true h)

theorem mismatched_fits : mismatched.length ≤ Usize.max :=
  fits_usize (by decide +kernel)

/-- `Received::new` returns `none` for the mismatched payload. -/
theorem mismatched_refused :
    Received.new sliceRef (sliceOf mismatched mismatched_fits) = ok none := by
  obtain ⟨ret, hn, hm⟩ := received_new_spec (inst := sliceRef) (bytes := id) (fun _ => rfl)
    (sliceOf mismatched mismatched_fits)
  cases ret with
  | none => exact hn
  | some m =>
    obtain ⟨-, -, hdel⟩ := hm
    rw [id, wire_sliceOf] at hdel
    exact absurd hdel (mismatched_not_deliverable _)

theorem discover_reading :
    (match Dhcp.decode Dhcp.Examples.discover with
      | .ok rd => decide (Dhcp.Deviation.opMismatch ∈ rd.deviations)
      | .error _ => true) = false := by
  decide +kernel

theorem discover_fits : Dhcp.Examples.discover.length ≤ Usize.max :=
  fits_usize (by decide +kernel)

/-- `Received::new` returns a message for the matching DHCPDISCOVER: the
refusal above is the message type, not the packet. -/
theorem discover_received :
    ∃ m, Received.new sliceRef (sliceOf Dhcp.Examples.discover discover_fits) = ok (some m) := by
  obtain ⟨ret, hn, hm⟩ := received_new_spec (inst := sliceRef) (bytes := id) (fun _ => rfl)
    (sliceOf Dhcp.Examples.discover discover_fits)
  cases ret with
  | some m => exact ⟨m, hn⟩
  | none =>
    exfalso
    rw [id, wire_sliceOf] at hm
    cases hd : Dhcp.decode Dhcp.Examples.discover with
    | error e =>
      have h := discover_reading
      rw [hd] at h
      cases h
    | ok rd =>
      have h := discover_reading
      rw [hd] at h
      exact hm rd.msg ⟨rd, hd, rfl, of_decide_eq_false h⟩

end Examples

end DhcpClient

#print axioms DhcpClient.Examples.mismatched_refused
#print axioms DhcpClient.Examples.discover_received
