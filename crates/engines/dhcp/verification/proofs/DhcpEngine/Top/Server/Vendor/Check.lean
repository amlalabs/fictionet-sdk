import DhcpEngine.Top.Server.Vendor.Rfc
import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Check
import DhcpSpecFacts

/-! # The refutation for the vendor acceptance test

The settings of `DhcpServerCheck.sample` say that option 43 holds several items
(`several_vendor_items`). The mutant `mutReceive` is a `receive` that
answers every datagram with a DHCPOFFER whose option 43 is the one octet 1:
option 1 with no length octet, a value that does not scan as encapsulated
vendor-specific options. `refutes_raw`: the vendor statement fails for it,
since RFC 2132 §8.4 asks a vendor with several items to encode option 43 as
encapsulated options (`Dhcp.VendorEncapsulationShould`), and the one-call
run from `s0` sends that offer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerVendorCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A DHCPOFFER whose option 43 is [1]. -/
def offerBytes : Dhcp.Bytes := Dhcp.Examples.packet [53, 1, 2, 43, 1, 1, 255]

theorem offer_length : offerBytes.length = 247 := by decide +kernel

/-- The offer as translated octets. -/
def offerWire : Slice U8 :=
  DhcpEngineCheck.sl (offerBytes.map fun x => ⟨x.toBitVec⟩)
    (by simp only [List.length_map, offer_length]; decide)

theorem offer_octets :
    List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) (offerWire.val.take (247#usize).val) =
      offerBytes := by
  have hl : (247#usize).val = (offerBytes.map fun x => (⟨x.toBitVec⟩ : U8)).length := by
    simp [offer_length]
  rw [hl]
  simp only [offerWire, DhcpEngineCheck.sl_val, List.take_length, List.map_map]
  conv_rhs => rw [← List.map_id offerBytes]
  apply List.map_congr_left
  intro x _
  rfl

theorem offer_reading :
    (Dhcp.decode offerBytes).map (fun r => r.msg.opts 43) = .ok (some [1]) := by
  decide +kernel

/-- Where the offer goes. -/
def dest0 : server.Dest where
  source := DhcpAddress.addr 3232235521#u32
  destination := DhcpAddress.broadcast
  port := 68#u16
  link := .Broadcast

/-- The mutant: a `receive` that answers every datagram with the offer
whose option 43 is [1], changing nothing. -/
def mutReceive (_inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su)
    (_payload : Slice U8) (_iface : core.net.ip_addr.Ipv4Addr) (_out : Slice U8) :
    Result (server.Outcome × server.Server M B O D Pl J Po Va Pa Cl Cs Su × Slice U8) :=
  ok (.Reply 247#usize dest0, s, offerWire)

/-- RFC 2132 §8.4: with several items in option 43, a server whose replies
carry option 43 values that do not scan as encapsulated options breaks the
statement on the one-call run from `s0`. -/
theorem refutes_raw : ¬ (srvVendorRfc @mutReceive) := by
  intro h
  have hrun := h mem lawful sample ⟨1000000#u64⟩ arenas s0 build_ok 1
    (fun _ => s0) (fun _ => false) (fun _ => ⟨0#u64⟩) (fun _ => false) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Reply 247#usize dest0)
    (fun _ => offerWire) rfl
    (by intro i _; simp [mutReceive])
  have hall := List.forall_iff_forall_mem.1 hrun
  have hmem := hall _ (List.mem_filterMap.2 ⟨0, by simp, rfl⟩)
  obtain ⟨rd, hd, h43⟩ : ∃ rd, Dhcp.decode offerBytes = .ok rd ∧ rd.msg.opts 43 = some [1] := by
    have e := offer_reading
    cases hd : Dhcp.decode offerBytes with
    | error r => rw [hd] at e; cases e
    | ok rd =>
      rw [hd] at e
      simp only [Except.map, Except.ok.injEq] at e
      exact ⟨rd, rfl, e⟩
  have h2 := hmem.2 rfl
  rw [offer_octets, hd] at h2
  have henc := h2 [1] h43
  exact henc.1 (by rw [DhcpSpecFacts.scan_cut 1 (by decide) (by decide)])

end DhcpServerVendorCheck
