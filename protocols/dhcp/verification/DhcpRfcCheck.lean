import DhcpRfc

/-! # Inputs for the DHCP acceptance file

The DHCPDISCOVER of the spec's examples (`Dhcp.Examples.discover`: an
Ethernet client, BROADCAST set, option 53 of value 1 and 'end'), as a slice,
with what the spec reads in it. The acceptance file feeds it to broken
stand-ins of the translated functions, which answer it wrongly. Nothing
but `Acceptance.lean` imports this file: its facts are computed by the
kernel. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

namespace DhcpRfcCheck

/-- A slice of the given bytes. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- The DHCPDISCOVER as translated octets. -/
def discoverWire : Slice U8 :=
  sl (Dhcp.Examples.discover.map fun x => ⟨x.toBitVec⟩) (by simp only [List.length_map]; decide +kernel)

theorem discover_bytes :
    discoverWire.val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) = Dhcp.Examples.discover := by
  simp only [discoverWire, sl_val, List.map_map]
  conv_rhs => rw [← List.map_id Dhcp.Examples.discover]
  apply List.map_congr_left
  intro x _
  rfl

theorem discover_length : Dhcp.Examples.discover.length ≤ Usize.max := by
  have : Dhcp.Examples.discover.length = 244 := by decide +kernel
  rw [this]
  scalar_tac

theorem discover_lenOk : Dhcp.lenOk Dhcp.Examples.discover := by
  have : Dhcp.Examples.discover.length = 244 := by decide +kernel
  unfold Dhcp.lenOk
  rw [this]
  decide

/-- A decoder that rejects the DHCPDISCOVER as too short breaks the decoder
contract: it is long enough. -/
theorem tooShort_wrong (dec : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message)
    (h : dec Dhcp.Examples.discover = .error (.reject .tooShort)) : ¬ Dhcp.DecoderCorrect dec := by
  intro hc
  have hv := hc Dhcp.Examples.discover
  rw [h] at hv
  exact hv.2 discover_lenOk

/-- What the spec reads in the DHCPDISCOVER: no deviation, option 53 of
value 1, the BROADCAST bit set. -/
theorem discover_reading :
    (Dhcp.decode Dhcp.Examples.discover).map
      (fun r => (r.deviations, r.msg.opts 53, r.msg.broadcast)) = .ok ([], some [1], true) := by
  decide +kernel

theorem discover_read : ∃ rd, Dhcp.decode Dhcp.Examples.discover = .ok rd ∧
    rd.deviations = [] ∧ rd.msg.opts 53 = some [1] ∧ rd.msg.broadcast = true := by
  have e := discover_reading
  cases hd : Dhcp.decode Dhcp.Examples.discover with
  | error r => rw [hd] at e; cases e
  | ok rd =>
    rw [hd] at e
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at e
    exact ⟨rd, rfl, e.1, e.2.1, e.2.2⟩

/-- Every reading of the DHCPDISCOVER is that one. -/
theorem discover_facts {rd : Dhcp.Reading} (h : Dhcp.decode Dhcp.Examples.discover = .ok rd) :
    rd.deviations = [] ∧ rd.msg.opts 53 = some [1] ∧ rd.msg.broadcast = true := by
  obtain ⟨rd', hd, facts⟩ := discover_read
  rw [hd, Except.ok.injEq] at h
  subst h
  exact facts

theorem discover_conforms : ∃ m, Dhcp.Conforms Dhcp.Examples.discover m := by
  obtain ⟨rd, hd, hdev, -⟩ := discover_read
  exact ⟨rd.msg, rd, hd, rfl, hdev⟩

/-- The translated `decode` accepts the DHCPDISCOVER. -/
theorem discover_decoded : ∃ m, dhcp.decode discoverWire = ok (.Ok m) := by
  obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc discoverWire
  cases r with
  | Ok m => exact ⟨m, hr⟩
  | Err e =>
    rw [discover_bytes] at hv
    obtain ⟨rd, hd, -⟩ := discover_read
    rw [hd] at hv
    cases hv

/-- An index of no instances. -/
def emptyIndex : dhcp.Index :=
  ⟨Array.repeat 256#usize 0#u8, Array.repeat 256#usize 0#u16, Array.repeat 256#usize 0#u8⟩

end DhcpRfcCheck
