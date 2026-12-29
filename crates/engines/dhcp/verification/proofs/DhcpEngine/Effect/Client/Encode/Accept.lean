import DhcpEngine.Effect.Client.Encode.Parts
import DhcpEngine.Effect.Dhcp.Limits

/-! # What the builder checks of a configuration's messages

`Accepted` collects what the builder's checks say about the configuration it
stores: the spans lie in the values, the request list and the vendor class are
values option 55 and option 60 may hold (RFC 2132 sections 9.8 and 9.13), and
the longest message the client sends fits a datagram. `octs` counts the octets
of an option as the builder does (`builder.option_octets`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The octets an option value of `n` octets takes, as `builder.option_octets`
counts them: one past the largest message for a value longer than it. -/
def octs (n : Nat) : Nat := if 65507 < n then 65508 else minTlvCost n

theorem octs_le (n : Nat) : octs n ≤ 66022 := by
  unfold octs minTlvCost
  split
  · omega
  · split <;> omega

/-- The longest send the builder allows (`MAX_SEND`): a 576-octet IPv4 datagram
less its 20-octet IP header and 8-octet UDP header (RFC 791 section 3.1). -/
theorem max_send_val : MAX_SEND.val = 548 := by simp [MAX_SEND]

/-- `builder.option_octets`. -/
theorem option_octets_spec (n : Usize) :
    ∃ r, builder.option_octets n = ok r ∧ r.val = octs n.val := by
  unfold builder.option_octets octs
  by_cases hgt : n > dhcp.MAX_MESSAGE
  · have hgt' : 65507 < n.val := by have := (UScalar.lt_equiv _ _).1 hgt; rw [DhcpEffect.max_message_val] at this; omega
    simp only [hgt, ↓reduceIte, hgt']
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := dhcp.MAX_MESSAGE) (y := 1#usize) (by rw [DhcpEffect.max_message_val]; scalar_tac))
    exact ⟨r, hr, by rw [hrv, DhcpEffect.max_message_val]; rfl⟩
  · have hle : ¬ 65507 < n.val := by
      intro h; exact hgt ((UScalar.lt_equiv _ _).2 (by rw [DhcpEffect.max_message_val]; omega))
    simp only [hgt, ↓reduceIte, hle]
    obtain ⟨r, hr, hrv⟩ := min_tlv_cost_spec n (by unfold minTlvCost; split <;> scalar_tac)
    unfold dhcp.min_tlv_cost at hr
    exact ⟨r, hr, hrv⟩

/-- The octets of the client identifier option, as `sends_fit` counts them. -/
def idOcts (cfg : ClientConfig) : Nat :=
  match cfg.client_id with
  | .Absent => 0
  | .Hardware => octs (1 + (DhcpEngineSend.hwOf cfg).length)
  | .Octets sp => octs sp.length.val

/-- The octets of an optional span's option, as `sends_fit` counts them. -/
def spanOcts : Option server.config.Span → Nat
  | none => 0
  | some s => octs s.length.val

/-- The octets of option 51, when the configuration requests a lease. -/
def leaseOcts (cfg : ClientConfig) : Nat :=
  match cfg.requested_lease with
  | none => 0
  | some _ => 6

/-- A request list code that is pad or end. -/
def framingCode (c : U8) : Bool := decide (c = 0#u8) || decide (c = 255#u8)

/-- The loop of `builder.request_list_sound`. -/
theorem request_list_sound_loop_spec (codes : Slice U8) :
    ∀ k (fr kp : Bool) (i : Usize), codes.val.length - i.val = k → i.val ≤ codes.val.length →
      builder.request_list_sound_loop codes fr kp i =
        ok (fr || (codes.val.drop i.val).any framingCode,
          kp || (codes.val.drop i.val).any DhcpEngineSend.keptBeforeDiscover) := by
  intro k
  induction k with
  | zero =>
    intro fr kp i hk hi
    rw [builder.request_list_sound_loop]
    have hnot : ¬ (i < Slice.len codes) := by change ¬ (i.val < codes.val.length); omega
    have hd : codes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hnot, hd]
  | succ k ih =>
    intro fr kp i hk hi
    rw [builder.request_list_sound_loop]
    have hlt : i.val < codes.val.length := by omega
    have hlt_u : i < Slice.len codes := hlt
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpEncode.slice_idx codes i hlt, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok, ih _ _ i2 (by omega) (by omega), hi2v', List.drop_eq_getElem_cons hlt]
    simp only [List.any_cons, framingCode, DhcpEngineSend.keptBeforeDiscover, Bool.or_assoc]

/-- What the builder checks of a configuration and its values,
as far as the messages the client sends need it. -/
structure Accepted (cfg : ClientConfig) (vals : List U8) : Prop where
  /-- At most 16 octets of hardware address (RFC 2131 section 2). -/
  hlen : cfg.hlen.val ≤ 16
  /-- A client identifier of at least two octets (RFC 2132 section 9.14). -/
  id_octets : ∀ sp, cfg.client_id = .Octets sp →
    2 ≤ sp.length.val ∧ sp.start.val + sp.length.val ≤ vals.length
  /-- An identifier from the hardware address has one to send. -/
  id_hardware : cfg.client_id = .Hardware → cfg.hlen.val ≠ 0
  /-- The request list lies in the values, holds no pad or end, and keeps a
  code a DHCPINFORM before any DHCPDISCOVER sends. -/
  prl : ∀ sp, cfg.prl = some sp → sp.start.val + sp.length.val ≤ vals.length ∧
    (∀ c ∈ DhcpEngineSend.spanOctets vals sp, c ≠ 0#u8 ∧ c ≠ 255#u8) ∧
    (DhcpEngineSend.spanOctets vals sp).filter DhcpEngineSend.keptBeforeDiscover ≠ []
  /-- The vendor class lies in the values and has at least one octet. -/
  vendor : ∀ sp, cfg.vendor_class = some sp →
    sp.start.val + sp.length.val ≤ vals.length ∧ sp.length.val ≠ 0
  /-- The maximum message size is at least 576 (RFC 2132 section 9.10). -/
  maximum_size : 576 ≤ cfg.maximum_size.val
  /-- The longest message the client sends fits `MAX_SEND` (548) octets. -/
  fits : 244 + idOcts cfg +
    max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28 ≤ 548

/-- The span's octets have the span's length when it lies in the values. -/
theorem spanOctets_length (vals : List U8) (sp : server.config.Span)
    (h : sp.start.val + sp.length.val ≤ vals.length) :
    (DhcpEngineSend.spanOctets vals sp).length = sp.length.val := by
  simp only [DhcpEngineSend.spanOctets, h, ↓reduceIte, List.length_take, List.length_drop]
  omega

end DhcpClientEncode
