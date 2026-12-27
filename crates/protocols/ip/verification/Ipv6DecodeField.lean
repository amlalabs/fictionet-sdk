import Ipv6Walk
import Ipv6Walk.Constants

/-! # The field `ipv6::decode` returns, for a walk that ends at a fragment, an AH or an ESP

`ipv6::decode` returns the Next Header field that names the walk's last
header. For a walk that ends at a fragment's data that is the Fragment header:
the headers before it are the ones the walk passed (`Ipv6Walk.Passes`), and
the field is the position of the last of them, or 6 (the fixed header's Next
Header) when there are none. A walk that ends at an AH or ESP, whole or
malformed, records only the headers before it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6DecodeField

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

include hrep hup in
/-- **The field `ipv6::decode` returns for a walk that ends at a fragment's
data.** The Next Header field that names the walk's last header, the
fragment's Fragment header is the last one: the field is the position of the
header before it, or 6 (the fixed header's Next Header) when it is the first
header after the fixed header. -/
theorem decode_field_spec (p : Slice U8) :
    ipv6.decode inst p ⦃ r => ∀ k a, r = .Ok k → k.tail = .Fragment a →
      (∃ e ∈ (ipv6Walk cfg (wire p.val)).exts, e.pos = a.val) ∧
      (∀ e ∈ (ipv6Walk cfg (wire p.val)).exts, e.pos ≤ a.val) ∧
      k.field.val = (match ((ipv6Walk cfg (wire p.val)).exts.filter (fun h => h.pos < a.val)).getLast? with
        | some h => h.pos
        | none => 6) ⦄ := by
  obtain ⟨r, run, result⟩ := ok_of_spec (decode_spec hrep hup p)
  rw [run, WP.spec_ok]
  rintro k a rfl ends
  obtain ⟨hnot, bd, -, hE, hend, hpay, hbase, -, nx, m, b, last, first, way, shown⟩ := decode_shows hrep hup p run
  rw [ends] at shown
  obtain ⟨kind, whole⟩ := shown
  obtain ⟨-, passed, exts, before, field_at⟩ := way.walk hE
  obtain ⟨e, here, -, single⟩ := walk_ends_at_fragment hE whole k.field.val last
  have at_ : a.val = b.val := congrArg _ whole.at_eq
  rw [kind, single] at exts
  have start : WC cfg p bd nx.val (6#usize : Usize).val true (40#usize : Usize).val = ipv6Walk cfg (wire p.val) := by
    rw [first]; exact walk_in_bounds hend hpay hbase hnot
  rw [start] at exts
  rw [exts, at_]
  refine ⟨⟨e, by simp, here⟩, ?_, ?_⟩
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact Nat.le_of_lt (before x mem)
    · rw [List.mem_singleton.mp mem]; exact Nat.le_of_eq here
  · have all : passed.filter (fun h => h.pos < b.val) = passed :=
      List.filter_eq_self.mpr fun x mem => by simpa using before x mem
    have none_ : [e].filter (fun h => h.pos < b.val) = [] := by simp [here]
    rw [List.filter_append, all, none_, List.append_nil]
    exact field_at

/-- The field a walk comes to an AH or ESP by is the last header's of those the spec's walk records. -/
private theorem ipsec_named {p : Slice U8} {bd : ipv6.Bounds} (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) (hpay : bd.payload.val = v6PacketPayloadLength (wire p.val))
    (hbase : bd.base.val = v6PayloadLength (wire p.val))
    (hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none))
    {nx m : U8} {b named : Usize} {last : Bool} (first : nx.val = byteAt (wire p.val) 6)
    (way : Passes cfg p bd nx 40#usize 6#usize true m b named last) (ipsec : m.val = nhAuth ∨ m.val = 50) :
    named.val = (match (ipv6Walk cfg (wire p.val)).exts.getLast? with
      | some h => h.pos
      | none => 6) := by
  obtain ⟨-, passed, exts, -, field_at⟩ := way.walk hE
  have start : WC cfg p bd nx.val (6#usize : Usize).val true (40#usize : Usize).val = ipv6Walk cfg (wire p.val) := by
    rw [first]; exact walk_in_bounds hend hpay hbase hnot
  rw [start, ipsec_exts p bd ipsec, List.append_nil] at exts
  rw [exts]
  exact field_at

/-- **The field `ipv6::decode` gives for an AH or ESP, whole or malformed.** The Next Header
field that names it: that of the last extension header before it, or the fixed header's. -/
theorem decode_ipsec_field_spec (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r => match r with
      | .Ok k => ∀ protocol a, k.tail = .Ipsec protocol a →
          k.field.val = (match (ipv6Walk ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val)).exts.getLast? with
            | some h => h.pos
            | none => 6)
      | .Err e => ∀ a field, e = .IpsecMalformed a field →
          field.val = (match (ipv6Walk ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val)).exts.getLast? with
            | some h => h.pos
            | none => 6) ⦄ := by
  obtain ⟨r, run, -⟩ := ok_of_spec (decode_spec receiver_represents receiver_upper p)
  rw [run, WP.spec_ok]
  cases r with
  | Ok k =>
    intro protocol a ends
    obtain ⟨hnot, bd, -, hE, hend, hpay, hbase, -, nx, m, b, last, first, way, shown⟩ :=
      decode_shows receiver_represents receiver_upper p run
    rw [ends] at shown
    exact ipsec_named hE hend hpay hbase hnot first way shown
  | Err e =>
    rintro a field rfl
    obtain ⟨hnot, bd, hE, hend, hpay, hbase, nx, m, b, last, first, way, ipsec⟩ :=
      decode_malformed receiver_represents receiver_upper p run
    exact ipsec_named hE hend hpay hbase hnot first way ipsec

end Ipv6DecodeField
