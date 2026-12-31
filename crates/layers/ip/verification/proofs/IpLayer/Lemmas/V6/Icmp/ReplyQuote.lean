import IpLayer.Lemmas.Wire
import IpLayer.Effect.Constants
import IpLayer.Top.HeaderSizes
import Ip.Facts.WireSpec

/-! # Identifying the quoted Echo Reply -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

/-- A qualifying quote reaches ICMPv6 and so is never sent to a transport. -/
theorem reply_protocol {held : Bytes → Bool} {q : Bytes} (is : localEchoReplyQuote6 held q = true) :
    deliveredQuotedProtocol6 q = some 58 := by
  simp only [localEchoReplyQuote6, Bool.and_eq_true, decide_eq_true_eq] at is
  obtain ⟨⟨version, -⟩, kind⟩ := is
  have direct (at_ : Nat) (l : Bytes) : chainUpperAt 58 at_ l = some (58, at_) := by
    rw [chainUpperAt_step]; simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  unfold deliveredQuotedProtocol6
  split at kind <;> simp only [decide_eq_true_eq] at kind
  · rename_i fragment
    obtain ⟨long, -, next, zero, -⟩ := kind
    have fits : 8 ≤ (q.drop 40).length := by simp; omega
    have size : ∀ b, extSize 44 b = 8 := by intro b; simp [extSize, nhFragment]
    rw [ite_eq_right (by omega), fragment, chainUpperAt_step, Ipv6Write.be16_drop, Ipv6Write.byteAt_drop q 40 0, Nat.add_zero, next]
    simp only [nhNoNext, nhFragment, show ¬ (q.drop 40).length < 2 by omega,
      show be16 q (40 + 2) / 8 = 0 from zero, size, fits, direct]
    rfl
  · obtain ⟨long, -, next, -⟩ := kind
    rw [ite_eq_right (by omega), next, direct]; rfl

private theorem pair (q : Slice U8) (i j : Usize) (hi : i.val < q.length) (hj : j.val < q.length) :
    (do let x ← q.index_usize i
        if x = 129#u8 then do let y ← q.index_usize j; ok (decide (y = 0#u8))
        else ok false) = ok (decide (byteAt (wire q.val) i.val = 129 ∧ byteAt (wire q.val) j.val = 0)) := by
  obtain ⟨x, rx, hx⟩ := ok_of_spec (Ipv6Write.idx_spec q i hi)
  obtain ⟨y, ry, hy⟩ := ok_of_spec (Ipv6Write.idx_spec q j hj)
  change x.val = byteAt (wire q.val) i.val at hx
  change y.val = byteAt (wire q.val) j.val at hy
  have eq (a b : U8) : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
  rw [rx, bind_ok, ← hx, ← hy]
  simp only [eq, show (129#u8).val = 129 from rfl, show (0#u8).val = 0 from rfl]
  split <;> simp_all

/-- The native test checks the type and code at the offset of either allowed header. -/
theorem quotes_reply (q : Slice U8) (f : fictionet_proto_ip.ipv6.Fixed)
    (version : v6Version (wire q.val) = 6) (len : f.payload_length.val = v6PayloadLength (wire q.val))
    (next : f.next_header.val = v6NextHeader (wire q.val)) :
    v6.quotes_reply q f = ok (localEchoReplyQuote6 (fun _ => true) (wire q.val)) := by
  have length : (wire q.val).length = q.length := wire_length _
  have eq (a b : U8) : a = b ↔ a.val = b.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have le (i : Usize) : Slice.len q ≥ i ↔ i.val ≤ q.length := Iff.rfl
  have word (i : U16) : f.payload_length ≥ i ↔ i.val ≤ f.payload_length.val := Iff.rfl
  unfold v6.quotes_reply localEchoReplyQuote6
  simp only [version, decide_true, Bool.true_and, IpEffect.v6_ICMP6_eq, IpLayerTop.v6_header_eq,
    le, word, length, ← len, ← next]
  by_cases frag : f.next_header = 44#u8
  · rw [ite_eq_left frag, ite_eq_left (show f.next_header.val = 44 by rw [frag]; rfl)]
    obtain ⟨o, run, spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read q 40#usize)
    rw [run, bind_ok]
    cases o with
    | none =>
      have : q.length < 40 + 8 := spec
      simp [show ¬ 56 ≤ q.length by omega]
    | some a =>
      obtain ⟨-, nh, off, -⟩ := spec
      rw [Ipv6Write.byteAt_drop] at nh
      rw [Ipv6Write.be16_drop] at off
      change a.next_header.val = byteAt (wire q.val) 40 at nh
      change a.offset.val = fragOffset (wire q.val) 40 at off
      have z : a.offset = 0#u16 ↔ fragOffset (wire q.val) 40 = 0 := by rw [← off]; exact ⟨congrArg _, fun h => UScalar.eq_of_val_eq h⟩
      have n : a.next_header = 58#u8 ↔ byteAt (wire q.val) 40 = 58 := by rw [eq, nh]; rfl
      simp only [n, z, show (56#usize).val = 56 from rfl, show (16#u16).val = 16 from rfl]
      by_cases i : 56 ≤ q.length <;> by_cases j : 16 ≤ f.payload_length.val <;>
        by_cases k : byteAt (wire q.val) 40 = 58 <;> by_cases l : fragOffset (wire q.val) 40 = 0 <;>
        simp only [i, j, k, l, ↓reduceIte, true_and, false_and, decide_false]
      exact pair q 48#usize 49#usize (by scalar_tac) (by scalar_tac)
  · have nf : f.next_header.val ≠ 44 := fun e => frag (UScalar.eq_of_val_eq e)
    rw [ite_eq_right frag, ite_eq_right nf]
    have n : f.next_header = 58#u8 ↔ f.next_header.val = 58 := eq _ _
    simp only [n, show (48#usize).val = 48 from rfl, show (8#u16).val = 8 from rfl]
    by_cases i : 48 ≤ q.length <;> by_cases j : 8 ≤ f.payload_length.val <;>
      by_cases k : f.next_header.val = 58 <;>
      simp only [i, j, k, ↓reduceIte, true_and, false_and, decide_false]
    exact pair q 40#usize 41#usize (by scalar_tac) (by scalar_tac)

end IpLayerV6
