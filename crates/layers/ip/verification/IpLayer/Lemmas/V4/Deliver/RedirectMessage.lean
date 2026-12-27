import IpLayer.Lemmas.Host.RedirOf
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts

/-! # The ICMPv4 Redirect that brought the Redirect in force: `RedirectFrom`, `BringsRedirect4` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The octets `p` are an ICMPv4 message of the type of a Redirect, or a fragment whose data begin so. -/
def IsRedirect4 (p : List UInt8) : Prop :=
  v4Protocol p = 1 ∧ byteAt p (v4HeaderLen p) = 5

/-- The Redirect in force on `h`, if there is one, is for the destination of the datagram that the ICMPv4
message `message` quotes. -/
def QuotedBy (message : List UInt8) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∀ redirect, redirOf h = some redirect → 28 ≤ message.length ∧ redirect.2.1.val = be32 message 24

/-- The packet `p` carries a valid message of the type of a Redirect, and that one is in force on `h`. -/
structure RedirectFrom (p : List UInt8) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  long : 8 ≤ (payload4 p).length
  checksum : ChecksumVerifies (payload4 p)
  type : byteAt (payload4 p) 0 = 5
  quoted : QuotedBy (payload4 p) h

/-- The packet `p` may have brought the Redirect in force on `h`: it is a fragment, or that Redirect. -/
def BringsRedirect4 (p : List UInt8) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  Whole4 p → v4Protocol p = 1 ∧ RedirectFrom p h

theorem byteAt_payload4 {p : List UInt8} {i : Nat} (inside : i < (payload4 p).length) :
    byteAt (payload4 p) i = byteAt p (v4HeaderLen p + i) := by
  unfold payload4 slice at *
  rw [List.length_take] at inside
  unfold byteAt
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rfl

theorem BringsRedirect4.isRedirect {p : List UInt8} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (brings : BringsRedirect4 p h) (whole : Whole4 p) : IsRedirect4 p := by
  obtain ⟨icmp, from_⟩ := brings whole
  exact ⟨icmp, by rw [← from_.type, byteAt_payload4 (by have := from_.long; omega)]; rfl⟩

/-- A whole packet that brought the Redirect in force quotes a datagram for its destination. -/
theorem BringsRedirect4.quotes {p : List UInt8} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (brings : BringsRedirect4 p h) (whole : Whole4 p) {redirect} (is : redirOf h = some redirect) :
    redirect.2.1.val = be32 p (v4HeaderLen p + 24) := by
  obtain ⟨long, same⟩ := (brings whole).2.quoted redirect is
  rw [same]
  simp only [be32, beNat, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append]
  rw [byteAt_payload4 (by omega), byteAt_payload4 (by omega), byteAt_payload4 (by omega), byteAt_payload4 (by omega)]

/-- The destination that `v4.handle_redirect` reads in a message is that of the datagram it quotes. -/
theorem quoted_destination {message quote : Slice U8} {a b c d : U8} {destination : U32}
    (read : lift (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])) = ok destination)
    (first : quote.index_usize 16#usize = ok a) (second : quote.index_usize 17#usize = ok b)
    (third : quote.index_usize 18#usize = ok c) (fourth : quote.index_usize 19#usize = ok d)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) message
      { start := 8#usize } = ok quote) :
    28 ≤ (wire message.val).length ∧ destination.val = be32 (wire message.val) 24 := by
  have rest : wire quote.val = (wire message.val).drop 8 := by
    obtain ⟨-, whole⟩ | ⟨-, no⟩ := ite_eq_iff.mp (show (if _ then _ else _) = _ from cut)
    · cases Library.ok_inj whole
      simp [Slice.drop, wire_drop]
    · simp at no
  have last : 19 < (wire quote.val).length := by
    unfold Slice.index_usize at fourth
    split at fourth
    · simp at fourth
    · rw [wire_length]; exact (List.getElem?_eq_some_iff.mp ‹_›).1
  refine ⟨by rw [rest, List.length_drop] at last; omega, ?_⟩
  cases Library.ok_inj read
  rw [be32_from_octets _ 16 a b c d (byteAt_wire_index first) (byteAt_wire_index second)
    (byteAt_wire_index third) (byteAt_wire_index fourth), rest]
  simp [be32, beNat, byteAt, ← Nat.add_assoc]

/-- What `v4.taken_ingress` reads is the header of the packet. -/
theorem taken_header {p : Slice U8} {header : fictionet_proto_ip.ipv4.Header}
    (taken : v4.taken_ingress p = ok (some header)) : TakenPost p header := by
  have read := taken_ingress_spec p
  rw [taken, WP.spec_ok] at read
  exact read.1

theorem not_whole_of_fragment {p : Slice U8} {header : fictionet_proto_ip.ipv4.Header} {part : Bool}
    (taken : v4.taken_ingress p = ok (some header)) (ran : v4.is_fragment header = ok part) (yes : part = true) :
    ¬ Whole4 (wire p.val) := by
  rintro ⟨more, offset⟩
  have info := taken_header taken
  rw [← info.more_fragments_eq] at more
  rw [← info.fragment_offset_eq] at offset
  have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq offset
  cases Library.ok_inj ran
  simp [more, zero] at yes

/-- The message that `v4.icmp` cuts out of a packet is its payload. -/
theorem message_payload {p message : Slice U8} {header : fictionet_proto_ip.ipv4.Header}
    (taken : v4.taken_ingress p = ok (some header))
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := header.header_len, «end» := header.total_len } = ok message) :
    wire message.val = payload4 (wire p.val) := by
  have info := taken_header taken
  obtain ⟨-, whole⟩ | ⟨-, no⟩ := ite_eq_iff.mp (show (if _ then _ else _) = _ from cut)
  · cases Library.ok_inj whole
    simp only [payload4, slice, v4HeaderLen, List.slice, Slice.from_val, wire_take, wire_drop, info.header_len_eq,
      info.total_len_eq]
  · simp at no

/-- A message of type 5 that `v4.icmp` checked and whose Redirect is in force. -/
theorem redirect_from {p message : Slice U8} {header : fictionet_proto_ip.ipv4.Header} {sum : U16} {kind : U8}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (taken : v4.taken_ingress p = ok (some header))
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
      { start := header.header_len, «end» := header.total_len } = ok message)
    (summed : fictionet_codec.checksum.internet message = ok sum)
    (valid : ¬ (Slice.len message < 8#usize || sum != 0#u16) = true)
    (read : message.index_usize 0#usize = ok kind) (five : kind = 5#u8) (quoted : QuotedBy (wire message.val) h) :
    RedirectFrom (wire p.val) h := by
  have payload := message_payload taken cut
  obtain ⟨_, ran, zero⟩ := ok_of_spec (IpCodecWire.checksum_verifies message)
  cases Library.ok_inj (ran.symm.trans summed)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at valid
  constructor <;> rw [← payload]
  · rw [wire_length]; have := valid.1; scalar_tac
  · exact zero.mp (by rw [valid.2]; rfl)
  · exact (byteAt_wire_index read).trans (by rw [five]; rfl)
  · exact quoted

end IpLayerTop
