import IpLayer.Top.FirstFragment

/-! # A fragment that a host sends itself

`loopedFragment` is an IPv4 fragment from 192.0.2.1 to 192.0.2.1: eight octets that belong at offset
8 of a UDP datagram (RFC 791 3.1). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A fragment for this host goes to its reassembly. -/
theorem MiddleFragment.arrive {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {p data : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {start : Usize} (fragment : MiddleFragment p h start data)
    {link : fictionet_interface_packets.LinkCast}
    (ours : v4.Host.addressed4 mem s.host h.source h.destination link = ok .Ours) (now : U64) :
    v4.arrive mem s now link p = v4.fragment mem s now link p := by
  have part : v4.is_fragment h = ok true := by unfold v4.is_fragment; simp [fragment.more]
  unfold v4.arrive
  simp only [fragment.taken, ours, part, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

def loopedFragment : Slice U8 :=
  Slice.from [69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 1#u8, 32#u8, 1#u8, 64#u8, 17#u8, 214#u8, 204#u8,
    192#u8, 0#u8, 2#u8, 1#u8, 192#u8, 0#u8, 2#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)

theorem looped_fragment : ∃ h data, MiddleFragment loopedFragment h 8#usize data ∧ data.length = 8 ∧
    h.source = 3221225985#u32 ∧ h.destination = 3221225985#u32 := by
  have octets : wire loopedFragment.val = [69, 0, 0, 28, 0, 1, 32, 1, 64, 17, 214, 204, 192, 0, 2, 1, 192, 0, 2, 1,
      0, 0, 0, 0, 0, 0, 0, 0] := by
    simp only [loopedFragment, Slice.from]
    decide
  have form : WellFormed4 (wire loopedFragment.val) := by
    rw [octets]
    unfold WellFormed4 ChecksumVerifies
    decide +kernel
  have clean : Clean4 (wire loopedFragment.val) := by
    apply (options_fault_none_iff _).mpr
    rw [octets]
    have header : v4HeaderLen [69, 0, 0, 28, 0, 1, 32, 1, 64, 17, 214, 204, 192, 0, 2, 1, 192, 0, 2, 1,
      0, 0, 0, 0, 0, 0, 0, 0] = 20 := by decide
    simp [header, slice, frameIpv4Options]
  have routes : (options4 (wire loopedFragment.val)).any sourceRoute = false := by
    rw [octets]
    simp [options4, header4, v4Ihl, FictionetSpec.Ip.byteAt, optionList]
  obtain ⟨parsed, read, spec⟩ := Library.ok_of_spec (taken_ingress_spec loopedFragment)
  cases parsed with
  | none => exact (spec ⟨form, clean, routes⟩).elim
  | some h =>
    obtain ⟨post, _⟩ := spec
    have head : h.header_len = 20#usize := UScalar.eq_of_val_eq (post.header_len_eq.trans (by rw [octets]; decide))
    have total : h.total_len = 28#usize := UScalar.eq_of_val_eq (post.total_len_eq.trans (by rw [octets]; decide))
    have place : h.fragment_offset = 1#u16 := UScalar.eq_of_val_eq (post.fragment_offset_eq.trans (by rw [octets]; decide))
    obtain ⟨data, cut, value⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := 20#usize, «end» := 28#usize } loopedFragment
        (by decide) (by simp [loopedFragment, Slice.length]))
    have length : data.length = 8 := by
      have := congrArg List.length value.1
      simpa [loopedFragment, Slice.length, List.slice] using this
    refine ⟨h, data,
      { taken := read, more := ?_, offset := ?_, octets := ?_,
        aligned := by rw [length], carries := by omega, later := by decide },
      length, ?_, ?_⟩
    · exact post.more_fragments_eq.trans (by rw [octets]; decide)
    · rw [place]
      have one : UScalar.cast .Usize (1#u16) = 1#usize := UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac))
      obtain ⟨eight, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 1#usize) (y := 8#usize) (by scalar_tac))
      simp only [lift, Std.bind_ok, one, run]
      exact congrArg ok (UScalar.eq_of_val_eq value)
    · rw [head, total]; exact cut
    · exact UScalar.eq_of_val_eq (post.source_eq.trans (by rw [octets]; decide))
    · exact UScalar.eq_of_val_eq (post.destination_eq.trans (by rw [octets]; decide))

#print axioms looped_fragment
#print axioms MiddleFragment.arrive

end IpLayerTop
