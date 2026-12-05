import UdpDatagram
import Table

/-! # `datagram::write_prefix` always answers

`write_prefix` writes the first IP fragment's part of a UDP datagram: the
header, whose Length and Checksum cover all of `data`, then as much of
`data` as `out` has room for. It answers for every input, so it never
panics: when `data` does not fit a datagram, `out` has no room for the
header, or `out` asks for more data than there is, it writes nothing. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpDatagram

/-- `write_prefix` answers for every input. -/
theorem write_prefix_answers (net : datagram.Addresses) (src dst : Std.U16) (data o : Slice U8) :
    datagram.write_prefix net src dst data o ⦃ _ => True ⦄ := by
  have hmax : datagram.LENGTH_MAX.val = 65535 := by simp [datagram.LENGTH_MAX]
  have hhdr : udp.HEADER_LEN.val = 8 := by simp [udp.HEADER_LEN]
  have hdl : data.length = data.val.length := rfl
  have hol : o.length = o.val.length := rfl
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := datagram.LENGTH_MAX) (y := udp.HEADER_LEN) (by omega))
  unfold datagram.write_prefix
  rw [hi1, bind_ok]
  dsimp only
  split
  · rw [WP.spec_ok]; trivial
  rename_i h1
  have h1' : data.length ≤ 65527 := by rw [hmax, hhdr] at hi1v; scalar_tac
  split
  · rw [WP.spec_ok]; trivial
  rename_i h2
  have h2' : 8 ≤ o.length := by rw [hhdr] at hi1v; scalar_tac
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len o) (y := udp.HEADER_LEN) (by simp only [Slice.len_val]; omega))
  rw [hi4, bind_ok]
  split
  · rw [WP.spec_ok]; trivial
  rename_i h3
  have h3' : o.length - 8 ≤ data.length := by rw [hhdr] at hi4v; scalar_tac
  obtain ⟨len, hlen, hlenv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := udp.HEADER_LEN) (y := Slice.len data)
      (by simp only [Slice.len_val]; scalar_tac))
  rw [hlen, bind_ok]
  obtain ⟨s0, hs0, hs0h⟩ := TableProofs.ok_of_spec (begin_spec net src dst len)
  obtain ⟨⟨n, s1⟩, hs1, -, hs1v⟩ := TableProofs.ok_of_spec (CodecMeaning.run_spec s0 data)
  have hh : CodecMeaning.Holds s1 _ := hs1v ▸ CodecMeaning.holds_foldl data.val s0 _ hs0h
  obtain ⟨o1, ho1, ho1v⟩ := TableProofs.ok_of_spec
    (seal_spec src dst (UScalar.cast .U16 len) .Computed s1 _ (fun _ => hh) o h2')
  have ho1l : o1.length = o.length := by
    have := congrArg List.length ho1v
    simp only [List.length_append, List.length_drop, Wire.beBytes, List.length_cons,
      List.length_nil] at this
    simp only [Slice.length]
    omega
  obtain ⟨pre, hpre, hprev⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len o1) (y := udp.HEADER_LEN) (by simp only [Slice.len_val]; omega))
  obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, -⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := udp.HEADER_LEN } o1
      (by show udp.HEADER_LEN.val ≤ o1.length; omega))
  obtain ⟨dp, hdp, hdpv, hdpl⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := pre } data
      (by show pre.val ≤ data.length; simp only [Slice.len_val] at hprev; omega))
  obtain ⟨cp, hcp, -⟩ := TableProofs.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sm dp
      (by simp only [Slice.len_val] at hprev; dsimp only at hsml hdpl; omega))
  simp [lift, hs0, hs1, ho1, hpre, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hsm,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hdp, hcp]

/-- `write_prefix` answers for every input, so it never panics. -/
theorem write_prefix_total (net : datagram.Addresses) (src dst : Std.U16) (data o : Slice U8) :
    ∃ o', datagram.write_prefix net src dst data o = ok o' := by
  obtain ⟨o', h, -⟩ := TableProofs.ok_of_spec (write_prefix_answers net src dst data o)
  exact ⟨o', h⟩

end UdpDatagram
