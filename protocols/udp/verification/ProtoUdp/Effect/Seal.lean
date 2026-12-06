module

public import FictionetProtoUdp.Groups.datagram_transmitted
public import ProtoUdp.Effect.Transmitted
public import CodecMeaning.Effect.InternetValue
import Library

/-! # `datagram::seal`, the one place proofs read it

`seal` computes the transmitted checksum field (or zero when omitted), packs
the four 16-bit header fields into a big-endian 64-bit word, and writes those
eight octets into the front of `out`.

`seal_effect` states both checksum modes as `SealRun`, carrying the step count
of the call plus `Internet::value` and `transmitted` on the computed branch.
This is the only file that unfolds `datagram.seal`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The 64-bit big-endian header word packing source, destination, length, and checksum. -/
def sealWord (source destination length field : Std.U16) : U64 :=
  UScalar.ofNatCore
    (((source.val * 65536 + destination.val) * 65536 + length.val) * 65536 + field.val)
    (by
      have hsrc : source.val < 65536 := by scalar_tac
      have hdst : destination.val < 65536 := by scalar_tac
      have hlen : length.val < 65536 := by scalar_tac
      have hfld : field.val < 65536 := by scalar_tac
      change _ < 2 ^ 64
      omega)

/-- The numeric value of `sealWord`. -/
theorem sealWord_val (source destination length field : Std.U16) :
    (sealWord source destination length field).val =
      (((source.val * 65536 + destination.val) * 65536 + length.val) * 65536 + field.val) := by
  simp only [sealWord, UScalar.ofNatCore_val_eq]

/-- Writing the eight header bytes of `word` into the start of `out`. -/
inductive SealWrite (word : U64) (out : Slice U8) : Slice U8 → Prop
  | mk {s s2 out1 : Slice U8} {back : Slice U8 → Slice U8}
      (slice_mut : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := udp.HEADER_LEN } =
        ok (s, back))
      (copy_slice : core.slice.Slice.copy_from_slice core.marker.CopyU8 s
        (Std.Array.to_slice (core.num.U64.to_be_bytes word)) = ok s2)
      (result : out1 = back s2) :
      SealWrite word out out1

/-- What a run of `datagram::seal` answers and the steps it takes. -/
inductive SealRun (source destination length : Std.U16) :
    datagram.Checksum → fictionet_codec.checksum.Internet → Slice U8 → Slice U8 → Nat → Prop
  | computed {sum : fictionet_codec.checksum.Internet} {out out1 : Slice U8}
      {val : Std.U16} {w_val : Nat}
      (value_run : CodecEffect.InternetValueRun sum val w_val)
      (write_header : SealWrite (sealWord source destination length (transmittedValue val)) out out1) :
      SealRun source destination length .Computed sum out out1 (1 + w_val + 1)
  | omitted {sum : fictionet_codec.checksum.Internet} {out out1 : Slice U8}
      (write_header : SealWrite (sealWord source destination length 0#u16) out out1) :
      SealRun source destination length .Omitted sum out out1 1

private theorem seal_write_det {word : U64} {out out1 out2 : Slice U8}
    (r1 : SealWrite word out out1) (r2 : SealWrite word out out2) : out1 = out2 := by
  match r1, r2 with
  | .mk (slice_mut := hm1) (copy_slice := hc1) (result := hr1),
    .mk (slice_mut := hm2) (copy_slice := hc2) (result := hr2) =>
    rw [hm1, Result.ok.injEq, Prod.mk.injEq] at hm2
    obtain ⟨rfl, rfl⟩ := hm2
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    exact hr1.trans hr2.symm

/-- Every run of `datagram::seal` produces the same slice and step count. -/
theorem SealRun.det {source destination length : Std.U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet} {out out1 out2 : Slice U8} {s1 s2 : Nat}
    (r1 : SealRun source destination length checksum sum out out1 s1)
    (r2 : SealRun source destination length checksum sum out out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .computed (value_run := hv1) (write_header := hw1),
    .computed (value_run := hv2) (write_header := hw2) =>
    obtain ⟨rfl, rfl⟩ := CodecEffect.InternetValueRun.det hv1 hv2
    exact ⟨seal_write_det hw1 hw2, rfl⟩
  | .omitted (write_header := hw1), .omitted (write_header := hw2) =>
    exact ⟨seal_write_det hw1 hw2, rfl⟩

/-- Exact step count of `datagram::seal` from its inputs. -/
noncomputable def sealSteps (source destination length : Std.U16) (checksum : datagram.Checksum)
    (sum : fictionet_codec.checksum.Internet) (out : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out1 w, SealRun source destination length checksum sum out out1 w then
    h.choose_spec.choose
  else 0

private theorem seal_pack_bind {α : Type} (source destination length field : Std.U16)
    (k : U64 → Result α) :
    (do
      let i ← lift (core.convert.num.FromU64U16.from source)
      let i1 ← i <<< 48#i32
      let i2 ← lift (core.convert.num.FromU64U16.from destination)
      let i3 ← i2 <<< 32#i32
      let i4 ← i1 + i3
      let i5 ← lift (core.convert.num.FromU64U16.from length)
      let i6 ← i5 <<< 16#i32
      let i7 ← i4 + i6
      let i8 ← lift (core.convert.num.FromU64U16.from field)
      let word ← i7 + i8
      k word) = k (sealWord source destination length field) := by
  have hsrc : source.val < 65536 := by scalar_tac
  have hdst : destination.val < 65536 := by scalar_tac
  have hlen : length.val < 65536 := by scalar_tac
  have hfld : field.val < 65536 := by scalar_tac
  have e64 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hi1s, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := core.convert.num.FromU64U16.from source) (y := 48#i32)
      (by decide) (by decide))
  have hi1v : i1.val = source.val * 281474976710656 := by
    rw [hi1s, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (48#i32).toNat = 48 from rfl, show (2 : Nat) ^ 48 = 281474976710656 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hi1, bind_ok]
  obtain ⟨i3, hi3, hi3s, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := core.convert.num.FromU64U16.from destination) (y := 32#i32)
      (by decide) (by decide))
  have hi3v : i3.val = destination.val * 4294967296 := by
    rw [hi3s, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (32#i32).toNat = 32 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hi3, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
    (U64.add_spec (x := i1) (y := i3) (by scalar_tac))
  rw [hi4, bind_ok]
  obtain ⟨i6, hi6, hi6s, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := core.convert.num.FromU64U16.from length) (y := 16#i32)
      (by decide) (by decide))
  have hi6v : i6.val = length.val * 65536 := by
    rw [hi6s, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (16#i32).toNat = 16 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hi6, bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec
    (U64.add_spec (x := i4) (y := i6) (by scalar_tac))
  rw [hi7, bind_ok]
  have hi8v : (core.convert.num.FromU64U16.from field).val = field.val :=
    core.convert.num.FromU64U16.from_val_eq field
  obtain ⟨word, hword, hwordv⟩ := Library.ok_of_spec
    (U64.add_spec (x := i7) (y := core.convert.num.FromU64U16.from field) (by scalar_tac))
  rw [hword, bind_ok]
  have hweq : word = sealWord source destination length field := by
    apply UScalar.eq_of_val_eq
    rw [sealWord_val]
    omega
  rw [hweq]

theorem seal_to_run {source destination length : Std.U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet} {out out1 : Slice U8}
    (h : datagram.seal source destination length checksum sum out = ok out1) :
    SealRun source destination length checksum sum out out1
      (sealSteps source destination length checksum sum out) := by
  have hrun : ∃ w, SealRun source destination length checksum sum out out1 w := by
    unfold datagram.seal at h
    cases checksum with
    | Computed =>
      dsimp only at h
      obtain ⟨field, hf, hrest⟩ := Library.bind_ok_inv h
      obtain ⟨val, hval, htr⟩ := Library.bind_ok_inv hf
      have hrv := CodecEffect.internet_value_to_run hval
      rw [transmitted_eq, Result.ok.injEq] at htr
      subst htr
      rw [seal_pack_bind] at hrest
      obtain ⟨⟨s, back⟩, hmut, h1⟩ := Library.bind_ok_inv hrest
      simp only [uncurry_apply_pair, lift, bind_ok] at h1
      obtain ⟨s2, hcopy, hret⟩ := Library.bind_ok_inv h1
      have hout := Result.ok.injEq.mp hret
      exact ⟨_, .computed hrv (.mk hmut hcopy hout.symm)⟩
    | Omitted =>
      dsimp only at h
      rw [bind_ok, seal_pack_bind] at h
      obtain ⟨⟨s, back⟩, hmut, h1⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair, lift, bind_ok] at h1
      obtain ⟨s2, hcopy, hret⟩ := Library.bind_ok_inv h1
      have hout := Result.ok.injEq.mp hret
      exact ⟨_, .omitted (.mk hmut hcopy hout.symm)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : sealSteps source destination length checksum sum out = w := by
    unfold sealSteps
    have hex : ∃ o s, SealRun source destination length checksum sum out o s := ⟨out1, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SealRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem seal_of_run {source destination length : Std.U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet} {out out1 : Slice U8} {steps : Nat}
    (run : SealRun source destination length checksum sum out out1 steps) :
    datagram.seal source destination length checksum sum out = ok out1 := by
  unfold datagram.seal
  match run with
  | .computed (value_run := hrv) (write_header := hw) =>
    dsimp only
    rw [CodecEffect.internet_value_of_run hrv, bind_ok, transmitted_eq, bind_ok, seal_pack_bind]
    match hw with
    | .mk (slice_mut := hmut) (copy_slice := hcopy) (result := hres) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      rw [hcopy, bind_ok, hres]
  | .omitted (write_header := hw) =>
    dsimp only
    rw [bind_ok, seal_pack_bind]
    match hw with
    | .mk (slice_mut := hmut) (copy_slice := hcopy) (result := hres) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      rw [hcopy, bind_ok, hres]

/-- `datagram::seal` returns `out1` if and only if a `SealRun` yields `out1`. -/
theorem seal_effect (source destination length : Std.U16) (checksum : datagram.Checksum)
    (sum : fictionet_codec.checksum.Internet) (out out1 : Slice U8) :
    datagram.seal source destination length checksum sum out = ok out1 ↔
      SealRun source destination length checksum sum out out1
        (sealSteps source destination length checksum sum out) :=
  ⟨seal_to_run, seal_of_run⟩

end ProtoUdpEffect
