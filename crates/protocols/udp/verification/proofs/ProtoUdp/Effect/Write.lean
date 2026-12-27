module

public import FictionetProtoUdp.Groups.datagram_write_header
public import ProtoUdp.Effect.Begin
public import ProtoUdp.Effect.Seal
import Library
import ProtoUdp.Effect.HeaderNew
public import FictionetProtoUdp.Groups.datagram_write
import all FictionetProtoUdp.Groups.datagram_LENGTH_MAX
import all FictionetProtoUdp.Groups.datagram_write
import all FictionetProtoUdp.Groups.datagram_write_header

/-! # `datagram::write`, the one place proofs read it

`write` rejects slices shorter than `HEADER_LEN` or longer than `LENGTH_MAX`,
otherwise seeds the checksum with `begin`, feeds the payload bytes when
`Checksum::Computed`, seals the header with `seal`, and returns `(true, out)`.

`write_effect` states all four outcomes as `WriteRun`, and
`write_header_of_write` what `datagram::write_header` does on the two parts.
This is the only file that unfolds either. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Feeding the payload slice of `octets` into `sum` when computing a checksum. -/
inductive WritePayload (octets : Slice U8) (sum : fictionet_codec.checksum.Internet) :
    fictionet_codec.checksum.Internet → Prop
  | mk {payload : Slice U8} {n : Usize} {sum1 : fictionet_codec.checksum.Internet}
      (payload_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) octets
        { start := udp.HEADER_LEN } = ok payload)
      (run_bytes : fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
        sum payload = ok (n, sum1)) :
      WritePayload octets sum sum1

/-- Sealing after `begin` and optional payload checksum accumulation. -/
inductive WriteBody (addresses : datagram.Addresses) (source destination : Std.U16)
    (octets : Slice U8) : datagram.Checksum → Slice U8 → Prop
  | computed {sum sum1 : fictionet_codec.checksum.Internet} {out1 : Slice U8}
      (begin_run : BeginRun addresses source destination (Slice.len octets) sum)
      (payload_run : WritePayload octets sum sum1)
      (seal_run : SealRun source destination (UScalar.cast .U16 (Slice.len octets))
        .Computed sum1 octets out1) :
      WriteBody addresses source destination octets .Computed out1
  | omitted {sum : fictionet_codec.checksum.Internet} {out1 : Slice U8}
      (begin_run : BeginRun addresses source destination (Slice.len octets) sum)
      (seal_run : SealRun source destination (UScalar.cast .U16 (Slice.len octets))
        .Omitted sum octets out1) :
      WriteBody addresses source destination octets .Omitted out1

/-- What a run of `datagram::write` answers. -/
inductive WriteRun (addresses : datagram.Addresses) (source destination : Std.U16)
    (checksum : datagram.Checksum) (octets : Slice U8) : (Bool × Slice U8) → Prop
  | too_short
      (below_hdr : Slice.len octets < udp.HEADER_LEN) :
      WriteRun addresses source destination checksum octets (false, octets)
  | too_long
      (at_least_hdr : ¬ Slice.len octets < udp.HEADER_LEN)
      (above_max : datagram.LENGTH_MAX < Slice.len octets) :
      WriteRun addresses source destination checksum octets (false, octets)
  | wrote {out1 : Slice U8}
      (at_least_hdr : ¬ Slice.len octets < udp.HEADER_LEN)
      (at_most_max : ¬ datagram.LENGTH_MAX < Slice.len octets)
      (body_run : WriteBody addresses source destination octets checksum out1) :
      WriteRun addresses source destination checksum octets (true, out1)

private structure HeaderWrite (word : U64) (packet out : Slice U8) : Prop where
  run : SealWrite word packet out
  value : out.val = (core.num.U64.to_be_bytes word).val ++ packet.val.drop 8

private theorem header_write {word : U64} {packet : Slice U8}
    (hsize : 8 ≤ packet.length) :
    ∃ out, HeaderWrite word packet out := by
  obtain ⟨⟨header, back⟩, hsplit, hspec⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := udp.HEADER_LEN } packet (by rwa [header_len_eq]))
  have hlen := (id hspec).2.1
  have hback := (id hspec).2.2
  obtain ⟨updated, hcopy, hvalue⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 header
      (Std.Array.to_slice (core.num.U64.to_be_bytes word))
      (by simp [hlen, header_len_eq, Std.Array.to_slice, Slice.length]))
  refine ⟨back updated, { run := .mk hsplit hcopy rfl, value := ?_ }⟩
  rw [hback, hvalue]
  simp only [Std.Array.to_slice, Slice.from_val]
  have hbytes : (core.num.U64.to_be_bytes word).val.length = 8 := by simp
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, hbytes, Nat.zero_add]
  rw [Nat.min_eq_left (show 8 ≤ packet.val.length from hsize),
    List.take_of_length_le (by have := hsize; simp only [Slice.length] at this; omega)]

private theorem header_write_value {word : U64} {packet out : Slice U8}
    (hsize : 8 ≤ packet.length) (run : SealWrite word packet out) :
    out.val = (core.num.U64.to_be_bytes word).val ++ packet.val.drop 8 := by
  obtain ⟨out', spec'⟩ := header_write (word := word) hsize
  have run' := spec'.run
  have hval := spec'.value
  rcases run with ⟨hsplit, hcopy, hresult⟩
  cases run' with
  | mk hsplit' hcopy' hresult' =>
    rw [hsplit] at hsplit'
    cases Library.ok_inj hsplit'
    rw [hcopy] at hcopy'
    cases Library.ok_inj hcopy'
    rwa [hresult, ← hresult']

private structure MovedSeal (source destination length : U16) (checksum : datagram.Checksum)
    (sum : fictionet_codec.checksum.Internet) (before after packet out : Slice U8) where
  run : SealRun source destination length checksum sum packet out
  bytes : List U8
  length_eq : bytes.length = 8
  before_eq : after.val = bytes ++ before.val.drop 8
  after_eq : out.val = bytes ++ packet.val.drop 8

private theorem seal_move {source destination length : U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet} {before after packet : Slice U8}
    (hbefore : 8 ≤ before.length) (hpacket : 8 ≤ packet.length)
    (h : SealRun source destination length checksum sum before after) :
    Nonempty (Σ out, MovedSeal source destination length checksum sum before after packet out) := by
  cases h with
  | computed hvalue hwrite =>
    obtain ⟨out, spec⟩ := header_write hpacket
    exact ⟨⟨out, {
      run := .computed hvalue spec.run
      bytes := _
      length_eq := by simp
      before_eq := header_write_value hbefore hwrite
      after_eq := spec.value }⟩⟩
  | omitted hwrite =>
    obtain ⟨out, spec⟩ := header_write hpacket
    exact ⟨⟨out, {
      run := .omitted spec.run
      bytes := _
      length_eq := by simp
      before_eq := header_write_value hbefore hwrite
      after_eq := spec.value }⟩⟩

private structure SplitPacket (packet : Slice U8) where
  header : Slice U8
  data : Slice U8
  back : Slice U8 × Slice U8 → Slice U8
  call : core.slice.Slice.split_at_mut packet udp.HEADER_LEN = ok ((header, data), back)
  header_len : header.length = 8
  data_len : data.length = packet.length - 8
  header_val : header.val = packet.val.take 8
  data_val : data.val = packet.val.drop 8
  joined : ∀ updated, updated.length = 8 → (back (updated, data)).val = updated.val ++ data.val

private theorem split_packet (packet : Slice U8) (h : ¬ Slice.len packet < udp.HEADER_LEN) :
    Nonempty (SplitPacket packet) := by
  have h8 : udp.HEADER_LEN.val ≤ packet.length := by scalar_tac
  have hex := Library.ok_of_spec (core.slice.Slice.split_at_mut.spec packet udp.HEADER_LEN h8)
  cases hex
  rename_i result facts
  have hsplit := And.left facts
  have hspec := And.right facts
  let header := result.1.1
  let data := result.1.2
  let back := result.2
  rw [header_len_eq] at hspec
  have hspec' := id hspec
  have hdata := And.right hspec'
  have hvalues := And.right hdata
  have htail := And.right hvalues
  exact ⟨{
    header := header
    data := data
    back := back
    call := hsplit
    header_len := hspec'.1
    data_len := hdata.1
    header_val := hvalues.1
    data_val := htail.1
    joined := fun updated hu => (htail.2 updated data hu hdata.1).1 }⟩

private theorem split_payload {packet : Slice U8} (sp : SplitPacket packet) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      packet { start := udp.HEADER_LEN } = ok sp.data := by
  have h8 : udp.HEADER_LEN.val ≤ packet.length := by
    rw [header_len_eq]
    have h : (packet.val.take 8).length = min 8 packet.length := List.length_take
    rw [← sp.header_val] at h
    change sp.header.length = min 8 packet.length at h
    rw [sp.header_len] at h
    exact h.trans_le (Nat.min_le_right _ _)
  obtain ⟨payload, hp, hval, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := udp.HEADER_LEN } packet h8)
  rw [show payload = sp.data by
    apply Slice.ext
    rw [hval, sp.data_val, header_len_eq]
    rfl] at hp
  exact hp

private theorem split_seal_of_run {packet out : Slice U8} (sp : SplitPacket packet)
    (hsize : 8 ≤ packet.length) {source destination length : U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet}
    (run : SealRun source destination length checksum sum packet out) :
    ∃ header, datagram.seal source destination length checksum sum sp.header = ok header ∧
      sp.back (header, sp.data) = out := by
  obtain ⟨moved⟩ := seal_move hsize (Nat.le_of_eq sp.header_len.symm) run
  let updated := moved.1
  let spec := moved.2
  have hempty : sp.header.val.drop 8 = [] := by
    apply List.drop_eq_nil_of_le
    exact Nat.le_of_eq sp.header_len
  have hbytes : updated.val = spec.bytes := by rw [spec.after_eq, hempty, List.append_nil]
  have hlen : updated.length = 8 := by
    change updated.val.length = 8
    rw [hbytes, spec.length_eq]
  refine ⟨updated, seal_of_run spec.run, Slice.ext _ _ ?_⟩
  rw [sp.joined _ hlen, hbytes, sp.data_val, spec.before_eq]

private theorem split_seal_to_run {packet header : Slice U8} (sp : SplitPacket packet)
    (hsize : 8 ≤ packet.length) {source destination length : U16} {checksum : datagram.Checksum}
    {sum : fictionet_codec.checksum.Internet}
    (run : SealRun source destination length checksum sum sp.header header) :
    SealRun source destination length checksum sum packet (sp.back (header, sp.data)) := by
  obtain ⟨moved⟩ := seal_move (Nat.le_of_eq sp.header_len.symm) hsize run
  let spec := moved.2
  have hempty : sp.header.val.drop 8 = [] := by
    apply List.drop_eq_nil_of_le
    exact Nat.le_of_eq sp.header_len
  have hbytes : header.val = spec.bytes := by rw [spec.before_eq, hempty, List.append_nil]
  have hlen : header.length = 8 := by
    change header.val.length = 8
    rw [hbytes, spec.length_eq]
  have hout : sp.back (header, sp.data) = moved.1 := by
    apply Slice.ext
    rw [sp.joined _ hlen, hbytes, sp.data_val, spec.after_eq]
  rw [hout]
  exact spec.run

private theorem split_write_eq {packet : Slice U8} (sp : SplitPacket packet)
    (h : ¬ Slice.len packet < udp.HEADER_LEN)
    (addresses : datagram.Addresses) (source destination : U16) (checksum : datagram.Checksum) :
    datagram.write addresses source destination checksum packet = (do
      if datagram.LENGTH_MAX < Slice.len packet then ok (false, packet)
      else
        let sum ← datagram.begin addresses source destination (Slice.len packet)
        let doChecksum ← match checksum with
          | .Computed => ok true
          | .Omitted => ok false
        let sum1 ← if doChecksum then do
          let (_, updated) ←
            fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum sp.data
          ok updated
        else ok sum
        let header ← datagram.seal source destination (UScalar.cast .U16 (Slice.len packet))
          checksum sum1 sp.header
        ok (true, sp.back (header, sp.data))) := by
  unfold datagram.write datagram.write_header
  simp only [h, ↓reduceIte, sp.call, bind_ok, uncurry_apply_pair]
  have header_len : Slice.len sp.header = udp.HEADER_LEN := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, sp.header_len, header_len_eq]
    rfl
  simp only [header_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hmax : datagram.LENGTH_MAX = 65535#usize := by simp [datagram.LENGTH_MAX]
  obtain ⟨n, hn, hnv, _⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := datagram.LENGTH_MAX) (y := udp.HEADER_LEN)
      (by rw [hmax, header_len_eq]; decide))
  rw [hn, bind_ok]
  have data_len : (Slice.len sp.data).val = packet.length - 8 := by
    rw [Slice.len_val, sp.data_len]
  have h8 : 8 ≤ packet.length := by
    rw [header_len_eq] at h
    scalar_tac
  have hlarge : (Slice.len sp.data > n) ↔ (datagram.LENGTH_MAX < Slice.len packet) := by
    change n.val < (Slice.len sp.data).val ↔ datagram.LENGTH_MAX.val < (Slice.len packet).val
    rw [data_len, Slice.len_val, hmax]
    rw [hmax, header_len_eq] at hnv
    change n.val = 65535 - 8 at hnv
    change n.val < packet.length - 8 ↔ 65535 < packet.length
    omega
  by_cases large : datagram.LENGTH_MAX < Slice.len packet
  · simp only [large, hlarge.mpr large, ↓reduceIte, bind_ok, uncurry_apply_pair]
    apply congrArg (fun octets => ok (false, octets))
    apply Slice.ext
    rw [sp.joined _ sp.header_len, sp.header_val, sp.data_val, List.take_append_drop]
  · have fits : ¬ Slice.len sp.data > n := fun hl => large (hlarge.mp hl)
    simp only [large, fits, ↓reduceIte]
    obtain ⟨n', hn', hn'v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := udp.HEADER_LEN) (y := Slice.len sp.data) (by
        have hbound := packet.property
        rw [header_len_eq, data_len]
        scalar_tac))
    have htotal : n' = Slice.len packet := by
      apply UScalar.eq_of_val_eq
      rw [hn'v, header_len_eq, data_len, Slice.len_val]
      change 8 + (packet.length - 8) = packet.length
      omega
    rw [hn', bind_ok, htotal]
    simp only [lift, Std.bind_assoc, bind_ok, uncurry_apply_pair]
    rfl


theorem write_to_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {checksum : datagram.Checksum} {octets : Slice U8} {out : Bool × Slice U8}
    (h : datagram.write addresses source destination checksum octets = ok out) :
    WriteRun addresses source destination checksum octets out := by
  by_cases h1 : Slice.len octets < udp.HEADER_LEN
  · simp only [datagram.write, h1, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .too_short h1
  · obtain ⟨sp⟩ := split_packet octets h1
    rw [split_write_eq sp h1] at h
    by_cases h2 : datagram.LENGTH_MAX < Slice.len octets
    · simp only [h2, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .too_long h1 h2
    · have hsize : 8 ≤ octets.length := by
        rw [header_len_eq] at h1
        scalar_tac
      simp only [h2, ↓reduceIte] at h
      obtain ⟨sum, hb, h3⟩ := Library.bind_ok_inv h
      have hrb := begin_to_run hb
      cases checksum with
      | Computed =>
        simp only [bind_ok, ↓reduceIte] at h3
        obtain ⟨sum1, hpay, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨n, sum2⟩, hrb2, hret⟩ := Library.bind_ok_inv hpay
        simp only [uncurry_apply_pair, Result.ok.injEq] at hret
        subst hret
        obtain ⟨hdr, hs, hfinal⟩ := Library.bind_ok_inv h4
        cases Library.ok_inj hfinal
        exact .wrote h1 h2 (.computed hrb (.mk (split_payload sp) hrb2)
          (split_seal_to_run sp hsize (seal_to_run hs)))
      | Omitted =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨hdr, hs, hret⟩ := Library.bind_ok_inv h3
        cases Library.ok_inj hret
        exact .wrote h1 h2 (.omitted hrb (split_seal_to_run sp hsize (seal_to_run hs)))

private theorem write_header_length {addresses : datagram.Addresses} {source destination : U16}
    {checksum : datagram.Checksum} {header data written : Slice U8} {wrote : Bool}
    (eight : header.length = 8)
    (ran : datagram.write_header addresses source destination checksum header data =
      ok (wrote, written)) :
    written.length = 8 := by
  have whole : Slice.len header = udp.HEADER_LEN := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, eight, header_len_eq]
    rfl
  simp only [datagram.write_header, whole, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    at ran
  obtain ⟨most, _, ran⟩ := Library.bind_ok_inv ran
  by_cases large : Slice.len data > most
  · simp only [large, ↓reduceIte] at ran
    cases Library.ok_inj ran
    exact eight
  simp only [large, ↓reduceIte] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, sealed, result⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj result
  obtain ⟨moved⟩ := seal_move (Nat.le_of_eq eight.symm) (Nat.le_of_eq eight.symm)
    (seal_to_run sealed)
  have size := congrArg List.length moved.2.before_eq
  rw [List.length_append, List.length_drop, moved.2.length_eq] at size
  scalar_tac

/-- `write_header` on a header and its data does what `write` does on the two
as one slice. -/
theorem write_header_of_write {addresses : datagram.Addresses} {source destination : U16}
    {checksum : datagram.Checksum} {header data octets : Slice U8} {out : Bool × Slice U8}
    (eight : header.length = 8) (joined : octets.val = header.val ++ data.val)
    (h : datagram.write addresses source destination checksum octets = ok out) :
    ∃ written, datagram.write_header addresses source destination checksum header data =
        ok (out.1, written) ∧ written.length = 8 ∧ out.2.val = written.val ++ data.val := by
  have long : ¬ Slice.len octets < udp.HEADER_LEN := by
    have size := congrArg List.length joined
    rw [List.length_append] at size
    rw [header_len_eq]
    scalar_tac
  obtain ⟨sp⟩ := split_packet octets long
  have same : sp.header = header := Slice.ext _ _ (by
    rw [sp.header_val, joined]
    exact List.take_left' eight)
  have rest : sp.data = data := Slice.ext _ _ (by
    rw [sp.data_val, joined]
    exact List.drop_left' eight)
  simp only [datagram.write, long, ↓reduceIte, sp.call, bind_ok, uncurry_apply_pair] at h
  obtain ⟨⟨wrote, written⟩, ran, result⟩ := Library.bind_ok_inv h
  cases Library.ok_inj result
  rw [same, rest] at ran
  have size := write_header_length eight ran
  exact ⟨written, ran, size, by rw [sp.joined _ size, rest]⟩

private theorem split_payload_eval {octets : Slice U8} (sp : SplitPacket octets)
    {sum sum1 : fictionet_codec.checksum.Internet} (h : WritePayload octets sum sum1) :
    (do
      let (_, sum2) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum sp.data
      ok sum2) = ok sum1 := by
  match h with
  | .mk (payload_slice := hps) (run_bytes := hrb) =>
    rw [split_payload sp] at hps
    cases Library.ok_inj hps
    rw [hrb, bind_ok]
    rfl

theorem write_of_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {checksum : datagram.Checksum} {octets : Slice U8} {out : Bool × Slice U8}
    (run : WriteRun addresses source destination checksum octets out) :
    datagram.write addresses source destination checksum octets = ok out := by
  match run with
  | .too_short (below_hdr := h1) =>
    simp only [datagram.write, h1, ↓reduceIte]
  | .too_long (at_least_hdr := h1) (above_max := h2) =>
    obtain ⟨sp⟩ := split_packet octets h1
    rw [split_write_eq sp h1]
    simp only [h2, ↓reduceIte]
  | .wrote (at_least_hdr := h1) (at_most_max := h2) (body_run := hbody) =>
    obtain ⟨sp⟩ := split_packet octets h1
    rw [split_write_eq sp h1]
    simp only [h2, ↓reduceIte]
    have hsize : 8 ≤ octets.length := by
      rw [header_len_eq] at h1
      scalar_tac
    match hbody with
    | .computed (begin_run := hrb) (payload_run := hp) (seal_run := hrs) =>
      rw [begin_of_run hrb, bind_ok]
      simp only [bind_ok, ↓reduceIte]
      rw [split_payload_eval sp hp, bind_ok]
      obtain ⟨header, hh, hout⟩ := split_seal_of_run sp hsize hrs
      rw [hh, bind_ok, hout]
    | .omitted (begin_run := hrb) (seal_run := hrs) =>
      rw [begin_of_run hrb, bind_ok]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨header, hh, hout⟩ := split_seal_of_run sp hsize hrs
      rw [hh, bind_ok, hout]

/-- `datagram::write` returns `out` if and only if a `WriteRun` yields `out`. -/
theorem write_effect (addresses : datagram.Addresses) (source destination : Std.U16)
    (checksum : datagram.Checksum) (octets : Slice U8) (out : Bool × Slice U8) :
    datagram.write addresses source destination checksum octets = ok out ↔
      WriteRun addresses source destination checksum octets out :=
  ⟨write_to_run, write_of_run⟩

theorem length_max_eq : datagram.LENGTH_MAX = 65535#usize := by simp [datagram.LENGTH_MAX]

end ProtoUdpEffect
