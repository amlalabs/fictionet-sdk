import FictionetLayerTcp.Groups.output_Conn_begin_syn
import Library

/-! # `Conn::write`, the one place proofs read it

`write` serializes a built segment into `out`: it checks that `out` has length
`built.header + built.plan.text`, writes either the full header (`begin_syn`
when `needs_full_header` holds) or the fast established header
(`begin_established`), optionally copies payload from the send ring
(`copy_text` when `built.plan.text > 0`), and seals the checksum (`segment::seal`).

`output_write_effect` states all outcomes as `OutputWriteRun`, using `OutputWriteHeader` for the
header branch and `OutputWriteTail` for the shared copy-and-seal tail. This is the
only file that unfolds `output.Conn.write`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Payload length cast to `Usize` for `write`. -/
abbrev writeText (built : output.Built) : Usize :=
  UScalar.cast .Usize built.plan.text

/-- Acknowledgment number chosen for the fast established header path. -/
inductive OutputWriteAck (self : conn.Conn B E) (plan : output.Plan) : U32 → Prop
  /-- The `ACK` flag is set: wire `RCV.NXT`. -/
  | ack {ack : U32}
      (has_ack : (plan.flags &&& arrive.ACK != 0#u8) = true)
      (wire_ok : seq.wire self.incarnation.recv.next = ok ack) :
      OutputWriteAck self plan ack
  /-- The `ACK` flag is clear: zero. -/
  | no_ack
      (no_ack : (plan.flags &&& arrive.ACK != 0#u8) = false) :
      OutputWriteAck self plan 0#u32

/-- `OutputWriteAck` is deterministic. -/
theorem OutputWriteAck.det {self : conn.Conn B E} {plan : output.Plan} {a1 a2 : U32}
    (h1 : OutputWriteAck self plan a1) (h2 : OutputWriteAck self plan a2) : a1 = a2 := by
  match h1, h2 with
  | .ack (wire_ok := hw1) .., .ack (wire_ok := hw2) .. =>
    rw [hw1, Result.ok.injEq] at hw2
    exact hw2
  | .ack (has_ack := hy) .., .no_ack (no_ack := hn)
  | .no_ack (no_ack := hn), .ack (has_ack := hy) .. =>
    rw [hy] at hn
    cases hn
  | .no_ack .., .no_ack .. => rfl

/-- Optional timestamp pair chosen for the fast established header path. -/
inductive OutputWriteTimestamps (self : conn.Conn B E) : Option (U32 × U32) → Prop
  /-- Timestamps are off: `none`. -/
  | off
      (stamps_off : self.incarnation.agreed.stamps = .Off) :
      OutputWriteTimestamps self none
  /-- Timestamps are on: `(tx_tsval, ts_recent)`. -/
  | on {tsval : U32}
      (stamps_on : self.incarnation.agreed.stamps = .On)
      (tsval_ok : conn.Conn.tx_tsval iR iM eR eM self = ok tsval) :
      OutputWriteTimestamps self (some (tsval, self.incarnation.ts_recent))

/-- `OutputWriteTimestamps` is deterministic. -/
theorem OutputWriteTimestamps.det {self : conn.Conn B E} {t1 t2 : Option (U32 × U32)}
    (h1 : OutputWriteTimestamps iR iM eR eM self t1)
    (h2 : OutputWriteTimestamps iR iM eR eM self t2) : t1 = t2 := by
  match h1, h2 with
  | .off .., .off .. => rfl
  | .off (stamps_off := hf) .., .on (stamps_on := hn) ..
  | .on (stamps_on := hn) .., .off (stamps_off := hf) .. =>
    rw [hf] at hn
    cases hn
  | .on (tsval_ok := ht1) .., .on (tsval_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    subst ht2
    rfl

/-- Header serialization step of `write` after `out` has the expected length. -/
inductive OutputWriteHeader (self : conn.Conn B E) (built : output.Built) (out : Slice U8) :
    Option fictionet_codec.checksum.Internet × Slice U8 → Prop
  /-- Full header path (`needs_full_header` holds): `begin_syn`. -/
  | full {hdr hdr1 : Slice U8} {back : Slice U8 → Slice U8}
      {sumOpt : Option fictionet_codec.checksum.Internet}
      (needs_full : output.Conn.needs_full_header iR iM eR eM self built.plan = ok true)
      (slice_hdr : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header } =
        ok (hdr, back))
      (begin_syn_ok : output.Conn.begin_syn iR iM eR eM self built hdr (writeText built) =
        ok (sumOpt, hdr1)) :
      OutputWriteHeader self built out (sumOpt, back hdr1)
  /-- Fast established header path (`needs_full_header` is false): `begin_established`. -/
  | established {ack seqWire : U32} {timestamps : Option (U32 × U32)}
      {hdr hdr1 : Slice U8} {back : Slice U8 → Slice U8}
      {sumOpt : Option fictionet_codec.checksum.Internet}
      (not_full : output.Conn.needs_full_header iR iM eR eM self built.plan = ok false)
      (ack_run : OutputWriteAck self built.plan ack)
      (ts_run : OutputWriteTimestamps iR iM eR eM self timestamps)
      (seq_ok : seq.wire built.plan.seq = ok seqWire)
      (slice_hdr : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header } =
        ok (hdr, back))
      (begin_est_ok : fictionet_proto_tcp.segment.begin_established
        self.incarnation.tx_base_sum self.incarnation.tx_max_len
        self.incarnation.ends.local_port self.incarnation.ends.remote_port
        seqWire ack built.plan.flags built.window timestamps hdr (writeText built) =
        ok (sumOpt, hdr1)) :
      OutputWriteHeader self built out (sumOpt, back hdr1)

/-- `OutputWriteHeader` is deterministic. -/
theorem OutputWriteHeader.det {self : conn.Conn B E} {built : output.Built} {out : Slice U8}
    {r1 r2 : Option fictionet_codec.checksum.Internet × Slice U8}
    (h1 : OutputWriteHeader iR iM eR eM self built out r1)
    (h2 : OutputWriteHeader iR iM eR eM self built out r2) : r1 = r2 := by
  match h1, h2 with
  | .full (slice_hdr := hs1) (begin_syn_ok := hb1) ..,
    .full (slice_hdr := hs2) (begin_syn_ok := hb2) .. =>
    rw [hs1, Result.ok.injEq, Prod.mk.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    rw [hb1, Result.ok.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rfl
  | .full (needs_full := ht) .., .established (not_full := hf) ..
  | .established (not_full := hf) .., .full (needs_full := ht) .. =>
    rw [ht, Result.ok.injEq] at hf
    cases hf
  | .established (ack_run := ha1) (ts_run := hts1) (seq_ok := hsq1)
      (slice_hdr := hs1) (begin_est_ok := hb1) ..,
    .established (ack_run := ha2) (ts_run := hts2) (seq_ok := hsq2)
      (slice_hdr := hs2) (begin_est_ok := hb2) .. =>
    have hack := OutputWriteAck.det ha1 ha2
    have hts := OutputWriteTimestamps.det iR iM eR eM hts1 hts2
    subst hack
    subst hts
    rw [hsq1, Result.ok.injEq] at hsq2
    subst hsq2
    rw [hs1, Result.ok.injEq, Prod.mk.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    rw [hb1, Result.ok.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rfl

/-- Payload copy and checksum seal tail of `write` after header writing returned a sum. -/
inductive OutputWriteTail (self : conn.Conn B E) (built : output.Built) (outMid : Slice U8)
    (sum0 : fictionet_codec.checksum.Internet) : Slice U8 → Prop
  /-- Positive payload length: copy text from the send ring, then seal the header checksum. -/
  | with_text {seqOff : U64} {body body1 hdrSeal hdrSealed : Slice U8}
      {backBody backSeal : Slice U8 → Slice U8}
      {sum1 : fictionet_codec.checksum.Internet}
      (has_text : writeText built > 0#usize)
      (sub_ok : seq.sub0 built.plan.seq self.incarnation.send.una = ok seqOff)
      (slice_body : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) outMid { start := built.header } =
        ok (body, backBody))
      (copy_ok : output.Conn.copy_text iR iM eR eM self sum0 (UScalar.cast .Usize seqOff) body =
        ok (sum1, body1))
      (slice_seal : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) (backBody body1)
        { «end» := built.header } = ok (hdrSeal, backSeal))
      (seal_ok : fictionet_proto_tcp.segment.seal hdrSeal sum1 = ok hdrSealed) :
      OutputWriteTail self built outMid sum0 (backSeal hdrSealed)
  /-- Zero payload length: seal the header checksum directly. -/
  | empty_text {hdrSeal hdrSealed : Slice U8} {backSeal : Slice U8 → Slice U8}
      (zero_text : writeText built = 0#usize)
      (slice_seal : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) outMid { «end» := built.header } =
        ok (hdrSeal, backSeal))
      (seal_ok : fictionet_proto_tcp.segment.seal hdrSeal sum0 = ok hdrSealed) :
      OutputWriteTail self built outMid sum0 (backSeal hdrSealed)

/-- `OutputWriteTail` is deterministic. -/
theorem OutputWriteTail.det {self : conn.Conn B E} {built : output.Built} {outMid : Slice U8}
    {sum0 : fictionet_codec.checksum.Internet} {r1 r2 : Slice U8}
    (h1 : OutputWriteTail iR iM eR eM self built outMid sum0 r1)
    (h2 : OutputWriteTail iR iM eR eM self built outMid sum0 r2) : r1 = r2 := by
  cases h1 with
  | with_text hpos1 hsb1 hbd1 hcp1 hss1 hsl1 =>
    cases h2 with
    | with_text _ hsb2 hbd2 hcp2 hss2 hsl2 =>
      rw [hsb1, Result.ok.injEq] at hsb2
      subst hsb2
      rw [hbd1, Result.ok.injEq, Prod.mk.injEq] at hbd2
      obtain ⟨rfl, rfl⟩ := hbd2
      rw [hcp1, Result.ok.injEq, Prod.mk.injEq] at hcp2
      obtain ⟨rfl, rfl⟩ := hcp2
      rw [hss1, Result.ok.injEq, Prod.mk.injEq] at hss2
      obtain ⟨rfl, rfl⟩ := hss2
      rw [hsl1, Result.ok.injEq] at hsl2
      subst hsl2
      rfl
    | empty_text hz2 _ _ =>
      rw [hz2] at hpos1
      exact absurd hpos1 (Nat.lt_irrefl _)
  | empty_text hz1 hss1 hsl1 =>
    cases h2 with
    | with_text hpos2 _ _ _ _ _ =>
      rw [hz1] at hpos2
      exact absurd hpos2 (Nat.lt_irrefl _)
    | empty_text _ hss2 hsl2 =>
      rw [hss1, Result.ok.injEq, Prod.mk.injEq] at hss2
      obtain ⟨rfl, rfl⟩ := hss2
      rw [hsl1, Result.ok.injEq] at hsl2
      subst hsl2
      rfl

/-- What a run of `output.Conn.write` answers: whether a segment was written,
and the resulting packet slice. -/
inductive OutputWriteRun (self : conn.Conn B E) (built : output.Built) (out : Slice U8) :
    Bool × Slice U8 → Prop
  /-- Output slice length does not match `built.header + built.plan.text`: nothing written. -/
  | bad_length {totalLen : Usize}
      (len_ok : built.header + writeText built = ok totalLen)
      (len_ne : Slice.len out ≠ totalLen) :
      OutputWriteRun self built out (false, out)
  /-- Header builder declined (`none`): partial header writes remain in `out1`, returns `false`. -/
  | header_none {totalLen : Usize} {out1 : Slice U8}
      (len_ok : built.header + writeText built = ok totalLen)
      (len_eq : Slice.len out = totalLen)
      (header_run : OutputWriteHeader iR iM eR eM self built out (none, out1)) :
      OutputWriteRun self built out (false, out1)
  /-- Header built, optional payload copied, and checksum sealed: returns `true`. -/
  | written {totalLen : Usize} {sum0 : fictionet_codec.checksum.Internet}
      {out1 out2 : Slice U8}
      (len_ok : built.header + writeText built = ok totalLen)
      (len_eq : Slice.len out = totalLen)
      (header_run : OutputWriteHeader iR iM eR eM self built out (some sum0, out1))
      (tail_run : OutputWriteTail iR iM eR eM self built out1 sum0 out2) :
      OutputWriteRun self built out (true, out2)

/-- `OutputWriteRun` is deterministic. -/
theorem OutputWriteRun.det {self : conn.Conn B E} {built : output.Built} {out : Slice U8}
    {r1 r2 : Bool × Slice U8}
    (h1 : OutputWriteRun iR iM eR eM self built out r1)
    (h2 : OutputWriteRun iR iM eR eM self built out r2) : r1 = r2 := by
  match h1, h2 with
  | .bad_length .., .bad_length .. => rfl
  | .bad_length (len_ok := hl1) (len_ne := hne) ..,
    .header_none (len_ok := hl2) (len_eq := heq) ..
  | .header_none (len_ok := hl2) (len_eq := heq) ..,
    .bad_length (len_ok := hl1) (len_ne := hne) ..
  | .bad_length (len_ok := hl1) (len_ne := hne) ..,
    .written (len_ok := hl2) (len_eq := heq) ..
  | .written (len_ok := hl2) (len_eq := heq) ..,
    .bad_length (len_ok := hl1) (len_ne := hne) .. =>
    rw [hl1, Result.ok.injEq] at hl2
    subst hl2
    exact absurd heq hne
  | .header_none (header_run := hh1) .., .header_none (header_run := hh2) .. =>
    have hh := OutputWriteHeader.det iR iM eR eM hh1 hh2
    obtain ⟨_, rfl⟩ := Prod.mk.inj hh
    rfl
  | .header_none (header_run := hh1) .., .written (header_run := hh2) ..
  | .written (header_run := hh2) .., .header_none (header_run := hh1) .. =>
    have hh := OutputWriteHeader.det iR iM eR eM hh1 hh2
    cases hh
  | .written (header_run := hh1) (tail_run := ht1) ..,
    .written (header_run := hh2) (tail_run := ht2) .. =>
    have hh := OutputWriteHeader.det iR iM eR eM hh1 hh2
    obtain ⟨hsum, rfl⟩ := Prod.mk.inj hh
    rw [Option.some.injEq] at hsum
    subst hsum
    have ht := OutputWriteTail.det iR iM eR eM ht1 ht2
    subst ht
    rfl

private theorem with_stamps_eq (self : conn.Conn B E) (st : conn.Stamps)
    (h : self.incarnation.agreed.stamps = st) :
    { self with incarnation := { self.incarnation with
        agreed := { self.incarnation.agreed with stamps := st } } } = self := by
  rw [← h]

/-- Shared copy-and-seal tail after header serialization produced a partial sum. -/
private def writeTail (self : conn.Conn B E) (built : output.Built)
    (outMid : Slice U8) (sum0 : fictionet_codec.checksum.Internet) :
    Result (Bool × Slice U8) := do
  let (out1, sum) ←
    if writeText built > 0#usize then do
      let i2 ← seq.sub0 built.plan.seq self.incarnation.send.una
      let offset := UScalar.cast .Usize i2
      let (s3, back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) outMid
          { start := built.header }
      let (s4, s5) ← output.Conn.copy_text iR iM eR eM self sum0 offset s3
      ok (back1 s5, s4)
    else
      ok (outMid, sum0)
  let (s3, back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
      { «end» := built.header }
  let s4 ← fictionet_proto_tcp.segment.seal s3 sum
  ok (true, back1 s4)

/-- Body of `write` after the output slice length check succeeds. -/
private def writeBody (self : conn.Conn B E) (built : output.Built) (out : Slice U8) :
    Result (Bool × Slice U8) := do
  let b ← output.Conn.needs_full_header iR iM eR eM self built.plan
  if b then
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header }
    let (o, s1) ← output.Conn.begin_syn iR iM eR eM self built s (writeText built)
    match o with
    | none => ok (false, index_mut_back s1)
    | some s2 => writeTail iR iM eR eM self built (index_mut_back s1) s2
  else
    let (self1, ack) ←
      if (built.plan.flags &&& arrive.ACK) != 0#u8 then do
        let ack1 ← seq.wire self.incarnation.recv.next
        ok (self, ack1)
      else ok (self, 0#u32)
    let (s, b1) ←
      match self1.incarnation.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, false)
      | conn.Stamps.On => ok (conn.Stamps.On, true)
    let timestamps ←
      if b1 then do
        let i3 ←
          conn.Conn.tx_tsval iR iM eR eM
            { self1 with incarnation := { self1.incarnation with
                agreed := { self1.incarnation.agreed with stamps := s } } }
        ok (some (i3, self1.incarnation.ts_recent))
      else ok none
    let i3 ← seq.wire built.plan.seq
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header }
    let (o, s2) ←
      fictionet_proto_tcp.segment.begin_established
        self1.incarnation.tx_base_sum self1.incarnation.tx_max_len
        self1.incarnation.ends.local_port self1.incarnation.ends.remote_port
        i3 ack built.plan.flags built.window timestamps s1 (writeText built)
    match o with
    | none => ok (false, index_mut_back s2)
    | some s3 =>
      writeTail iR iM eR eM
        { self1 with incarnation := { self1.incarnation with
            agreed := { self1.incarnation.agreed with stamps := s } } }
        built (index_mut_back s2) s3

private theorem write_body_eq (self : conn.Conn B E) (built : output.Built) (out : Slice U8) :
    output.Conn.write iR iM eR eM self built out =
      (do
        let i1 ← built.header + writeText built
        if Slice.len out != i1 then ok (false, out)
        else writeBody iR iM eR eM self built out) := by
  unfold output.Conn.write writeBody writeTail
  simp only [lift, bind_ok]
  rfl

private theorem writeTail_to_run {self : conn.Conn B E} {built : output.Built}
    {outMid : Slice U8} {sum0 : fictionet_codec.checksum.Internet} {res : Bool × Slice U8}
    (h : writeTail iR iM eR eM self built outMid sum0 = ok res) :
    ∃ outFinal, res = (true, outFinal) ∧
      OutputWriteTail iR iM eR eM self built outMid sum0 outFinal := by
  unfold writeTail at h
  obtain ⟨⟨out1, sum1⟩, hbody, htail⟩ := Library.bind_ok_inv h
  obtain ⟨⟨hdrSeal, backSeal⟩, hslSeal, htail1⟩ := Library.bind_ok_inv htail
  obtain ⟨hdrSealed, hseal, hret⟩ := Library.bind_ok_inv htail1
  have hres := Library.ok_inj hret
  by_cases hpos : writeText built > 0#usize
  · simp only [hpos, ↓reduceIte] at hbody
    obtain ⟨seqOff, hsub, hbody1⟩ := Library.bind_ok_inv hbody
    obtain ⟨⟨body, backBody⟩, hslBody, hbody2⟩ := Library.bind_ok_inv hbody1
    obtain ⟨⟨sum', body1⟩, hcopy, hretBody⟩ := Library.bind_ok_inv hbody2
    obtain ⟨ho, hs⟩ := Library.ok_pair_inj hretBody
    rw [← ho] at hslSeal
    rw [← hs] at hseal
    exact ⟨backSeal hdrSealed, hres.symm,
      .with_text hpos hsub hslBody hcopy hslSeal hseal⟩
  · simp only [hpos, ↓reduceIte] at hbody
    obtain ⟨ho, hs⟩ := Library.ok_pair_inj hbody
    rw [← ho] at hslSeal
    rw [← hs] at hseal
    have hz : writeText built = 0#usize := by
      simp only [gt_iff_lt, UScalar.lt_equiv] at hpos
      have h0 : (0#usize).val = 0 := rfl
      exact UScalar.eq_of_val_eq (by omega)
    exact ⟨backSeal hdrSealed, hres.symm, .empty_text hz hslSeal hseal⟩

private theorem writeTail_of_run {self : conn.Conn B E} {built : output.Built}
    {outMid : Slice U8} {sum0 : fictionet_codec.checksum.Internet} {outFinal : Slice U8}
    (run : OutputWriteTail iR iM eR eM self built outMid sum0 outFinal) :
    writeTail iR iM eR eM self built outMid sum0 = ok (true, outFinal) := by
  unfold writeTail
  cases run with
  | with_text hpos hsub hslBody hcopy hslSeal hseal =>
    simp only [hpos, ↓reduceIte, hsub, bind_ok, hslBody, uncurry_apply_pair, hcopy, hslSeal, hseal]
  | empty_text hz hslSeal hseal =>
    have hno : ¬ (writeText built > 0#usize) := by
      rw [hz]
      exact Nat.lt_irrefl _
    simp only [hno, ↓reduceIte, bind_ok, uncurry_apply_pair, hslSeal, hseal]

private theorem writeBody_to_run {self : conn.Conn B E} {built : output.Built}
    {out : Slice U8} {res : Bool × Slice U8}
    (h : writeBody iR iM eR eM self built out = ok res) :
    ∃ hdrRes, OutputWriteHeader iR iM eR eM self built out hdrRes ∧
      match hdrRes with
      | (none, out1) => res = (false, out1)
      | (some sum0, out1) =>
        ∃ out2, res = (true, out2) ∧ OutputWriteTail iR iM eR eM self built out1 sum0 out2 := by
  unfold writeBody at h
  obtain ⟨full, hfull, h1⟩ := Library.bind_ok_inv h
  cases full with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨⟨hdr, back⟩, hsl, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, hdr1⟩, hbeg, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none =>
      have hres := Library.ok_inj h3
      exact ⟨(none, back hdr1), .full hfull hsl hbeg, hres.symm⟩
    | some sum0 =>
      obtain ⟨out2, hres, htail⟩ := writeTail_to_run iR iM eR eM h3
      exact ⟨(some sum0, back hdr1), .full hfull hsl hbeg, out2, hres, htail⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨⟨self1, ack⟩, hackStep, h2⟩ := Library.bind_ok_inv h1
    have ⟨hself1, ackRun⟩ : self1 = self ∧ OutputWriteAck self built.plan ack := by
      cases hflag : (built.plan.flags &&& arrive.ACK != 0#u8) with
      | true =>
        simp only [hflag, ↓reduceIte] at hackStep
        obtain ⟨ack1, hwire, hok⟩ := Library.bind_ok_inv hackStep
        obtain ⟨hs, ha⟩ := Library.ok_pair_inj hok
        exact ⟨hs.symm, ha ▸ .ack hflag hwire⟩
      | false =>
        simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hackStep
        obtain ⟨hs, ha⟩ := Library.ok_pair_inj hackStep
        exact ⟨hs.symm, ha ▸ .no_ack hflag⟩
    rw [hself1] at h2
    obtain ⟨⟨st, b1⟩, hstStep, h3⟩ := Library.bind_ok_inv h2
    have hts : ∃ timestamps, OutputWriteTimestamps iR iM eR eM self timestamps ∧
        (do
          let i3 ← seq.wire built.plan.seq
          let (s1, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header }
          let (o, s2) ←
            fictionet_proto_tcp.segment.begin_established
              self.incarnation.tx_base_sum self.incarnation.tx_max_len
              self.incarnation.ends.local_port self.incarnation.ends.remote_port
              i3 ack built.plan.flags built.window timestamps s1 (writeText built)
          match o with
          | none => ok (false, index_mut_back s2)
          | some s3 => writeTail iR iM eR eM self built (index_mut_back s2) s3) = ok res := by
      cases hst : self.incarnation.agreed.stamps with
      | Off =>
        rw [hst] at hstStep
        obtain ⟨hs, hb⟩ := Library.ok_pair_inj hstStep
        rw [← hs, ← hb] at h3
        simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at h3
        rw [with_stamps_eq self .Off hst] at h3
        exact ⟨none, .off hst, h3⟩
      | On =>
        rw [hst] at hstStep
        obtain ⟨hs, hb⟩ := Library.ok_pair_inj hstStep
        rw [← hs, ← hb] at h3
        simp only [uncurry_apply_pair, ↓reduceIte] at h3
        rw [with_stamps_eq self .On hst] at h3
        obtain ⟨ts, htsCall, h3'⟩ := Library.bind_ok_inv h3
        obtain ⟨tsval, htsval, htsOk⟩ := Library.bind_ok_inv htsCall
        have htsEq := Library.ok_inj htsOk
        rw [← htsEq] at h3'
        exact ⟨some (tsval, self.incarnation.ts_recent), .on hst htsval, h3'⟩
    obtain ⟨timestamps, tsRun, h4⟩ := hts
    obtain ⟨seqWire, hseq, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨hdr, back⟩, hsl, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨⟨o, hdr1⟩, hbeg, h7⟩ := Library.bind_ok_inv h6
    cases o with
    | none =>
      have hres := Library.ok_inj h7
      exact ⟨(none, back hdr1), .established hfull ackRun tsRun hseq hsl hbeg, hres.symm⟩
    | some sum0 =>
      obtain ⟨out2, hres, htail⟩ := writeTail_to_run iR iM eR eM h7
      exact ⟨(some sum0, back hdr1), .established hfull ackRun tsRun hseq hsl hbeg,
        out2, hres, htail⟩

private theorem writeBody_of_run {self : conn.Conn B E} {built : output.Built}
    {out : Slice U8} {hdrRes : Option fictionet_codec.checksum.Internet × Slice U8}
    {res : Bool × Slice U8}
    (hh : OutputWriteHeader iR iM eR eM self built out hdrRes)
    (ht : match hdrRes with
      | (none, out1) => res = (false, out1)
      | (some sum0, out1) =>
        ∃ out2, res = (true, out2) ∧ OutputWriteTail iR iM eR eM self built out1 sum0 out2) :
    writeBody iR iM eR eM self built out = ok res := by
  unfold writeBody
  match hh with
  | .full (sumOpt := sumOpt) (needs_full := hfull) (slice_hdr := hsl) (begin_syn_ok := hbeg) =>
    rw [hfull, bind_ok]
    simp only [↓reduceIte]
    rw [hsl, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hbeg, bind_ok]
    simp only [uncurry_apply_pair]
    cases sumOpt with
    | none =>
      subst ht
      rfl
    | some sum0 =>
      obtain ⟨out2, rfl, htail⟩ := ht
      exact writeTail_of_run iR iM eR eM htail
  | .established (ack := ack) (timestamps := timestamps) (sumOpt := sumOpt) (not_full := hfull)
      (ack_run := hack) (ts_run := hts) (seq_ok := hseq) (slice_hdr := hsl)
      (begin_est_ok := hbeg) =>
    rw [hfull, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hackEq :
        (if (built.plan.flags &&& arrive.ACK) != 0#u8 then do
          let ack1 ← seq.wire self.incarnation.recv.next
          ok (self, ack1)
        else ok (self, 0#u32)) = ok (self, ack) := by
      cases hack with
      | ack has_ack wire_ok => simp only [has_ack, ↓reduceIte, wire_ok, bind_ok]
      | no_ack no_ack => simp only [no_ack, Bool.false_eq_true, ↓reduceIte]
    rw [hackEq, bind_ok]
    simp only [uncurry_apply_pair]
    have htailStep :
        (do
          let i3 ← seq.wire built.plan.seq
          let (s1, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := built.header }
          let (o, s2) ←
            fictionet_proto_tcp.segment.begin_established
              self.incarnation.tx_base_sum self.incarnation.tx_max_len
              self.incarnation.ends.local_port self.incarnation.ends.remote_port
              i3 ack built.plan.flags built.window timestamps s1 (writeText built)
          match o with
          | none => ok (false, index_mut_back s2)
          | some s3 => writeTail iR iM eR eM self built (index_mut_back s2) s3) = ok res := by
      rw [hseq, bind_ok, hsl, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hbeg, bind_ok]
      simp only [uncurry_apply_pair]
      cases sumOpt with
      | none =>
        subst ht
        rfl
      | some sum0 =>
        obtain ⟨out2, rfl, htail⟩ := ht
        exact writeTail_of_run iR iM eR eM htail
    cases hts with
    | off stamps_off =>
      rw [stamps_off, bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [with_stamps_eq self .Off stamps_off]
      exact htailStep
    | on stamps_on tsval_ok =>
      rw [stamps_on, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [with_stamps_eq self .On stamps_on, tsval_ok, bind_ok, bind_ok]
      exact htailStep

theorem write_to_run {self : conn.Conn B E} {built : output.Built} {out : Slice U8}
    {res : Bool × Slice U8}
    (h : output.Conn.write iR iM eR eM self built out = ok res) :
    OutputWriteRun iR iM eR eM self built out res := by
  rw [write_body_eq] at h
  obtain ⟨totalLen, hlen, h1⟩ := Library.bind_ok_inv h
  by_cases hlenEq : Slice.len out = totalLen
  · have hbf : (Slice.len out != totalLen) = false := by simp [hlenEq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨⟨sumOpt, out1⟩, hh, ht⟩ := writeBody_to_run iR iM eR eM h1
    cases sumOpt with
    | none =>
      subst ht
      exact .header_none hlen hlenEq hh
    | some sum0 =>
      obtain ⟨out2, rfl, htail⟩ := ht
      exact .written hlen hlenEq hh htail
  · have hbt : (Slice.len out != totalLen) = true := by simp [hlenEq]
    simp only [hbt, ↓reduceIte] at h1
    have hres := Library.ok_inj h1
    subst hres
    exact .bad_length hlen hlenEq

theorem write_of_run {self : conn.Conn B E} {built : output.Built} {out : Slice U8}
    {res : Bool × Slice U8}
    (run : OutputWriteRun iR iM eR eM self built out res) :
    output.Conn.write iR iM eR eM self built out = ok res := by
  rw [write_body_eq]
  match run with
  | .bad_length (totalLen := totalLen) (len_ok := hlen) (len_ne := hne) =>
    rw [hlen, bind_ok]
    have hbt : (Slice.len out != totalLen) = true := by simp [hne]
    simp only [hbt, ↓reduceIte]
  | .header_none (totalLen := totalLen) (len_ok := hlen) (len_eq := heq)
      (header_run := hh) =>
    rw [hlen, bind_ok]
    have hbf : (Slice.len out != totalLen) = false := by simp [heq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact writeBody_of_run iR iM eR eM hh rfl
  | .written (totalLen := totalLen) (out2 := out2) (len_ok := hlen) (len_eq := heq)
      (header_run := hh) (tail_run := ht) =>
    rw [hlen, bind_ok]
    have hbf : (Slice.len out != totalLen) = false := by simp [heq]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact writeBody_of_run iR iM eR eM hh ⟨out2, rfl, ht⟩

/-- The effect lemma of `Conn::write`, the only proof that unfolds it. -/
theorem output_write_effect (self : conn.Conn B E) (built : output.Built) (out : Slice U8)
    (res : Bool × Slice U8) :
    output.Conn.write iR iM eR eM self built out = ok res ↔
      OutputWriteRun iR iM eR eM self built out res :=
  ⟨write_to_run iR iM eR eM, write_of_run iR iM eR eM⟩

end TcpEffect
