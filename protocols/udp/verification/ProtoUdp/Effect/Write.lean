module

public import FictionetProtoUdp.Groups.datagram_write
public import ProtoUdp.Effect.Begin
public import ProtoUdp.Effect.Seal
import Library

/-! # `datagram::write`, the one place proofs read it

`write` rejects slices shorter than `HEADER_LEN` or longer than `LENGTH_MAX`,
otherwise seeds the checksum with `begin`, feeds the payload bytes when
`Checksum::Computed`, seals the header with `seal`, and returns `(true, out)`.

`write_effect` states all four outcomes as `WriteRun`, carrying the step count
of the call plus the helpers run on that branch. This is the only file that
unfolds `datagram.write`. -/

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
    (octets : Slice U8) : datagram.Checksum → Slice U8 → Nat → Prop
  | computed {sum sum1 : fictionet_codec.checksum.Internet} {out1 : Slice U8} {wb ws : Nat}
      (begin_run : BeginRun addresses source destination (Slice.len octets) sum wb)
      (payload_run : WritePayload octets sum sum1)
      (seal_run : SealRun source destination (UScalar.cast .U16 (Slice.len octets))
        .Computed sum1 octets out1 ws) :
      WriteBody addresses source destination octets .Computed out1 (wb + ws)
  | omitted {sum : fictionet_codec.checksum.Internet} {out1 : Slice U8} {wb ws : Nat}
      (begin_run : BeginRun addresses source destination (Slice.len octets) sum wb)
      (seal_run : SealRun source destination (UScalar.cast .U16 (Slice.len octets))
        .Omitted sum octets out1 ws) :
      WriteBody addresses source destination octets .Omitted out1 (wb + ws)

/-- What a run of `datagram::write` answers and the steps it takes. -/
inductive WriteRun (addresses : datagram.Addresses) (source destination : Std.U16)
    (checksum : datagram.Checksum) (octets : Slice U8) : (Bool × Slice U8) → Nat → Prop
  | too_short
      (below_hdr : Slice.len octets < udp.HEADER_LEN) :
      WriteRun addresses source destination checksum octets (false, octets) 1
  | too_long
      (at_least_hdr : ¬ Slice.len octets < udp.HEADER_LEN)
      (above_max : datagram.LENGTH_MAX < Slice.len octets) :
      WriteRun addresses source destination checksum octets (false, octets) 1
  | wrote {out1 : Slice U8} {w_body : Nat}
      (at_least_hdr : ¬ Slice.len octets < udp.HEADER_LEN)
      (at_most_max : ¬ datagram.LENGTH_MAX < Slice.len octets)
      (body_run : WriteBody addresses source destination octets checksum out1 w_body) :
      WriteRun addresses source destination checksum octets (true, out1) (1 + w_body)

private theorem write_payload_det {octets : Slice U8}
    {sum sum1 sum2 : fictionet_codec.checksum.Internet}
    (r1 : WritePayload octets sum sum1) (r2 : WritePayload octets sum sum2) : sum1 = sum2 := by
  match r1, r2 with
  | .mk (payload_slice := hp1) (run_bytes := hr1),
    .mk (payload_slice := hp2) (run_bytes := hr2) =>
    rw [hp1, Result.ok.injEq] at hp2
    subst hp2
    rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
    exact hr2.2

private theorem write_body_det {addresses : datagram.Addresses} {source destination : Std.U16}
    {octets : Slice U8} {checksum : datagram.Checksum} {o1 o2 : Slice U8} {s1 s2 : Nat}
    (r1 : WriteBody addresses source destination octets checksum o1 s1)
    (r2 : WriteBody addresses source destination octets checksum o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .computed (begin_run := hb1) (payload_run := hp1) (seal_run := hs1),
    .computed (begin_run := hb2) (payload_run := hp2) (seal_run := hs2) =>
    obtain ⟨rfl, rfl⟩ := BeginRun.det hb1 hb2
    have hsum1 := write_payload_det hp1 hp2
    subst hsum1
    obtain ⟨rfl, rfl⟩ := SealRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .omitted (begin_run := hb1) (seal_run := hs1),
    .omitted (begin_run := hb2) (seal_run := hs2) =>
    obtain ⟨rfl, rfl⟩ := BeginRun.det hb1 hb2
    obtain ⟨rfl, rfl⟩ := SealRun.det hs1 hs2
    exact ⟨rfl, rfl⟩

/-- Every run of `datagram::write` produces the same pair and step count. -/
theorem WriteRun.det {addresses : datagram.Addresses} {source destination : Std.U16}
    {checksum : datagram.Checksum} {octets : Slice U8} {out1 out2 : Bool × Slice U8} {s1 s2 : Nat}
    (r1 : WriteRun addresses source destination checksum octets out1 s1)
    (r2 : WriteRun addresses source destination checksum octets out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .too_short (below_hdr := _), .too_short (below_hdr := _) => exact ⟨rfl, rfl⟩
  | .too_short (below_hdr := h1), .too_long (at_least_hdr := h2) .. => exact absurd h1 h2
  | .too_short (below_hdr := h1), .wrote (at_least_hdr := h2) .. => exact absurd h1 h2
  | .too_long (at_least_hdr := h1) .., .too_short (below_hdr := h2) => exact absurd h2 h1
  | .too_long .., .too_long .. => exact ⟨rfl, rfl⟩
  | .too_long (above_max := h1) .., .wrote (at_most_max := h2) .. => exact absurd h1 h2
  | .wrote (at_least_hdr := h1) .., .too_short (below_hdr := h2) => exact absurd h2 h1
  | .wrote (at_most_max := h1) .., .too_long (above_max := h2) .. => exact absurd h2 h1
  | .wrote (body_run := hb1) .., .wrote (body_run := hb2) .. =>
    obtain ⟨rfl, rfl⟩ := write_body_det hb1 hb2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::write` from its inputs. -/
noncomputable def writeSteps (addresses : datagram.Addresses) (source destination : Std.U16)
    (checksum : datagram.Checksum) (octets : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, WriteRun addresses source destination checksum octets out w then
    h.choose_spec.choose
  else 0

theorem write_to_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {checksum : datagram.Checksum} {octets : Slice U8} {out : Bool × Slice U8}
    (h : datagram.write addresses source destination checksum octets = ok out) :
    WriteRun addresses source destination checksum octets out
      (writeSteps addresses source destination checksum octets) := by
  have hrun : ∃ w, WriteRun addresses source destination checksum octets out w := by
    unfold datagram.write at h
    dsimp only at h
    by_cases h1 : Slice.len octets < udp.HEADER_LEN
    · simp only [h1, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact ⟨1, .too_short h1⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : datagram.LENGTH_MAX < Slice.len octets
      · simp only [h2, ↓reduceIte, Result.ok.injEq] at h
        subst h
        exact ⟨1, .too_long h1 h2⟩
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨sum, hb, h3⟩ := Library.bind_ok_inv h
        have hrb := begin_to_run hb
        cases checksum with
        | Computed =>
          simp only [bind_ok, ↓reduceIte] at h3
          obtain ⟨sum1, hpay, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨payload, hps, h5⟩ := Library.bind_ok_inv hpay
          obtain ⟨⟨n, sum2⟩, hrb2, h6⟩ := Library.bind_ok_inv h5
          simp only [uncurry_apply_pair, Result.ok.injEq] at h6
          subst h6
          simp only [lift, bind_ok] at h4
          obtain ⟨out1, hs, hret⟩ := Library.bind_ok_inv h4
          have hrs := seal_to_run hs
          have hout := Result.ok.injEq.mp hret
          subst hout
          exact ⟨_, .wrote h1 h2 (.computed hrb (.mk hps hrb2) hrs)⟩
        | Omitted =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift] at h3
          obtain ⟨out1, hs, hret⟩ := Library.bind_ok_inv h3
          have hrs := seal_to_run hs
          have hout := Result.ok.injEq.mp hret
          subst hout
          exact ⟨_, .wrote h1 h2 (.omitted hrb hrs)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : writeSteps addresses source destination checksum octets = w := by
    unfold writeSteps
    have hex : ∃ o s, WriteRun addresses source destination checksum octets o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (WriteRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem write_payload_eval {octets : Slice U8}
    {sum sum1 : fictionet_codec.checksum.Internet} (h : WritePayload octets sum sum1) :
    (do
      let s ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) octets { start := udp.HEADER_LEN }
      let (_, sum2) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum s
      ok sum2) = ok sum1 := by
  match h with
  | .mk (payload_slice := hps) (run_bytes := hrb) =>
    rw [hps, bind_ok, hrb, bind_ok]
    simp only [uncurry_apply_pair]

theorem write_of_run {addresses : datagram.Addresses} {source destination : Std.U16}
    {checksum : datagram.Checksum} {octets : Slice U8} {out : Bool × Slice U8} {steps : Nat}
    (run : WriteRun addresses source destination checksum octets out steps) :
    datagram.write addresses source destination checksum octets = ok out := by
  unfold datagram.write
  dsimp only
  match run with
  | .too_short (below_hdr := h1) =>
    simp only [h1, ↓reduceIte]
  | .too_long (at_least_hdr := h1) (above_max := h2) =>
    simp only [h1, h2, ↓reduceIte]
  | .wrote (at_least_hdr := h1) (at_most_max := h2) (body_run := hbody) =>
    simp only [h1, h2, ↓reduceIte]
    match hbody with
    | .computed (begin_run := hrb) (payload_run := hp) (seal_run := hrs) =>
      rw [begin_of_run hrb, bind_ok]
      simp only [bind_ok, ↓reduceIte]
      rw [write_payload_eval hp, bind_ok]
      simp only [lift, bind_ok]
      rw [seal_of_run hrs, bind_ok]
    | .omitted (begin_run := hrb) (seal_run := hrs) =>
      rw [begin_of_run hrb, bind_ok]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
      rw [seal_of_run hrs, bind_ok]

/-- `datagram::write` returns `out` if and only if a `WriteRun` yields `out`. -/
theorem write_effect (addresses : datagram.Addresses) (source destination : Std.U16)
    (checksum : datagram.Checksum) (octets : Slice U8) (out : Bool × Slice U8) :
    datagram.write addresses source destination checksum octets = ok out ↔
      WriteRun addresses source destination checksum octets out
        (writeSteps addresses source destination checksum octets) :=
  ⟨write_to_run, write_of_run⟩

theorem length_max_eq : datagram.LENGTH_MAX = 65535#usize := by simp [datagram.LENGTH_MAX]

end ProtoUdpEffect
