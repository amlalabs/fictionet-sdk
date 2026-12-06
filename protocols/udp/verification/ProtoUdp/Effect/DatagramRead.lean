module

public import FictionetProtoUdp.Groups.udp_HEADER_LEN
public import FictionetProtoUdpPz
import Library
import PzProofs

/-! # `datagram::read`, the one place proofs read it

`datagram::read` parses the UDP header, reads its length field, rejects slices
shorter than that length, and returns the header together with the datagram
octets and payload slices.

`datagram_read_effect` states all four outcomes as `DatagramReadRun`, carrying
the step count of the call plus the helpers each branch runs. This is the only
file that unfolds `datagram.read`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The datagram record built once the length fits in `bytes`. -/
inductive DatagramSlices (bytes : Slice U8) (length : Usize) (header : udp.Header) :
    datagram.Datagram → Prop
  | mk {out : datagram.Datagram}
      (header_eq : out.header = header)
      (octets_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := length } = ok out.octets)
      (data_slice : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := udp.HEADER_LEN, «end» := length } = ok out.data) :
      DatagramSlices bytes length header out

/-- What a run of `datagram::read` answers and the steps it takes. -/
inductive DatagramReadRun (bytes : Slice U8) :
    core.result.Result datagram.Datagram datagram.Refusal → Nat → Prop
  | short
      (parse_short : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Err .Short) :
      DatagramReadRun bytes (.Err .Short) (1 + 1)
  | length_err
      (parse_length : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Err .Length) :
      DatagramReadRun bytes (.Err .Length) (1 + 1)
  | exceeds {header : udp.Header} {rest : Slice U8}
      (parse_ok : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Ok (header, rest))
      (too_short : Slice.len bytes <
        core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length)) :
      DatagramReadRun bytes (.Err .Exceeds) (1 + 1 + 1)
  | ok {header : udp.Header} {rest : Slice U8} {out : datagram.Datagram}
      (parse_ok : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Ok (header, rest))
      (fits : ¬ Slice.len bytes <
        core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length))
      (slices : DatagramSlices bytes
        (core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length))
        header out) :
      DatagramReadRun bytes (.Ok out) (1 + 1 + 1)

/-- Exact step count of `datagram::read` from its input. -/
def datagramReadSteps (bytes : Slice U8) : Nat :=
  match Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes with
  | .Err _ => 2
  | .Ok _ => 3

private theorem datagram_ext {d1 d2 : datagram.Datagram}
    (hh : d1.header = d2.header) (ho : d1.octets = d2.octets) (hd : d1.data = d2.data) :
    d1 = d2 := by
  cases d1
  cases d2
  simp only at hh ho hd
  subst hh ho hd
  rfl

private theorem datagram_slices_det {bytes : Slice U8} {length : Usize} {header : udp.Header}
    {d1 d2 : datagram.Datagram}
    (r1 : DatagramSlices bytes length header d1) (r2 : DatagramSlices bytes length header d2) :
    d1 = d2 := by
  match r1, r2 with
  | .mk (header_eq := hh1) (octets_slice := ho1) (data_slice := hd1),
    .mk (header_eq := hh2) (octets_slice := ho2) (data_slice := hd2) =>
    rw [ho1, Result.ok.injEq] at ho2
    rw [hd1, Result.ok.injEq] at hd2
    exact datagram_ext (hh1.trans hh2.symm) ho2 hd2

/-- Every run of `datagram::read` produces the same value and step count. -/
theorem DatagramReadRun.det {bytes : Slice U8}
    {out1 out2 : core.result.Result datagram.Datagram datagram.Refusal} {s1 s2 : Nat}
    (r1 : DatagramReadRun bytes out1 s1) (r2 : DatagramReadRun bytes out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .short (parse_short := _), .short (parse_short := _) => exact ⟨rfl, rfl⟩
  | .short (parse_short := hp1), .length_err (parse_length := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .short (parse_short := hp1), .exceeds (parse_ok := hp2) .. =>
    rw [hp1] at hp2; cases hp2
  | .short (parse_short := hp1), .ok (parse_ok := hp2) .. =>
    rw [hp1] at hp2; cases hp2
  | .length_err (parse_length := hp1), .short (parse_short := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .length_err (parse_length := _), .length_err (parse_length := _) => exact ⟨rfl, rfl⟩
  | .length_err (parse_length := hp1), .exceeds (parse_ok := hp2) .. =>
    rw [hp1] at hp2; cases hp2
  | .length_err (parse_length := hp1), .ok (parse_ok := hp2) .. =>
    rw [hp1] at hp2; cases hp2
  | .exceeds (parse_ok := hp1) .., .short (parse_short := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .exceeds (parse_ok := hp1) .., .length_err (parse_length := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .exceeds .., .exceeds .. => exact ⟨rfl, rfl⟩
  | .exceeds (parse_ok := hp1) (too_short := hlt1),
    .ok (parse_ok := hp2) (fits := hge2) .. =>
    rw [hp1] at hp2
    cases hp2
    exact absurd hlt1 hge2
  | .ok (parse_ok := hp1) .., .short (parse_short := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .ok (parse_ok := hp1) .., .length_err (parse_length := hp2) =>
    rw [hp1] at hp2; cases hp2
  | .ok (parse_ok := hp1) (fits := hge1) ..,
    .exceeds (parse_ok := hp2) (too_short := hlt2) =>
    rw [hp1] at hp2
    cases hp2
    exact absurd hlt2 hge1
  | .ok (parse_ok := hp1) (slices := hs1) ..,
    .ok (parse_ok := hp2) (slices := hs2) .. =>
    rw [hp1] at hp2
    cases hp2
    rw [datagram_slices_det hs1 hs2]
    exact ⟨rfl, rfl⟩

theorem datagram_read_to_run {bytes : Slice U8}
    {out : core.result.Result datagram.Datagram datagram.Refusal}
    (h : datagram.read bytes = ok out) :
    DatagramReadRun bytes out (datagramReadSteps bytes) := by
  unfold datagram.read at h
  rw [udp.Header.parse_eq, bind_ok] at h
  unfold datagramReadSteps
  cases hparse : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes with
  | Err err =>
    rw [hparse] at h
    cases err with
    | Short =>
      have hout := Result.ok.injEq.mp h
      subst hout
      exact .short hparse
    | Length =>
      have hout := Result.ok.injEq.mp h
      subst hout
      exact .length_err hparse
  | Ok pair =>
    rcases pair with ⟨header, rest⟩
    rw [hparse] at h
    simp only [uncurry_apply_pair, Pz.u16_get, bind_ok, lift] at h
    by_cases hlt : Slice.len bytes <
        core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length)
    · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .exceeds hparse hlt
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨octets, hoct, h1⟩ := Library.bind_ok_inv h
      obtain ⟨data, hdat, hret⟩ := Library.bind_ok_inv h1
      have hout := Result.ok.injEq.mp hret
      subst hout
      exact .ok hparse hlt (.mk rfl hoct hdat)

private theorem datagram_slices_eval {bytes : Slice U8} {length : Usize}
    {header : udp.Header} {out : datagram.Datagram}
    (h : DatagramSlices bytes length header out) :
    (do
      let s ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := length }
      let s1 ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := udp.HEADER_LEN, «end» := length }
      ok (core.result.Result.Ok (datagram.Datagram.mk header s s1) :
        core.result.Result datagram.Datagram datagram.Refusal)) =
      ok (core.result.Result.Ok out :
        core.result.Result datagram.Datagram datagram.Refusal) := by
  match h with
  | .mk (header_eq := hhdr) (octets_slice := hoct) (data_slice := hdat) =>
    rw [hoct, bind_ok, hdat, bind_ok]
    congr 2
    exact datagram_ext hhdr.symm rfl rfl

theorem datagram_read_of_run {bytes : Slice U8}
    {out : core.result.Result datagram.Datagram datagram.Refusal} {steps : Nat}
    (run : DatagramReadRun bytes out steps) :
    datagram.read bytes = ok out := by
  unfold datagram.read
  rw [udp.Header.parse_eq, bind_ok]
  match run with
  | .short (parse_short := hp) =>
    rw [hp]
  | .length_err (parse_length := hp) =>
    rw [hp]
  | .exceeds (parse_ok := hp) (too_short := hlt) =>
    rw [hp]
    simp only [uncurry_apply_pair, Pz.u16_get, bind_ok, lift, hlt, ↓reduceIte]
  | .ok (parse_ok := hp) (fits := hge) (slices := hslices) =>
    rw [hp]
    simp only [uncurry_apply_pair, Pz.u16_get, bind_ok, lift, hge, ↓reduceIte]
    exact datagram_slices_eval hslices

/-- `datagram::read` returns `out` if and only if a `DatagramReadRun` yields `out`. -/
theorem datagram_read_effect (bytes : Slice U8)
    (out : core.result.Result datagram.Datagram datagram.Refusal) :
    datagram.read bytes = ok out ↔ DatagramReadRun bytes out (datagramReadSteps bytes) :=
  ⟨datagram_read_to_run, datagram_read_of_run⟩

end ProtoUdpEffect
