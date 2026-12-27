module

public import FictionetProtoUdp.Groups.udp_HEADER_LEN
public import FictionetProtoUdpPz
import Library
import PzProofs
import all FictionetProtoUdp.Groups.udp_HEADER_LEN
import all FictionetPz.Groups.byteorder_U16_get

/-! # `datagram::read`, the one place proofs read it

`datagram::read` parses the UDP header, reads its length field, rejects slices
shorter than that length, and returns the header together with the datagram
octets and payload slices.

`datagram_read_effect` states all four outcomes as `DatagramReadRun`. This is
the only file that unfolds `datagram.read`. -/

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

/-- What a run of `datagram::read` answers. -/
inductive DatagramReadRun (bytes : Slice U8) :
    core.result.Result datagram.Datagram datagram.Refusal → Prop
  | short
      (parse_short : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Err .Short) :
      DatagramReadRun bytes (.Err .Short)
  | length_err
      (parse_length : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Err .Length) :
      DatagramReadRun bytes (.Err .Length)
  | exceeds {header : udp.Header} {rest : Slice U8}
      (parse_ok : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Ok (header, rest))
      (too_short : Slice.len bytes <
        core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length)) :
      DatagramReadRun bytes (.Err .Exceeds)
  | ok {header : udp.Header} {rest : Slice U8} {out : datagram.Datagram}
      (parse_ok : Pz.parseOf 8#usize udp.Header.ofBytes udp.Header.check udp.Error.Short bytes =
        .Ok (header, rest))
      (fits : ¬ Slice.len bytes <
        core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length))
      (slices : DatagramSlices bytes
        (core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes header.length))
        header out) :
      DatagramReadRun bytes (.Ok out)

private theorem datagram_ext {d1 d2 : datagram.Datagram}
    (hh : d1.header = d2.header) (ho : d1.octets = d2.octets) (hd : d1.data = d2.data) :
    d1 = d2 := by
  cases d1
  cases d2
  simp only at hh ho hd
  subst hh ho hd
  rfl

theorem datagram_read_to_run {bytes : Slice U8}
    {out : core.result.Result datagram.Datagram datagram.Refusal}
    (h : datagram.read bytes = ok out) :
    DatagramReadRun bytes out := by
  unfold datagram.read at h
  rw [udp.Header.parse_eq, bind_ok] at h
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
    {out : core.result.Result datagram.Datagram datagram.Refusal}
    (run : DatagramReadRun bytes out) :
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
    datagram.read bytes = ok out ↔ DatagramReadRun bytes out :=
  ⟨datagram_read_to_run, datagram_read_of_run⟩

end ProtoUdpEffect
