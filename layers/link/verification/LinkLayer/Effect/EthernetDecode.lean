import LinkEthRead
import Library

/-! # `ethernet::decode` of an untagged typed frame

The link reads every Ethernet frame through `fictionet_proto_link::ethernet::decode`
(proved against the wire specification in `LinkEthDecode.decode_refines`).
This file states its answer, as a native value, for the one case the fused
stack's unicast IPv4 path reads: a frame of 60 to 1996 octets whose type
field is a type (at least 1536) other than the C-tag type 8100 decodes to
its two addresses, no tag, and the typed payload from octet 14 to its end.

`decode_untagged_typed` states it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link LinkPz

set_option autoImplicit false

namespace LinkEffect

/-- The type field of `sl`, as `decode` reads it. -/
abbrev typeField (sl : Slice U8) : U16 := num16 (LinkEthRead.headerValue sl.val).length_type

/-- The frame `decode` answers for the untagged typed frame `sl`. -/
def untaggedFrame (sl : Slice U8) : ethernet.Frame :=
  { destination := (LinkEthRead.headerValue sl.val).destination,
    source := (LinkEthRead.headerValue sl.val).source,
    tag := none,
    payload := .Typed (typeField sl) ⟨14#usize, Slice.len sl⟩ }

theorem decode_untagged_typed (sl : Slice U8) (long : 60 ≤ sl.val.length) (short : sl.val.length ≤ 1996)
    (typed : 1536 ≤ (typeField sl).val) (untagged : typeField sl ≠ 33024#u16) :
    ethernet.decode sl = ok (.Ok (untaggedFrame sl)) := by
  have hs : ¬ sl.val.length < 60 := by omega
  have hl : ¬ 1996 < sl.val.length := by omega
  have hh := LinkEthRead.header_spec sl (by omega)
  have hp : ethernet.payload (typeField sl) false (Slice.len sl) =
      ok (.Ok (.Typed (typeField sl) ⟨14#usize, Slice.len sl⟩)) := by
    have hns : ¬ Slice.len sl < 60#usize := by scalar_tac
    have h1500 : ¬ typeField sl ≤ 1500#u16 := by scalar_tac
    have h1536 : ¬ typeField sl < 1536#u16 := by scalar_tac
    unfold ethernet.payload
    simp only [hns, ↓reduceIte, Bool.false_eq_true, Std.bind_ok, h1500, h1536]
  simp only [ethernet.decode, show ¬Slice.len sl < 60#usize from hs,
    show ¬Slice.len sl > 1996#usize from hl, ↓reduceIte, hh, Std.bind_ok, Pz.u16_get,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp only [typeField] at untagged hp
  simp only [untagged, ↓reduceIte, hp, Std.bind_ok]
  rfl

end LinkEffect
