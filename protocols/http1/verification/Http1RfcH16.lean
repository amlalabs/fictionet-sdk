import Http1BridgeUriHost
import Http1BridgeH16
import Http1RfcStartWitness

/-! # The IPv6 piece reads one `h16 ":"` (RFC 3986 3.2.2)

`uri::piece` reads one group of an IPv6address (`h16`) and the ":" after it.
From no octets read, on the octets `bytes`: it reads a group and its ":"
cleanly (not done, not refused, no "::", one group) exactly when the octets
it read are an `h16c`, `h16 ":"` (RFC 3986 3.2.2). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

namespace Http1Rfc.H16

/-- `a:` -/
def aColon : Slice U8 := Http1Rfc.Witness.slice [97#u8, 58#u8] (by simp; scalar_tac)

theorem aColon_h16c : h16c ((aColon.val.take 2).map (fun b : U8 => UInt8.ofNat b.val)) := by
  have e : (aColon.val.take 2).map (fun b : U8 => UInt8.ofNat b.val) = [(97 : UInt8), 58] := by
    rw [aColon, Http1Rfc.Witness.slice_val]
    decide
  rw [e]
  exact h16c_of ((h16_iff [(97 : UInt8)]).mpr ⟨by decide, by decide, by decide⟩)

/-- RFC 3986 3.2.2: `uri::piece` from no octets read, on the octets `bytes`,
reads a group and its ":" cleanly exactly when the octets it read are an
`h16c`, and then it reads them, not refused, no "::", one group. -/
theorem piece_h16c (bytes : Slice U8) :
    ∃ r, http1.uri.piece bytes
        ({ «at» := 0#usize, count := 0#usize, compressed := false, «open» := false, done := false, refused := false } : http1.uri.Pieces) = ok r ∧
      ((r.refused = false ∧ r.done = false ∧ r.compressed = false ∧ r.«open» = false ∧
          r.count.val = 1) ↔
        h16c ((bytes.val.take r.«at».val).map (fun b : U8 => UInt8.ofNat b.val))) := by
  obtain ⟨r, hr, hv⟩ := Http1Bridge.piece_spec bytes
    ({ «at» := 0#usize, count := 0#usize, compressed := false, «open» := false, done := false, refused := false } : http1.uri.Pieces) (by decide)
  refine ⟨r, hr, ?_⟩
  have hv' : Http1Bridge.ofPieces r =
      Http1Bridge.pieceM (Http1ChunkLine.specBytes bytes.val) Http1Bridge.pcInit := hv
  have hs : ∀ k : Nat, (Http1ChunkLine.specBytes bytes.val).take k =
      (bytes.val.take k).map (fun b : U8 => UInt8.ofNat b.val) := by
    intro k
    unfold Http1ChunkLine.specBytes
    rw [List.map_take]
    rfl
  have key := Http1Bridge.pcClean_iff (Http1ChunkLine.specBytes bytes.val)
  have e1 := congrArg Http1Bridge.PSt.pos hv'
  have e2 := congrArg Http1Bridge.PSt.count hv'
  have e3 := congrArg Http1Bridge.PSt.compressed hv'
  have e4 := congrArg Http1Bridge.PSt.opn hv'
  have e5 := congrArg Http1Bridge.PSt.done hv'
  have e6 := congrArg Http1Bridge.PSt.refused hv'
  simp only [Http1Bridge.ofPieces] at e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, e6, ← hs]
  exact key

end Http1Rfc.H16
