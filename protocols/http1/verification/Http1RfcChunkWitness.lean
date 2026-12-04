import Http1RfcChunkBytes

/-! # Witnesses and mutants for the chunk-size line theorems

Concrete inputs that meet every hypothesis of the theorems of
`Http1RfcChunkBytes` and `Http1RfcChunkLine`, and, for each, a broken
version of one translated function that makes the statement false. The
acceptance file (`ProtoHttp1Acceptance.lean`) checks them; nothing else imports this
module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.Witness

open Http1ChunkLine (specBytes)

/-- `0` CRLF: the last chunk's size line (RFC 9112 7.1). -/
def zeroLine : List U8 := [48#u8, 13#u8, 10#u8]

/-- `G`: not a hex digit, so no chunk-size line starts with it. -/
def notLine : List U8 := [71#u8]

theorem zeroLine_spec : specBytes zeroLine = [0x30, 0x0D, 0x0A] := rfl

theorem notLine_spec : specBytes notLine = [0x47] := rfl

theorem zeroLine_afeed :
    (Http1ChunkLineFacts.afeed strictChoices Http1ChunkLineFacts.init (specBytes zeroLine)).1 =
      .done 0 := by
  rw [zeroLine_spec]; decide

theorem notLine_afeed :
    (Http1ChunkLineFacts.afeed strictChoices Http1ChunkLineFacts.init (specBytes notLine)).1 =
      .failed := by
  rw [notLine_spec]; decide

theorem strict_mode : (strictChoices.bareCR == .replaceWithSP) = false := by decide

/-- A fresh strict reader. -/
theorem fresh (most : U64) :
    ∃ s, http1.chunk_line.ChunkLine.new most (strictChoices.bareCR == .replaceWithSP) = ok s ∧
      Http1ChunkLine.Rel strictChoices most s Http1ChunkLineFacts.init :=
  Http1ChunkLine.new_spec strictChoices most _ rfl

/-- `0` CRLF read a byte at a time by a fresh strict reader gives the line, of
size zero. -/
theorem zeroLine_read (most : U64) :
    ∃ s, http1.chunk_line.ChunkLine.new most (strictChoices.bareCR == .replaceWithSP) = ok s ∧
    ∃ s1, List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s
        zeroLine = ok s1 ∧
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s1 =
        ok (some (.Ok (.Last (Http1ChunkLine.sizeOf most 0))), { s1 with out := none }) := by
  obtain ⟨s, hs, _⟩ := fresh most
  obtain ⟨s1, h1, hr⟩ := Http1Rfc.fresh_after strictChoices most s hs zeroLine
  rw [zeroLine_afeed] at hr
  refine ⟨s, hs, s1, h1, ?_⟩
  rw [Http1ChunkLine.next_eq, hr.2]

/-- `G` read a byte at a time by a fresh strict reader is refused. -/
theorem notLine_read (most : U64) :
    ∃ s, http1.chunk_line.ChunkLine.new most (strictChoices.bareCR == .replaceWithSP) = ok s ∧
    ∃ s1, List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s
        notLine = ok s1 ∧
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s1 =
        ok (some (.Err .Malformed), { s1 with out := none }) := by
  obtain ⟨s, hs, _⟩ := fresh most
  obtain ⟨s1, h1, hr⟩ := Http1Rfc.fresh_after strictChoices most s hs notLine
  rw [notLine_afeed] at hr
  refine ⟨s, hs, s1, h1, ?_⟩
  rw [Http1ChunkLine.next_eq, hr.2]

/-- `0` CRLF is a chunk-size line of size zero, for a strict recipient. -/
theorem zeroLine_rfc :
    zeroLine.map (fun b : U8 => UInt8.ofNat b.val) = [0x30] ++ CRLF ++ [] ∧ bLF ∉ ([0x30] : Bytes) ∧
      NormCR strictChoices [0x30] [0x30] ∧ ChunkSizeLine BWS [0x30] 0 [] := by
  refine ⟨rfl, by decide, ⟨by decide, rfl⟩, [0x30], [], rfl, ?_, rfl, [], rfl, .nil⟩
  exact (Http1Spec.Ref.repMin_oneOf_iff isHexdig 1 [0x30]).mpr ⟨by decide, by decide⟩

/-- No chunk-size line starts with `G`. -/
theorem notLine_rfc :
    ¬ ∃ raw line rest size exts,
      notLine.map (fun b : U8 => UInt8.ofNat b.val) = raw ++ CRLF ++ rest ∧ bLF ∉ raw ∧
      NormCR strictChoices raw line ∧ ChunkSizeLine BWS line size exts := by
  rintro ⟨raw, line, rest, size, exts, he, _, hc, hz⟩
  have he' : [(0x47 : Http1Spec.Byte)] = raw ++ CRLF ++ rest := he
  have := congrArg List.length he'
  simp [CRLF] at this
  omega

end Http1Rfc.Witness
