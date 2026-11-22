module

public import FictionetProtoJson.Groups.lex_byte

public section

open Aeneas Aeneas.Std fictionet_proto_json

namespace JsonProtoSpec

/-- A successful byte read returns the octet at the requested in-bounds index. -/
theorem lexerByteInBounds (bytes : Slice U8) (position : Usize)
    (h : position.val < bytes.val.length) :
    lex.byte bytes position = .ok (.Ok bytes.val[position.val]) := by
  have hlt : position < Slice.len bytes :=
    (UScalar.lt_equiv _ _).mpr (by simpa [Slice.len_val] using h)
  have hge : ¬ position ≥ Slice.len bytes := (not_le_of_gt hlt)
  simp [lex.byte, hge, Slice.index_usize, List.getElem?_eq_getElem h]

/-- An index outside the source yields the lexer syntax error. -/
theorem lexerByteOutOfBounds (bytes : Slice U8) (position : Usize)
    (h : bytes.val.length ≤ position.val) :
    lex.byte bytes position = .ok (.Err Error.Syntax) := by
  have hge : position ≥ Slice.len bytes :=
    (UScalar.le_equiv _ _).mpr (by simpa [Slice.len_val] using h)
  simp [lex.byte, hge]

end JsonProtoSpec
