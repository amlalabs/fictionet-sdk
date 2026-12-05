module

public import JsonProtoSpec.Grammar

/-! The grammar's types with decoded strings, as the interface proofs use them. -/

public section

namespace JsonProtoSpec

abbrev Value := ValueOf (List Char) Decimal
abbrev Token := TokenOf (List Char) Decimal

end JsonProtoSpec
