module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.StringChunks

public section

namespace JsonProtoSpec.Runtime

/-- A complete wire lexeme of an independent canonical token. The string
certificate also describes how its closing quote bounds the token in context. -/
inductive CanonicalWord : Token → List Char → Prop where
  | arrayOpen : CanonicalWord .leftBracket ['[']
  | arrayClose : CanonicalWord .rightBracket [']']
  | objectOpen : CanonicalWord .leftBrace ['{']
  | objectClose : CanonicalWord .rightBrace ['}']
  | comma : CanonicalWord .comma [',']
  | colon : CanonicalWord .colon [':']
  | null : CanonicalWord .null ['n', 'u', 'l', 'l']
  | false : CanonicalWord (.boolean false) ['f', 'a', 'l', 's', 'e']
  | true : CanonicalWord (.boolean true) ['t', 'r', 'u', 'e']
  | number (read : canonicalNumber word = some value) : CanonicalWord (.number value) word
  | string (read : ∀ rest fuel, body.length < fuel →
      readStringBody true fuel (body ++ '"' :: rest) = some (value, rest)) :
      CanonicalWord (.string value) ('"' :: body ++ ['"'])

end JsonProtoSpec.Runtime
