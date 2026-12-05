module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.StringChunks

public section

namespace JsonProtoSpec.Runtime

/-- A complete wire lexeme of an independent general token. The string
certificate also describes how its closing quote bounds the token in context. -/
inductive GeneralWord : Token → List Char → Prop where
  | arrayOpen : GeneralWord .leftBracket ['[']
  | arrayClose : GeneralWord .rightBracket [']']
  | objectOpen : GeneralWord .leftBrace ['{']
  | objectClose : GeneralWord .rightBrace ['}']
  | comma : GeneralWord .comma [',']
  | colon : GeneralWord .colon [':']
  | null : GeneralWord .null ['n', 'u', 'l', 'l']
  | false : GeneralWord (.boolean false) ['f', 'a', 'l', 's', 'e']
  | true : GeneralWord (.boolean true) ['t', 'r', 'u', 'e']
  | number (read : generalNumber word = some value) : GeneralWord (.number value) word
  | string (read : ∀ rest fuel, body.length < fuel →
      readStringBody false fuel (body ++ '"' :: rest) = some (value, rest)) :
      GeneralWord (.string value) ('"' :: body ++ ['"'])

/-- The four JSON whitespace characters permitted between general-mode tokens. -/
@[expose] def GeneralWhitespace (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n'

/-- A general token retains the insignificant whitespace before its word. -/
inductive GeneralLexeme : Token → List Char → Prop where
  | spaced (spacesOnly : ∀ c ∈ spaces, GeneralWhitespace c) (tokenWord : GeneralWord token word) :
      GeneralLexeme token (spaces ++ word)

end JsonProtoSpec.Runtime
