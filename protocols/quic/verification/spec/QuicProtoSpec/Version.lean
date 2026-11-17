namespace QuicSpec

inductive Version | v1 | v2
  deriving DecidableEq, Repr

/-- RFC 9000 section 15 and RFC 9369 section 3.1: wire version identifiers. -/
def Version.wire : Version → Nat
  | .v1 => 0x00000001
  | .v2 => 0x6b3343cf

def Version.ofWire? (n : Nat) : Option Version :=
  if n = 0x00000001 then some .v1 else if n = 0x6b3343cf then some .v2 else none

@[simp] theorem Version.ofWire?_v1 : Version.ofWire? 1 = some .v1 := rfl
@[simp] theorem Version.ofWire?_v2 : Version.ofWire? 0x6b3343cf = some .v2 := rfl

end QuicSpec
