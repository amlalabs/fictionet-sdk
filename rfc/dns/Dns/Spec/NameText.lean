import Dns.Spec.ProtoSpec

/-! # A domain name written as text

One name is given on its own, outside a master file. There is no surrounding
record syntax, comment or directive. In particular `@` stands for itself.
Space, tab, newline, NUL and other control octets, `"`, `(`, `)` and `;` are
ordinary label octets here even when they have a special role in a zone file.
The definitions below start with the octets and give their possible spellings.
-/

set_option autoImplicit false

namespace Dns.NameText

/- RFC text (verbatim):
RFC 1035 5.1:
  \X              where X is any character other than a digit (0-9), is
                  used to quote that character so that its special meaning
                  does not apply.  For example, "\." can be used to place
                  a dot character in a label.

  \DDD            where each D is a digit is the octet corresponding to
                  the decimal number described by DDD.  The resulting
                  octet is assumed to be text and is not checked for
                  special meaning.
-/
/-- The three ways to write a label octet. A decimal spelling always
has three digits. Values above 255 have no octet, so there is no wrap. -/
inductive Octet where
  | literal (value : UInt8)
  | quoted (value : UInt8)
  | decimal (value : UInt8)

def Octet.value : Octet → UInt8
  | .literal x | .quoted x | .decimal x => x

/-- The input alphabet is ASCII. Only an unquoted dot separates labels.
A backslash quotes a non-digit or introduces a decimal spelling. -/
def Octet.allowed : Octet → Bool
  | .literal x => x < 128 && x != 46 && x != 92
  | .quoted x => x < 128 && (x < 48 || 57 < x)
  | .decimal _ => true

def Octet.text : Octet → Bytes
  | .literal x => [x]
  | .quoted x => [92, x]
  | .decimal x => [92, 48 + x / 100, 48 + x / 10 % 10, 48 + x % 10]

/- RFC text (verbatim):
RFC 1035 5.1:
  The labels in the domain name are expressed as character strings and
  separated by dots.  Quoting conventions allow arbitrary characters to be
  stored in domain names.  Domain names that end in a dot are called
  absolute, and are taken as complete.  Domain names which do not end in a
  dot are called relative; the actual domain name is the concatenation of
  the relative part with an origin specified in a $ORIGIN, $INCLUDE, or as
  an argument to the master file loading routine.  A relative name is an
  error when no origin is available.

RFC 2181 11:
  The length of any one label is limited to between 1 and 63 octets.  A full domain
  name is limited to 255 octets (including the separators).  The zero
  length full name is defined as representing the root of the DNS tree,
  and is typically written and displayed as ".".
-/
/-- The origin is the root, so a non-root name may omit its last dot.
The root is `.` alone. Empty input and empty interior labels are excluded. -/
structure Spelling where
  labels : List (List Octet)
  finalDot : Bool

def Spelling.allowed (s : Spelling) : Bool :=
  (!s.labels.isEmpty || s.finalDot) &&
    s.labels.all (fun l => !l.isEmpty && l.all Octet.allowed)

def Spelling.text (s : Spelling) : Bytes :=
  List.intercalate [46] (s.labels.map (List.flatMap Octet.text)) ++
    (if s.finalDot then [46] else [])

def Spelling.name (s : Spelling) : Name :=
  s.labels.map (List.map Octet.value)

/-- Exact spelling, including case. The separate `Name.Valid` limits apply
to the resulting labels and uncompressed name, including the root octet. -/
def Spells (text : Bytes) (n : Name) : Prop :=
  ∃ s : Spelling, s.allowed = true ∧ s.text = text ∧ s.name = n

end Dns.NameText
