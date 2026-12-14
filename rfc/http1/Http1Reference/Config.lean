import Http1ProtoSpec
import Http1ProtoSpec.Tail3

/-!
# Strict recipient choices, and limits for the examples

`serverChoices` and `clientChoices` turn down every leniency RFC 9112 offers a
recipient, except the ones the RFC asks for: a server ignores one empty line
before a request-line (RFC 9112 2.2) and a user agent replaces obs-fold with SP
(5.2). `serverLimits`, `chunkedOnly` and `plainDefs` are the limits, the
understood transfer codings and the field definitions the examples of
`Http1Properties` use.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- The strict choices of a server. -/
def serverChoices : Choices :=
  { lfAlone := false, bareCR := .reject, emptyLinesBeforeRequest := 1,
    emptyLinesBeforeResponse := 0, lenientStartLine := false, wsAfterStartLine := .reject,
    obsFold := .reject, nul := .reject, otherCtl := .reject, bothClTe := .reject,
    repeatedCl := .reject, invalidTeUntilClose := false, honorKeepAlive := true,
    maxContent := 1048576 }

/-- The strict choices of a client. -/
def clientChoices : Choices :=
  { serverChoices with emptyLinesBeforeRequest := 0, obsFold := .replaceWithSP }

/-- Field definitions beyond the ones the spec knows: none. -/
def plainDefs : FieldDefs :=
  { listBased := fun _ => false, mergeable := fun _ => false, merge := fun _ _ _ _ => False }

/-- 8000 octets of request-target and of method (RFC 9112 3), 64 KiB of header
section and of trailer section, 8 KiB a field line, 64 KiB of chunk
extensions. -/
def serverLimits : Limits := ⟨8000, 65536, 8000, 65536, 8192, 65536, 16010⟩

/-- The transfer codings a server that decodes only chunked understands
(RFC 9112 6.1: chunked always). -/
def chunkedOnly (tc : TransferCoding) : Bool := isChunked tc && tc.params.isEmpty

/-- A server with no fixed scheme, on a connection that is not secured, with no
default authority (RFC 9112 3.3). -/
def plainConnection : TargetContext :=
  { fixedScheme := none, secured := false, defaultAuthority := none }

end Http1Spec.Ref
