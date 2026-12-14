import Http1Reference.Server
import Http1Reference.Server.Theorems
import Http1Reference.StatusLine

/-!
# What follows a response, and faulty framing (RFC 9112 6.1, 6.3, 9.3; RFC 9110 7.8)

`afterMessage` is what follows a response on the connection by its status and
fields: the next response, a tunnel after a 2xx to CONNECT, another protocol
after a 101, or the close. `faultyFramingB` decides RFC 9112 6.1's faulty
framing of a response (HTTP/1.0 with Transfer-Encoding).
-/

namespace Http1Spec.Ref


set_option autoImplicit false

/-- An HTTP/1.0 response with Transfer-Encoding has faulty framing: the
connection is closed after it (RFC 9112 6.1). -/
def faultyFramingB (sl : StatusLine) (fs : List Field) : Bool :=
  sl.version == http10 && decide (countOf fs (str "Transfer-Encoding") > 0)

/-- What follows a response that ended with `rest` after it (RFC 9112 9.3):
the next response when the connection persists, else the client closes. -/
def afterMessage (ch : Choices) (sl : StatusLine) (fs : List Field) (rest : Bytes) : After :=
  if faultyFramingB sl fs then .close
  else if persistsB ch sl.version fs then .next rest
  else .close

end Http1Spec.Ref
