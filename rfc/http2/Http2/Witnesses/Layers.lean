import Http2.Spec.Messages
import Http2.Witnesses.Fixtures

section

namespace Http2.Messages
open Http2.Layers (Bytes Field ascii values one lower connectionSpecific)
/-! ## Examples -/

/-- §8.2.1: an uppercase name, a colon inside a name, and a CR in a value
fail the minimal validation; a pseudo-header name passes it. -/
example : fieldMinimalOk ⟨ascii "Host", ascii "a"⟩ = false ∧
    fieldMinimalOk ⟨ascii "x:y", ascii "a"⟩ = false ∧
    fieldMinimalOk ⟨ascii "x", ascii "a\rb"⟩ = false ∧
    fieldMinimalOk ⟨ascii ":path", ascii "/"⟩ = true := by decide +kernel

/-- §8.3.1, §8.5: a CONNECT request has ":authority" and no ":scheme" or
":path"; a GET request needs all three of ":method", ":scheme", ":path". -/
example : requestControlValid [⟨ascii ":method", ascii "CONNECT"⟩,
      ⟨ascii ":authority", ascii "example.com:443"⟩] = true ∧
    requestControlValid [⟨ascii ":method", ascii "GET"⟩,
      ⟨ascii ":authority", ascii "example.com"⟩] = false := by decide +kernel

/-- §8.3.1, W6 of the audit: Host and ":authority" are compared for CONNECT
too; "Example.COM:443" and "example.com" name the same "https" authority. -/
example : authorityNormal (ascii "https") (ascii "Example.COM:443") =
    authorityNormal (ascii "https") (ascii "example.com") := by decide +kernel

/-- §8.1: a HEADERS with END_STREAM carrying 100 is malformed; trailers
after a final response are not. -/
example :
    responseMalformed (fun _ _ => false) (ascii "GET")
      [.fields [⟨ascii ":status", ascii "100"⟩] true] = true ∧
    responseMalformed (fun _ _ => false) (ascii "GET")
      [.fields [⟨ascii ":status", ascii "200"⟩] false, .data 3 false,
        .fields [⟨ascii "x", ascii "y"⟩] true] = false := by decide +kernel

end Http2.Messages

end
