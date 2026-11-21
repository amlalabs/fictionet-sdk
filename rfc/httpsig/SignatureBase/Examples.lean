module

import all SignatureBase
import all StructuredFields

namespace SignatureBase.Examples

deriving instance DecidableEq for Except

/- States no RFC rule: test helper: the octets of an ASCII string. -/
def octets (s : String) : List UInt8 := s.toList.map (fun c => UInt8.ofNat c.toNat)

/- RFC text (verbatim):
RFC 9421 2.5:
     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
-/
def rfcDigest : String :=
  "sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:"

/- RFC text (verbatim):
RFC 9421 2.5:
     In the following non-normative example, the HTTP message being signed
     is the following request:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18

     {"hello": "world"}
-/
def rfcRequest : Context :=
  { target := {
    control := .request { method := "POST", host := some "example.com", path := some "/foo" }
    headers := [("Content-Digest", octets rfcDigest), ("Content-Length", octets "18"),
      ("Content-Type", octets "application/json")] } }

/- RFC text (verbatim):
RFC 9421 2.5:
     The covered components consist of the @method, @authority, and @path
     derived components followed by the Content-Digest, Content-Length,
     and Content-Type HTTP header fields, in order.  The signature
     parameters consist of a creation timestamp of 1618884473 and a key
     identifier of test-key-rsa-pss.  Note that no explicit alg parameter
     is given here, since the verifier is known by the application to use
     the RSA-PSS algorithm based on the identified key.  The signature
     base for this message with these parameters is:
-/
def rfcInput : Input :=
  { components := plainComponents
      ["@method", "@authority", "@path", "content-digest", "content-length", "content-type"]
    metadata := [("created", .integer 1618884473), ("keyid", .string "test-key-rsa-pss".toList)] }

/- RFC text (verbatim):
RFC 9421 2.5:
     NOTE: '\' line wrapping per RFC 8792

     "@method": POST
     "@authority": example.com
     "@path": /foo
     "content-digest": sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX\
       +TaPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     "content-length": 18
     "content-type": application/json
     "@signature-params": ("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"

                 Figure 1: Non-normative Example Signature Base

     Note that the example signature base above does not include the final
     newline that ends the displayed example, nor do other example
     signature bases displayed elsewhere in this specification.
-/
def rfcWire : String :=
  "\"@method\": POST\n\"@authority\": example.com\n\"@path\": /foo\n" ++
  "\"content-digest\": " ++ rfcDigest ++ "\n" ++
  "\"content-length\": 18\n\"content-type\": application/json\n" ++
  "\"@signature-params\": (\"@method\" \"@authority\" \"@path\" \"content-digest\" " ++
  "\"content-length\" \"content-type\");created=1618884473;keyid=\"test-key-rsa-pss\""

example : signatureBase noStructuredFields rfcRequest rfcInput = .ok rfcWire := by cbv

/- States no RFC rule: test value: a request with a Signature-Key field and a trailer. -/
def demoRequest : Context :=
  { target := {
    control := .request {
      method := "POST"
      host := some "Resource.Example"
      port := some "0443"
      scheme := some "HTTPS"
      path := some "/api/documents"
      query := some "tag=x&tag=y&empty="
      queryFormat := .form }
    headers := [("Signature-Key", octets " sig=jwt;jwt=\"placeholder\"\t"),
      ("Content-Digest", octets "sha-256=:AA==:"), ("Content-Type", octets "application/json")]
    trailers := [("Content-Digest", octets "sha-256=:BA==:")] } }

/- States no RFC rule: test value: a resource signature input with content-digest. -/
def digestInput : Input :=
  { components := plainComponents
      ["@method", "@authority", "@path", "signature-key", "content-digest"]
    metadata := [("created", .integer 1730217600)] }

/- States no RFC rule: test value: the signature base digestInput gives for demoRequest. -/
def digestWire (digest : String) : String :=
  "\"@method\": POST\n\"@authority\": resource.example\n\"@path\": /api/documents\n" ++
  "\"signature-key\": sig=jwt;jwt=\"placeholder\"\n\"content-digest\": " ++ digest ++ "\n" ++
  "\"@signature-params\": (\"@method\" \"@authority\" \"@path\" \"signature-key\" " ++
  "\"content-digest\");created=1730217600"

example : signatureBase noStructuredFields demoRequest digestInput = .ok (digestWire "sha-256=:AA==:") := by cbv

example : signatureBase noStructuredFields
    { target := { control := .request {
        method := "GET", host := some "Example.COM", port := some "08443", scheme := some "https" } } }
    { components := plainComponents ["@authority"], metadata := [] } =
    .ok "\"@authority\": example.com:08443\n\"@signature-params\": (\"@authority\")" := by cbv

example : authority { method := "GET", host := some "example.com", port := some "443x" } = none := by cbv

/-- RFC 9421 §2.1 canonicalizes leading and trailing whitespace in a covered field. -/
theorem coveredWhitespace_preservesBase : signatureBase noStructuredFields
    { demoRequest with target := { demoRequest.target with
        headers := demoRequest.target.headers.map fun (name, value) =>
          (name, if name == "Content-Digest" then octets "\tsha-256=:AA==: " else value) } }
    digestInput = signatureBase noStructuredFields demoRequest digestInput := by cbv

example : signatureBase noStructuredFields
    { demoRequest with target := { demoRequest.target with
        headers := demoRequest.target.headers ++ [("Authorization", octets "AAuth session")] } }
    digestInput = .ok (digestWire "sha-256=:AA==:") := by cbv

example : signatureBase noStructuredFields
    { demoRequest with target := { demoRequest.target with
        headers := demoRequest.target.headers.map fun (name, value) =>
          (name, if name == "Content-Digest" then octets "sha-256=:AQ==:" else value) } }
    digestInput = .ok (digestWire "sha-256=:AQ==:") := by cbv

/- States no RFC rule: test value: a response with its related request. -/
def response : Context :=
  { target := { control := .response 200 }, relatedRequest := some demoRequest.target }

example : project noStructuredFields response
    ⟨[⟨"@status", []⟩, ⟨"@method", [.req]⟩, ⟨"content-digest", [.tr, .req]⟩], []⟩ =
    .ok ["200", "POST", "sha-256=:BA==:"] := by cbv

example : derivedValue { control := .response 599 } ⟨"@status", []⟩ = some "599" := by cbv

example : derivedValue { control := .response 600 } ⟨"@status", []⟩ = none := by cbv

example : signatureBase noStructuredFields demoRequest
    ⟨[⟨"content-digest", [.tr, .bs]⟩, ⟨"content-digest", [.bs, .tr]⟩], []⟩ =
    .error .duplicateComponent := by cbv

example : project noStructuredFields demoRequest ⟨[⟨"@query-param", [.name "empty"]⟩], []⟩ =
    .ok [""] := by cbv

example : signatureBase noStructuredFields demoRequest ⟨[⟨"@query-param", [.name "tag"]⟩], []⟩ =
    .error .unavailable := by cbv

/- RFC text (verbatim):
RFC 9421 2.2.8:
     The encoding process allows query parameters that include newlines or
     other problematic characters in their values, or with alternative
     encodings such as using the plus (+) character to represent spaces.
     For the query parameters in this message:

     NOTE: '\' line wrapping per RFC 8792

     GET /parameters?var=this%20is%20a%20big%0Amultiline%20value&\
       bar=with+plus+whitespace&fa%C3%A7ade%22%3A%20=something HTTP/1.1
     Host: www.example.com
     Date: Tue, 20 Apr 2021 02:07:56 GMT

     The resulting values are encoded as follows:

     "@query-param";name="var": this%20is%20a%20big%0Amultiline%20value
     "@query-param";name="bar": with%20plus%20whitespace
     "@query-param";name="fa%C3%A7ade%22%3A%20": something
-/
def formRequest : Request :=
  { method := "GET", queryFormat := .form,
    query := some ("var=this%20is%20a%20big%0Amultiline%20value&" ++
      "bar=with+plus+whitespace&fa%C3%A7ade%22%3A%20=something") }

example : queryValue formRequest ⟨"@query-param", [.name "var"]⟩ =
    some "this%20is%20a%20big%0Amultiline%20value" := by cbv

example : queryValue formRequest ⟨"@query-param", [.name "bar"]⟩ =
    some "with%20plus%20whitespace" := by cbv

example : queryValue formRequest ⟨"@query-param", [.name "fa%C3%A7ade%22%3A%20"]⟩ =
    some "something" := by cbv

example : queryValue formRequest ⟨"@query-param", [.name "missing"]⟩ = none := by cbv

example : queryValue { formRequest with query := some "name=one&na%6De=two" }
    ⟨"@query-param", [.name "name"]⟩ = none := by cbv

example : encodedFormPairs (octets "&&bare&=a=b&plus=%2b+&invalid=%E2%82x%F0&bad=%+&bom=%EF%BB%BF") =
    [("bare", ""), ("", "a%3Db"), ("plus", "%2B%20"), ("invalid", "%EF%BF%BDx%EF%BF%BD"),
      ("bad", "%25%20"), ("bom", "%EF%BB%BF")] := by cbv

/- RFC text (verbatim):
RFC 9421 2.1.2:
     The following are non-normative examples of canonicalized values for
     Dictionary Structured Field members, given the following example
     header field, whose value is known by the application to be a
     Dictionary:

     Example-Dict:  a=1, b=2;x=1;y=2, c=(a   b    c), d

     The following example shows canonicalized values for different
     component identifiers of this field, presented using the signature
     base format discussed in Section 2.5:

     "example-dict";key="a": 1
     "example-dict";key="d": ?1
     "example-dict";key="b": 2;x=1;y=2
     "example-dict";key="c": (a b c)

     Note that the value for key="c" has been reserialized according to
     the strict member_value algorithm, and the value for key="d" has been
     serialized as a Boolean value.
-/
def dictionaryContext : Context :=
  { target := {
    control := .response 200
    headers := [("Example-Dict", octets " a=1,    b=2;x=1;y=2 "),
      ("example-dict", octets " c=(a   b    c), d")] } }

/- States no RFC rule: test value: a Structured Field type table for the example dictionary. -/
def knownDictionary : StructuredFields :=
  structuredFields (fun name => if name == "example-dict" then some .dictionary else none)

example : project knownDictionary dictionaryContext
    ⟨[⟨"example-dict", [.sf]⟩, ⟨"example-dict", [.key "c"]⟩,
      ⟨"example-dict", [.key "d"]⟩], []⟩ =
    .ok ["a=1, b=2;x=1;y=2, c=(a b c), d", "(a b c)", "?1"] := by cbv

/- RFC text (verbatim):
RFC 9421 2.1.3:
     For example, the following field with internal commas prevents the
     distinct field values from being safely combined:

     Example-Header: value, with, lots
     Example-Header: of, commas

     In our example, the same field can be sent with a semantically
     different single value:

     Example-Header: value, with, lots, of, commas

     Both of these versions are treated differently by the application.
     However, if included in the signature base without parameters, the
     component value would be the same in both cases:

     "example-header": value, with, lots, of, commas

     However, if the bs parameter is added, the two separate instances are
     encoded and serialized as follows:

     "example-header";bs: :dmFsdWUsIHdpdGgsIGxvdHM=:, :b2YsIGNvbW1hcw==:

     For the single-instance field above, the encoding with the bs
     parameter is:

     "example-header";bs: :dmFsdWUsIHdpdGgsIGxvdHMsIG9mLCBjb21tYXM=:

     This component value is distinct from the multiple-instance field
     above, preventing a collision that could potentially be exploited.
-/
def binaryContext : Context :=
  { target := {
    control := .response 200
    headers := [("X", [32, 128, 32]), ("x", octets "b, c")] } }

example : project noStructuredFields binaryContext ⟨[⟨"x", [.bs]⟩], []⟩ =
    .ok [":gA==:, :YiwgYw==:"] := by cbv

/-- RFC 9421 §2.1's own example: `X-Obs-Fold-Header: Obsolete CRLF "    line folding."`. -/
example : unfold (octets "Obsolete\r\n    line folding.") = octets "Obsolete line folding." := by
  cbv

/-- The whitespace before CRLF is part of the fold (RFC 9112 §5.2 `OWS CRLF RWS`). -/
example : unfold (octets "a \t\r\n b") = octets "a b" := by cbv

example : unfold (octets "a\r\n \r\n\tb") = octets "a  b" := by cbv

/-- CRLF without following whitespace is not a fold; whitespace not before a
    fold is kept. -/
example : unfold (octets "a \r\nb  c ") = octets "a \r\nb  c " := by cbv

/- RFC text (verbatim):
RFC 9421 2.1:
     The following are non-normative examples of component values for
     header fields, given the following example HTTP message fragment:

     Host: www.example.com
     Date: Tue, 20 Apr 2021 02:07:56 GMT
     X-OWS-Header:   Leading and trailing whitespace.
     X-Obs-Fold-Header: Obsolete
         line folding.
     Cache-Control: max-age=60
     Cache-Control:    must-revalidate
     Example-Dict:  a=1,    b=2;x=1;y=2,   c=(a   b   c)

     The following example shows the component values for these example
     header fields, presented using the signature base format defined in
     Section 2.5:

     "host": www.example.com
     "date": Tue, 20 Apr 2021 02:07:56 GMT
     "x-ows-header": Leading and trailing whitespace.
     "x-obs-fold-header": Obsolete line folding.
     "cache-control": max-age=60, must-revalidate
     "example-dict": a=1,    b=2;x=1;y=2,   c=(a   b   c)
-/
def foldedContext : Context :=
  { target := {
    control := .response 200
    headers := [("Summary", octets " \tTab \r\n \tFolded \t")] } }

example : project noStructuredFields foldedContext
    ⟨[⟨"summary", []⟩, ⟨"summary", [.bs]⟩], []⟩ =
    .ok ["Tab Folded", ":VGFiIEZvbGRlZA==:"] := by cbv

/-- RFC 9421 §4.2: the member's value is a Byte Sequence; parameters on it
    are not an error. -/
example : parseSignatureFields [octets "a=()"] [octets "a=:AQ==:;x=1"] =
    .ok [("a", ⟨[], []⟩, [1])] := by cbv

example : parseSignatureFields [octets "a=()"] [octets "a=\"AQ==\""] =
    .error .malformedField := by cbv

example : parseSignatureFields [octets "a=(\"@method\");created=42, b=()"]
    [octets "b=:AA==:", octets "a=:AQ==:"] =
    .ok [("a", ⟨plainComponents ["@method"], [("created", .integer 42)]⟩, [1]),
      ("b", ⟨[], []⟩, [0])] := by cbv

example : parseSignatureFields [octets "a=(), a=()"] [octets "a=:AQ==:"] =
    .error .duplicateLabel := by cbv

example : parseSignatureFields [octets "a=()"] [octets "b=:AQ==:"] =
    .error .mismatchedLabels := by cbv

theorem signatureFields_combineSection :
    parseSignatureFields [octets "a=()", octets "b=()"] [octets "b=:Ag==:", octets "a=:AQ==:"] =
      .ok [("a", ⟨[], []⟩, [1]), ("b", ⟨[], []⟩, [2])] := by cbv

theorem signatureFields_rejectEmptyOccurrence :
    parseSignatureFields [octets "a=()", octets "", octets "b=()"] [octets "a=:AQ==:, b=:Ag==:"] =
      .error .malformedField := by cbv

theorem signatureFields_combineSplitString :
    parseSignatureFields [octets "a=();nonce=\"foo", octets "bar\""] [octets "a=:AQ==:"] =
      .ok [("a", ⟨[], [("nonce", .string "foo, bar".toList)]⟩, [1])] := by cbv

theorem signatureSections_rejectSplitString :
    parseSignatureSections [octets "a=();nonce=\"foo"] [octets "a=:AQ==:"] [octets "bar\""] [] =
      .error .malformedField := by cbv

theorem signatureSections_pairAcrossSections :
    parseSignatureSections [octets "a=()"] [octets "b=:Ag==:"]
      [octets "b=()"] [octets "a=:AQ==:"] =
      .ok [("a", ⟨[], []⟩, [1]), ("b", ⟨[], []⟩, [2])] := by cbv

theorem signatureSections_rejectRepeatedLabel :
    parseSignatureSections [octets "a=()"] [octets "a=:AQ==:"] [octets "a=()"] [] =
      .error .duplicateLabel := by cbv

example : parseSignatureFields [octets (renderSignatureInput [("sig", digestInput)])]
    [octets (renderSignature [("sig", [0, 1, 2])])] =
    .ok [("sig", digestInput, [0, 1, 2])] := by cbv

end SignatureBase.Examples
