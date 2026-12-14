import HttpSemantics.Spec.Fields.Part3

section

namespace HttpSemantics

/- RFC 9112 §7.1.2, verbatim:

   A trailer section allows the sender to include additional fields at
   the end of a chunked message in order to supply metadata that might
   be dynamically generated while the content is sent, such as a message
   integrity check, digital signature, or post-processing status.  The
   proper use and limitations of trailer fields are defined in
   Section 6.5 of [HTTP].

     trailer-section   = *( field-line CRLF )

   A recipient that removes the chunked coding from a message MAY
   selectively retain or discard the received trailer fields.  A
   recipient that retains a received trailer field MUST either store/
   forward the trailer field separately from the received header fields
   or merge the received trailer field into the header section.  A
   recipient MUST NOT merge a received trailer field into the header
   section unless its corresponding header field definition explicitly
   permits and instructs how the trailer field value can be safely
   merged.
-/

/- RFC 9110 §5.1, verbatim:

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/- RFC 9110 §5.3, verbatim:

   This means that, aside from the well-known exception noted below, a
   sender MUST NOT generate multiple field lines with the same name in a
   message (whether in the headers or trailers) or append a field line
   when a field line of the same name already exists in the message,
   unless that field's definition allows multiple field line values to
   be recombined as a comma-separated list (i.e., at least one
   alternative of the field's definition allows a comma-separated list,
   such as an ABNF rule of #(values) defined in Section 5.6.1).
-/

/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/- RFC 9110 §7.6.1, verbatim:

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)
-/

/-- RFC 9110 sections 5.1, 5.3 and 7.6.1: forwarding removes Connection and
every field it names from both sections. Remaining unknown fields are preserved,
unless explicitly blocked or transformed by configuration. These are the carried
fields after removal, before adding this hop's newly generated fields or configured
replacement values; those separately obey the sender's generation obligations.
RFC 9110 section 6.5.1 and RFC 9112 section 7.1.2 permit discarding trailers
independently of headers, unless this recipient advertised their retention. -/
def ForwardFields (listBased configured : Bytes → Bool) (retainTrailers : Bool)
    (headers trailers outHeaders outTrailers : List Field) : Prop :=
  let strip := fun f : Field => sameName f.name (ascii "connection") ||
    (connectionOptions headers).contains (lower f.name) || configured (lower f.name)
  SameFields listBased (headers.filter (fun f => !strip f)) outHeaders ∧
  ∃ retained, retained.Sublist trailers ∧
    (retainTrailers = true → retained = trailers) ∧
    SameFields listBased (retained.filter (fun f => !strip f)) outTrailers
/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.
-/

/-- RFC 9110 section 6.5.1: known framing, routing, authentication, control
and representation fields without a definition permitting trailers. External
metadata cannot redefine these fields to permit late generation or merging. -/
def headerOnly (fname : Bytes) : Bool :=
  ["host", "content-length", "transfer-encoding", "connection", "te", "upgrade", "expect",
    "date", "trailer", "content-type", "authorization", "proxy-authorization"].any
    (fun n => sameName fname (ascii n))
/- RFC 9110 §6.5.1, verbatim:

   Many fields cannot be processed outside the header section because
   their evaluation is necessary prior to receiving the content, such as
   those that describe message framing, routing, authentication, request
   modifiers, response controls, or content format.  A sender MUST NOT
   generate a trailer field unless the sender knows the corresponding
   header field name's definition permits the field to be sent in
   trailers.

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/-- RFC 9110 section 6.5.1: permission comes from the field definition,
not merely from a peer advertising TE: trailers. -/
def SendTrailers (permitted : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ f ∈ fs, headerOnly f.name = false ∧ permitted (lower f.name) = true
/- RFC 9110 §6.5.1, verbatim:

   Trailer fields can be difficult to process by intermediaries that
   forward messages from one protocol version to another.  If the entire
   message can be buffered in transit, some intermediaries could merge
   trailer fields into the header section (as appropriate) before it is
   forwarded.  However, in most cases, the trailers are simply
   discarded.  A recipient MUST NOT merge a trailer field into a header
   section unless the recipient understands the corresponding header
   field definition and that definition explicitly permits and defines
   how trailer field values can be safely merged.
-/

/-- RFC 9110 section 6.5.1: merging needs the field's explicitly defined merge
operation. `none` means no permission. The other trailers stay separate. -/
def MergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes)
    (header trailer : Field) (out : Field) : Prop :=
  headerOnly trailer.name = false ∧
  sameName header.name trailer.name = true ∧ sameName out.name header.name = true ∧
  merge (lower header.name) header.value trailer.value = some out.value

end HttpSemantics

end
