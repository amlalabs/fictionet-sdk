# Scope of the message rules

The rules describe Internet mail syntax and MIME. They cover line endings,
fields, addresses, civil time, identity, threading, transfer encoding,
multipart framing, disposition, continuations and international text.
They do not constitute a complete executable ABNF grammar.

## Reading and writing

Keep the original bytes for signatures, forwarding and IMAP sections.
A stored message may use LF. SMTP wire framing always requires CRLF.
A malformed field can start the body. Keep duplicates and unfold only on
request. An outer boundary can end a truncated inner multipart. For a
transfer-encoded message/global, decode the part and parse its result under
the remaining message budget. A borrowed view cannot point into a temporary
decoded buffer.

Default parse limits are 25 MiB of input, 256 KiB of aggregate headers,
8192 bytes per header line, 1024 entities and 24 levels below the root.
Depth is capped at 64 to bound the call stack. Binary bodies have no
physical line limit during stored mail parsing. New mail uses 998 octets
per line and 76 for MIME transfer encodings.

## Mandatory requirements outside the formalization or the writer

- RFC 5322 sections 3.2 through 3.6 and 4 require valid field syntax and
  interpretation of obsolete syntax. The rules parameterize lexical
  classes. The reader handles obsolete routes, comments, folding, date
  zones, short years, empty list entries and spaced dots. It leaves unusual
  obsolete controls, arbitrary bare CR or LF in obsolete fields, obsolete
  word boundaries, trace clauses and resent blocks available as raw data.
  There is no complete semantic parser for every field. The writer supports
  a single originator and no resending or trace generation. Origination,
  globally unique identifiers and reply policy require caller knowledge.
- RFC 2045 sections 4 through 6 require MIME version and transfer
  restrictions. The reader preserves malformed or unsupported encodings
  instead of assigning a new type. It does not validate arbitrary charset
  declarations. The writer supplies MIME-Version and writes UTF-8 text.
- RFC 2046 sections 4.1.2, 5.2.2 and 5.2.3 cover charset conversion,
  fragment counts, reassembly and external-body identifiers, parameters
  and seven bit encapsulation. The latter two types are opaque. There is
  no cross-message store or external retrieval in a message value.
- RFC 2047 sections 3 through 7 cover charset switching, Q restrictions in
  comments, malformed words and display. Decoding supports UTF-8, ASCII and
  Latin-1. Unsupported words remain readable in original form. The writer
  emits independent B words and generates no encoded comments. Display and
  interpretation of other charsets belong to the mail reader.
- RFC 2183 sections 2.4 through 2.6 require quoted dates with numeric zones.
  A disposition retains date parameters, but the writer generates filenames
  only. File creation, dates and permissions belong to the recipient.
- RFC 2231 sections 3 through 6 require ordering by numeric index and
  delimiters on encoded initial sections. Language information is available
  in raw fields. The writer emits an empty language. IMAP projection and
  selecting a display language belong to the consumer.
- RFC 6532 sections 3.6 and 3.7 require valid regenerated fields and
  authorized international transport. Decoded strings are display data.
  The caller must use a permitted transport and choose any necessary
  transfer encoding for an international message on a seven bit hop.
