# SMTP scope and choices

## Interoperability

Use CRLF for both commands and DATA. Close on bare CR or LF. This follows
RFC 5321 sections 2.3.8 and 4.1.1.4 and the strict choice described in
[Postfix's SMTP smuggling guidance](https://www.postfix.org/smtp-smuggling.html).
Never reinterpret bytes in a rejected chunk as commands. After STARTTLS the
adapter must discard unread plaintext and check TLS before resuming SMTP.

Accept whitespace between the path label and the opening bracket, as in
Postfix's permissive envelope mode. Preserve local-part case. Accept and
discard obsolete source routes. Use 252 for VRFY without revealing users.
LOGIN uses the common Dovecot username and password prompts. The caller
must authorize a requested identity. A successful greeting clears the
transaction. A failed greeting preserves it. Submission rejects unqualified
domains instead of expanding them. LMTP uses LHLO and preserves duplicate
recipients in the final reply sequence.

## Mandatory requirements left to the host or outside this profile

The Lean files state separate obligations. They do not yet give a complete
trace relation for every command, reply and extension combination. The
following scope limits apply to the formalization and to integration.

- RFC 5321 sections 2.2 through 2.4 and 4.1.2 require qualified names,
  registered extensions and standardized literal tags. The host supplies
  the public name, DNS validity and local alias policy. Literal syntax
  covers IPv4 and IPv6. Other registered address families are outside this
  profile. The relay must recognize equivalent quoted local parts during
  mailbox lookup. Path spelling is retained for that purpose.
- Sections 3.4 through 3.9, 4.1, 4.4 and 4.5.1 require accurate forwarding,
  list expansion, trace insertion, postmaster service, gateway rewriting
  and final Return-Path handling. The site knows which domains it serves,
  how to expand lists and the transport addresses. It must prepend Received,
  preserve existing trace fields, handle postmaster without regard to case
  and deliver or queue accepted mail. No EXPN or positive VRFY is offered.
- Sections 4.2 through 4.5 require reply classes, sequence, object capacities
  and deadlines. The rules omit the exhaustive per-command reply tables,
  detailed timeout recommendations and resource-failure policy. The shared
  timeout is renewed per command. Smaller caller bounds can violate the
  SMTP minima. Irrecoverable framing errors close the connection. Policy
  refusals are ordinary replies. The caller owns transport shutdown.
- Sections 4.5.4 through 7 require queueing, DNS lookup, alternate address
  attempts, non-delivery reports, loop detection, no alteration in transit,
  privacy and no notification loops. The queue must keep retry state and
  must not cache MAIL refusals. The resolver follows CNAMEs at the original
  domain, rejects unusable MX targets, supplies local aliases and addresses
  in preference order and distinguishes temporary errors from NXDOMAIN.
  RFC 7505 section 3 forbids mixed null MX sets at publication. The host
  owns publication. The selector ignores a root target alongside real hosts.
- RFC 1870 section 6 and RFC 6152 section 3 leave capacity and conversion
  to the host. SIZE is an estimate. The client refuses unsupported eight
  bit mail. It cannot convert arbitrary MIME or decide whom to notify.
- RFC 2920 section 3 requires ordered replies and draining every status.
  The client groups only MAIL and RCPT. The transport must flush output
  and avoid waiting for an entire pipeline before draining replies.
- RFC 3207 sections 4 and 6 and RFC 4954 sections 4, 7 and 15 require
  TLS checks, peer-name verification and downgrade policy. TLS and
  certificate checks are external. Public MX service must accept local mail
  without mandatory TLS. Require TLS by site policy where appropriate.
  No mechanism installs a separate SASL security layer. Such layer resets
  and wrapping rules are outside the selected mechanisms. RFC 4954 section
  5 submitter authorization, AUTH=<> propagation and trace recording need
  local account and relay knowledge. Never propagate an untrusted AUTH value.
- RFC 2034 section 4 and RFC 3463 sections 2 and 3 require class agreement
  and reporting status even for unfamiliar details. Preserve numeric codes.
  The application chooses the semantic cause. No catalog of localized
  descriptions is included.
- RFC 6531 sections 3.2 through 3.7 require IDNA processing, international
  trace fields, UTF-8 reply handling and RFC 6533 when DSN is also offered.
  DNS conversion and trace fields need the host. No forwarding addresses
  are returned by VRFY or EXPN. RFC 6533 sections 3 and 4 supply UTF-8
  ORCPT, global status and returned content types. An ASCII return path
  uses seven bit transfer encoding for global parts so delivery does not
  depend on an international hop. The report writer emits no localized
  diagnostics. The requirement for distinct language tags on multiple
  translations does not arise. Section 5 and section 6.5 disposition
  notifications concern a recipient's mail reader, outside SMTP delivery.
- RFC 3030 section 3 BINARYMIME requirements, including canonical binary
  delivery and conversion, are excluded. CHUNKING uses text transport
  rules. BINARYMIME is neither advertised nor accepted.
- RFC 3461 sections 5 and 6 and RFC 3464 sections 2 and 3 require
  propagation or stripping at each relay, local delivery and delay policy,
  gateway translation, alias and mailing list decisions and avoiding
  notification loops. These require delivery history and routing policy.
  The report writer handles SMTP attempts with a known DNS reporting name.
  It omits optional dates and foreign gateway fields and returns headers
  for an eight bit original without SMTPUTF8. A gateway must add its
  DSN-Gateway field.
- RFC 6409 sections 4, 7 and 8 require qualified domains and compliant
  forwarded mail. Submission checks envelope domains and top-level
  address fields, including group members. The site must check the rest
  of the message syntax and any rewritten addresses before delivery.
  No Sender insertion or destination rewriting is performed.
- RFC 2033 sections 4 and 5 require per-recipient responsibility, a private
  delivery port and processing completed replies on disconnect. The host
  must choose a port other than 25 and commit the accepted deliveries.
