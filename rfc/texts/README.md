# RFC texts

The official plain-text editions of every RFC and Internet-Draft that a spec
under `rfc/` or `crates/layers/*/verification/rfc-form/` quotes, unmodified.
`cargo xtask rfc-quotes` checks each quote against them.

## Source

- RFCs: `https://www.rfc-editor.org/rfc/rfcNNNN.txt`, saved as `rfcNNNN.txt`.
- Internet-Drafts: `https://www.ietf.org/archive/id/<name>.txt`, saved as
  `<name>.txt` (`draft-hardt-oauth-aauth-protocol-11`,
  `draft-hardt-aauth-r3-00`, `draft-miller-sshm-strict-kex-01`,
  `draft-ananth-tcpm-tcpoptext-00`).

Downloaded on 2026-11-23; RFC 3610, RFC 5116, RFC 5942, RFC 7559 and RFC 8415
on 2026-12-04, RFC 6604 on 2026-12-30. `SHA256SUMS` holds the hash of each file; check
with `sha256sum -c SHA256SUMS` in this folder.

Only the texts some quote cites are here. A spec that quotes a new RFC needs
its text added the same way; `cargo xtask rfc-quotes` reports a quote whose
text is missing ("text missing") and fails.

Documents that are not RFCs or Internet-Drafts (IEEE 802.3 and 802.1Q, ITU-T
X.680 and X.690, the Modbus specifications, SEC 1 and SEC 2, Unicode UAX #15,
ECMA-35 and ECMA-48, FIPS 186-4, the WHATWG URL Standard, RFC errata) are not
here. The checker counts their quotes by source and does not check them.

## Copyright

RFCs and Internet-Drafts are copyright the IETF Trust and the persons
identified as the document authors. Each text carries its own copyright
notice. Copying them here in full and without modification is allowed by
the IETF Trust's Legal Provisions Relating to IETF Documents
(https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/, the
Corrected Legal Provisions, version 5.0), section 3.c, which grants each
person wishing to exercise them the right

> to copy, publish, display and distribute IETF Contributions and IETF
> Documents in full and without modification,

and BCP 78 (RFC 5378). The texts are not covered by the SDK's MIT and Apache
licenses.
