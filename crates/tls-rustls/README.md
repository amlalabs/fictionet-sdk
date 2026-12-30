# fictionet-tls-rustls

TLS client and server state machines backed by [rustls](https://github.com/rustls/rustls).
`TlsClient` and `TlsServer` exchange encrypted and plaintext bytes over the
same byte-stream interface. `fictionet` has them as `fictionet::tls_rustls` with
the feature `rustls`.

You can repeat a run of the network underneath TLS with the same calls,
packets, times and secrets. With the rustls `ring` provider, you cannot
reproduce the TLS records from those inputs. In rustls 0.23.48, even if you
replace `CryptoProvider.secure_random`, key exchange, RSA and ECDSA signing
and session ticket encryption draw randomness directly from the system.

[`tests/`](tests/) joins the client and server and runs an HTTPS server over the stack.
No proof here covers TLS.
