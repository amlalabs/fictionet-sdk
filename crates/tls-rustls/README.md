# fictionet-tls-rustls

TLS client and server state machines backed by [rustls](https://github.com/rustls/rustls).
`TlsClient` and `TlsServer` exchange encrypted and plaintext bytes over the
same byte-stream interface. `fictionet` has them as `fictionet::tls_rustls` with
the feature `rustls`.

[`tests/`](tests/) joins the client and server and runs an HTTPS server over the stack.
No proof here covers TLS.
