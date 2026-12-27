# fictionet-tls-rustls

The server side of TLS, by [rustls](https://github.com/rustls/rustls), as a
state machine without I/O: encrypted bytes on one side, plain bytes on the
other. `fictionet` has it as `fictionet::tls_rustls` with the feature `rustls`.

[`tests/`](tests/) has an HTTPS server over the stack. No proof here covers TLS.
