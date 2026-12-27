# fictionet-stack

The link, IP, UDP and TCP layers joined into one stack, with its tables of
sockets and its poll. Programs use it through
[`fictionet-net`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/net),
which has the documented calls. This crate is separate because it is the part
that is translated to Lean whole: the final theorem in
[docs/proofs.md](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/proofs.md)
is about its calls.
