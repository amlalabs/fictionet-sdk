# fictionet-wire

A simulated network between the hosts of one program: each on a link with a
delay and limited room, so you can see how they behave when packets are late or
lost. It works on memory you give it and allocates nothing. The page of the
crate starts with a whole program.

It has a proof of its own, about this crate alone: a packet is never invented,
goes only where the routes send it, and is delivered, dropped or held exactly
once. See
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/wire/verification).
