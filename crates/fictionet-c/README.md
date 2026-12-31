# fictionet-c

The stack for programs in C. The header is
[`include/fictionet.h`](include/fictionet.h). The program gives a network its
memory once, polls it, and reads its sockets after each poll.

## Memory

A network takes its memory in one of two ways, and works the same after that:

- **One block of the program's.** `fnet_layout` says how large, and `fnet_new`
  makes the network in it. Nothing is allocated, then or later. See
  [`examples/echo_server.c`](examples/echo_server.c).
- **The program's allocator.** `fnet_create` takes three functions, `alloc`,
  `realloc` and `free`, and a pointer that each gets back. The network asks for
  blocks in that call and in the calls that open a socket. A TCP socket's go
  back when its connection is over, also in `fnet_poll`, and `fnet_destroy` gives
  back the rest. When a request is refused, `fnet_create` gives
  `FNET_ERR_ALLOCATION` and has given the others back. See
  [`examples/heap.c`](examples/heap.c).

The library has no allocator of its own and needs none to link.

## Build

From the root of the repository, build the library and link it:

```sh
cargo rustc -p fictionet-c --release --crate-type staticlib \
    --config 'profile.release.panic="abort"' -- --cfg fictionet_c_staticlib
cc -I crates/fictionet-c/include crates/fictionet-c/examples/echo_server.c \
    target/release/libfictionet_c.a -Wl,--gc-sections -o echo_server
./echo_server
```

`--gc-sections` leaves out what the program does not use: a program that calls
only one of `fnet_new` and `fnet_create` has the code for that memory alone.

[`docs/porting.md`](docs/porting.md) maps lwIP's raw API to these calls.
