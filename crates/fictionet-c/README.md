# fictionet-c

The stack for programs in C. The header is
[`include/fictionet.h`](include/fictionet.h). The program provides memory or an
allocator, polls the network and reads its sockets after each poll.

## Memory

A network takes its memory in one of two ways, and works the same after that:

- **One block of the program's.** `fnet_layout` says how large, and `fnet_new`
  makes the network in it. Nothing is allocated, then or later. See
  [`examples/echo_server.c`](examples/echo_server.c).
- **The program's allocator.** `fnet_create` takes three functions, `alloc`,
  `realloc` and `free`, and a pointer that each gets back. The network asks for
  blocks at creation and when opening sockets. If many small TCP packets
  await acknowledgment, `fnet_poll` can request a larger table to track
  them. If refused, TCP keeps the current table. A poll can also free the
  blocks of a connection that has ended. `fnet_destroy` frees the rest.
  If allocation fails during creation, `fnet_create` returns every block
  it obtained and reports `FNET_ERR_ALLOCATION`. See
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
