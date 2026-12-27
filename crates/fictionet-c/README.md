# fictionet-c

The stack for programs in C. The header is
[`include/fictionet.h`](include/fictionet.h). The program hands a network its
memory once, polls it, and reads its sockets after each poll. It needs no
heap.

From the root of the repository, build the library and link it:

```sh
cargo rustc -p fictionet-c --release --crate-type staticlib \
    --config 'profile.release.panic="abort"' -- --cfg fictionet_c_staticlib
cc -I crates/fictionet-c/include crates/fictionet-c/examples/echo_server.c \
    target/release/libfictionet_c.a -o echo_server
./echo_server
```

[`docs/porting.md`](docs/porting.md) maps lwIP's raw API to these calls.
