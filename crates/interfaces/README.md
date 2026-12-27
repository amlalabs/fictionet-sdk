# Interfaces

The records two neighboring layers hand each other. A layer or engine uses
these records directly and defines none of its own for the same thing. If one
lacks a field, the field is added here.

| Folder | Between |
|---|---|
| `frames` | the device and the link layer |
| `packets` | the link layer and IP |
| `datagrams` | IP and TCP, UDP or ICMP |
| `datagrams-with-ports` | UDP and its users |
| `byte-stream` | one byte stream and its reader |
| `streams` | a transport with many streams and the layer above |
| `sockets` | sockets and the program |

The records are generic over the packet type and the like. Each engine names
them once, as aliases over its own memory trait:

```rust,ignore
pub type Datagram<M> = datagrams::Datagram<<M as Memory>::Packet>;
```

Its code, tests and benchmarks then use the alias, so a change to a record
changes one line in each engine.
