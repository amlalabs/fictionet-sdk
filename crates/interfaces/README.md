# Interfaces

Each crate here holds the records two neighboring layers exchange, and
the Lean that states them. An engine's sides are these records, used
directly: an engine defines no record of its own for what crosses a
side, and no wrapper around one. When a record lacks something a layer
needs to pass, the field goes in the record here.

| Folder | Package | Boundary |
|---|---|---|
| `crates/interfaces/frames` | `fictionet-interface-frames` | Ethernet frames between the link layer and what is under it |
| `crates/interfaces/packets` | `fictionet-interface-packets` | Packets with link facts between the link layer and IP |
| `crates/interfaces/datagrams` | `fictionet-interface-datagrams` | Datagrams with network facts between IP and TCP, UDP, and ICMP |
| `crates/interfaces/datagrams-with-ports` | `fictionet-interface-datagrams-with-ports` | Datagrams with ports between UDP and its users |
| `crates/interfaces/byte-stream` | `fictionet-interface-byte-stream` | Single byte stream between a provider and its reader |
| `crates/interfaces/streams` | `fictionet-interface-streams` | Multiple connections or streams between a transport and the layer above it |
| `crates/interfaces/sockets` | `fictionet-interface-sockets` | Commands and events between a socket layer and user code |

Each crate has its Aeneas translation under `verification/`. Regenerate or
check with `CARGO_TARGET_DIR=<dir> cargo xtask aeneas interface-<name>` and
`CARGO_TARGET_DIR=<dir> cargo xtask verify`.

## Records in an engine's types

The records are generic: `Datagram<A, B, S, O>`, `IpSend<B, O>`, the
socket interface's `Command` and `Event` with their many parameters.
They stay generic here, because each engine fills them with its own
types. An engine names them once, in its own types, so that nobody
spells the parameters again.

1. The engine has one type parameter, its memory `M`, a trait that
   names the engine's types as associated types: the packet, the pools,
   and any of the interface's types the engine leaves to its user. It is
   `Sized`, so a pool's element type can name `Self`.

2. The engine crate gives each record on its sides a public alias over
   `M`, named as the record is:

   ```rust
   /// A datagram IP passes up (`StackBoundary.Received`), in the packet
   /// it came in.
   pub type Datagram<M> = datagrams::Datagram<<M as Memory>::Packet>;
   pub type SendRequest<M> = ports::SendRequest<<M as Memory>::Packet>;
   ```

3. Everything uses the aliases: the engine's own code, its memory trait
   and its memories (`Pool<IcmpError<Self>, Handle = Id>`), its
   internal records (`Held<M>`, `Record<M>` rather than one parameter
   per type), its tests and its benches. A test or bench names its memory once,
   `type Mem = ...;`, and writes `Datagram<Mem>`, `Command<Mem>`.
   Changing a record then changes one alias per engine.

4. Where the type cannot be inferred from an alias, because `M`
   appears only through its associated types, name it:
   `SendRequest::<Mem> { .. }`, `IpUp::<Mem>::Upward(..)`, or the
   interface's own path for a variant or a struct literal
   (`packets::ToIp::Packet(..)`).

The memory is a trait with associated types, and the records are aliases
over it, rather than associated types of the memory: an associated type
cannot have a default on stable Rust, and an engine that builds a record
needs to know the record's type, which an associated type alone does
not say. Aliases are erased before translation, so Aeneas sees the
interface's records with the engine's types filled in, and adds no
axioms.
