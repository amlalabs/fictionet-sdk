# Interfaces

Each crate here holds the records two neighboring layers exchange, and
the Lean that states them. An engine's sides are these records, used
directly: an engine defines no record of its own for what crosses a
side, and no wrapper around one. When a record lacks something a layer
needs to pass, the field goes in the record here.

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
   /// A datagram IP passes up (`StackBoundary.Received`).
   pub type Datagram<M> =
       Received<Address, <M as Memory>::Packet, Option<Address>, <M as Memory>::Link>;
   pub type SendRequest<M> = ports::SendRequest<<M as Memory>::Packet>;
   ```

   UDP has `Datagram<M>`, `IcmpError<M>`, `IpUp<M>`, `IpRequest<M>`,
   `IpSend<M>`, `SendRequest<M>`, `Held<M>`, `Command<M>` and
   `HostUp<M>`. The socket layer has `Command<M>`, `Event<M>`,
   `TcpCommand<M>`, `TcpEvent<M>`, `Call<M>`, `ToUdp<M>` and
   `FromUdp<M>`. The link has `Frame<M>`, `FromIp<M>`, `ToIp<M>` and
   `IpFrame<M>`. TCP has `Arrival<M>`, `Incoming<M>`,
   `TransportError<M>`, `IpUp<M>`, `IpSend<M>`, `IpRequest<M>`,
   `Command<M>`, `Call<M>` and `Event<M>` for one connection, the host's
   `host::Command<M>`, `host::Call<M>` and `host::Event<M>`, and the
   codec's octets below (`codec::Arrival<M>`, `codec::Incoming<M>`,
   `codec::IpUp<M>`, `codec::IpSend<M>`, `codec::IpRequest<M>`).

3. Everything uses the aliases: the engine's own code, its memory trait
   and its memories (`Pool<IcmpError<Self>, Handle = Id>`), its
   internal records (`Held<M>`, `Record<M>` rather than one parameter
   per type), its tests, its benches, `fictionet-heap` and
   `fictionet-net`. A test or bench names its memory once,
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

A memory that allocates (sized at run time on the heap) lives in
`fictionet-heap`, so the engines never link `alloc`. An engine crate
ships its fixed memory, sized in its type.
