import FictionetEngineDhcp

/-! # The server's clock is the time that the program gives

A lease ends, and an address is given to another client, when the server's clock says so (RFC 2131 section 3.3). The server has no clock of its
own: a program builds it at a time, and each `tick` says how much time has passed. The other statements read the time of a step from the server.
So they hold of a server whose clock stands still, on which no lease ever ends. `KeepsTime` ties that clock to what the program said.

The time is in milliseconds. A program may copy a server and go on with the copy, the original or both. A server that `Builder::build` made is one
of `Builder::build_in`, so it is `Reached` too (`allocated_reached`).

`KeepsTime` speaks of a `tick` that returns, and every `tick` of a reached server does (`tick_returns`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerClock

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

section

variable (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
  (tick : server.Server M B O D Pl J Po Va Pa Cl Cs Su → U64 → Result (Bool × server.Server M B O D Pl J Po Va Pa Cl Cs Su))
  (receive : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Slice U8 → core.net.ip_addr.Ipv4Addr → Slice U8 →
    Result (server.Outcome × server.Server M B O D Pl J Po Va Pa Cl Cs Su × Slice U8))
  (copy : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Result (server.Server M B O D Pl J Po Va Pa Cl Cs Su))

/-- A program can have the server after some calls, and has then given it the time `time`: the one that it built the server with, and what each
`tick` since then added. A `tick` that the server refused adds nothing. -/
inductive Reached : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Nat → Prop
  | built {A : Type} {b : server.builder.Builder A} {now : fictionet_core.Time} {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
      {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su} (made : server.builder.Builder.build_in inst b now arenas = ok (.Ok s)) :
      Reached s now.val
  | ticked {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : Nat} {ms : U64} (before : Reached s time)
      (run : tick s ms = ok (true, s')) : Reached s' (time + ms.val)
  | refused {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : Nat} {ms : U64} (before : Reached s time)
      (run : tick s ms = ok (false, s')) : Reached s' time
  | received {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : Nat} {payload out out' : Slice U8}
      {interface : core.net.ip_addr.Ipv4Addr} {outcome : server.Outcome} (before : Reached s time)
      (run : receive s payload interface out = ok (outcome, s', out')) : Reached s' time
  | copied {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : Nat} (before : Reached s time) (run : copy s = ok s') :
      Reached s' time

/-- After any calls, the server's clock is the time that the program gave. -/
structure KeepsTime : Prop where
  clock {s time} (reached : Reached inst tick receive copy s time) : s.state.now_ms.val = time
  /-- `tick` answers `false` when the clock would pass `LIMIT`, and at no other time. -/
  answers {s time ms moved s'} (reached : Reached inst tick receive copy s time) (run : tick s ms = ok (moved, s')) :
    moved = true ↔ time + ms.val ≤ 2 ^ 62
  /-- Then nothing has changed. -/
  unchanged {s time ms s'} (reached : Reached inst tick receive copy s time) (run : tick s ms = ok (false, s')) : s' = s

end

/-! ## Copies of the memory -/

/-- The `Clone` of each table of the server's memory, which the memory's own type gives. -/
structure Clones (B O D Pl J Po Va Pa Cl Cs Su : Type) where
  bindings : core.clone.Clone B
  offers : core.clone.Clone O
  declined : core.clone.Clone D
  places : core.clone.Clone Pl
  joined : core.clone.Clone J
  pools : core.clone.Clone Po
  values : core.clone.Clone Va
  parameters : core.clone.Clone Pa
  clients : core.clone.Clone Cl
  classes : core.clone.Clone Cs
  subnets : core.clone.Clone Su

/-- `Server::clone` on such memory. -/
abbrev Clones.server (clones : Clones B O D Pl J Po Va Pa Cl Cs Su) (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) :
    server.Server M B O D Pl J Po Va Pa Cl Cs Su → Result (server.Server M B O D Pl J Po Va Pa Cl Cs Su) :=
  server.Server.Insts.CoreCloneClone.clone inst clones.bindings clones.offers clones.declined clones.places clones.joined clones.pools
    clones.values clones.parameters clones.clients clones.classes clones.subnets

/-- The copies of a program that makes none. -/
def noCopy : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Result (server.Server M B O D Pl J Po Va Pa Cl Cs Su) := fun _ => fail .panic

/-- A copy of a table has the rows of the original. -/
def CopyReads {X T : Type} (read : core.convert.AsRef X (Slice T)) (clone : core.clone.Clone X) : Prop :=
  ∀ x y, clone.clone x = ok y → read.as_ref y = read.as_ref x

/-- Every table's does. -/
structure Clones.Faithful (clones : Clones B O D Pl J Po Va Pa Cl Cs Su) (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  bindings : CopyReads inst.coreconvertAsRefSelf_BindingsSliceBindingInst clones.bindings
  offers : CopyReads inst.coreconvertAsRefSelf_OffersSliceOfferInst clones.offers
  declined : CopyReads inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst clones.declined
  places : CopyReads inst.coreconvertAsRefSelf_PlacesSlicePlaceInst clones.places
  joined : CopyReads inst.coreconvertAsRefSelf_JoinedSliceU8Inst clones.joined
  pools : CopyReads inst.coreconvertAsRefSelf_PoolsSlicePoolRowInst clones.pools
  values : CopyReads inst.coreconvertAsRefSelf_ValuesSliceU8Inst clones.values
  parameters : CopyReads inst.coreconvertAsRefSelf_ParametersSliceParamRowInst clones.parameters
  clients : CopyReads inst.coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst clones.clients
  classes : CopyReads inst.coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst clones.classes
  subnets : CopyReads inst.coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst clones.subnets

end DhcpServerClock
