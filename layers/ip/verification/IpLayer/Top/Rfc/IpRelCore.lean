import IpLayer.Top.Rfc.RunsLatestKept

/-! # The relation between the translated `Ip` and `Whole.whole` (`IpRelCore`)

This file: `IpRelAt`, `IpRelEntries`, `IpRelCore`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## IP's own API -/

/-- `layers/ip`'s own API: `GET_MAXSIZES` (RFC 1122 3.4, `Ip::max_sizes4`), which changes nothing, and
a transport's report of a path it validated (`Ip::path_too_big`), taken. -/
def ipApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall
      RfcFormIpReading.IpAnswer where
  call := fun s now qy => match qy with
    | .maxSizes q => do
        let x ← Ip.max_sizes4 mem s now q
        ok (.sizes x, s)
    | .pathTooBig t => do
        let s' ← Ip.path_too_big mem s now t
        ok (.taken, s')
  admits := fun _ _ => True

/-! ## Internal invariant relation `IpRelCore` -/

/-- What a call's events leave, before the learned estimates are aged to the host clock: the log `l`
runs to `q`, which `s` is related to, whose IPv6 reassemblies satisfy `zeroOk`, the calls `h` are what
`l` takes and gives, and the host clock is `l`'s latest time. -/
structure IpRelPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q
  inv : IpInv mem c e4 e6 g4 g6 s q
  v6_entries : ReasmV6Entries zeroOk q.reasm
  kept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l

/-- `IpRelEntries` through the formal state `q`: `IpRelPre`, and the learned estimates of `q` are aged
to the host clock (`IpLayerAge.ip_age`), so a call that reads them without moving the clock reads the
RFC state's. -/
structure IpRelAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop
    extends IpRelPre mem c e4 e6 g4 g6 zeroOk s l h q where
  aged : q.aged = s.host.now.val

/-- State invariant between the translated `Ip` layer and `Whole.whole`.
Every quiescent state (between `arrive`/`HeldThen` steps) has `q.held = none`
via `IpInv.heldNone`; when `arrive` answers `Arrival.Held`, the transient
`q.held = some k` state is discharged directly by `HeldThen` (which either
delivers via `.completeReasm*` or releases via `.releaseHeld k` upon an
explicit upper-layer `.released` event), matching `LayerJoin.chain_arrive` /
`LayerJoin.chain_held` and `LayerRfc.Reach.release` / `Reach.heldRefused`. -/
def IpRelEntries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State, IpRelAt mem c e4 e6 g4 g6 zeroOk s l h q

abbrev IpRelCore
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) :=
  IpRelEntries mem c e4 e6 g4 g6 (V6ZeroOk (hostOf c e4 e6 g4 g6))

end IpLayerTop
