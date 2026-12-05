import IpLayer.Top.Rfc.RunsLatestKept

/-! # The relation between the translated `Ip` and `Whole.whole` (`IpRelCore`)

This file: `IpRelAt`, `IpRelEntries`, `IpRelCore`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-! ## Internal invariant relation `IpRelCore` -/

/-- `IpRelEntries` through the formal state `q`: the log `l` runs to `q`, which `s` is related to, whose
IPv6 reassemblies satisfy `zeroOk`, the calls `h` are what `l` takes and gives, and the host clock is
`l`'s latest time. -/
structure IpRelAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q
  inv : IpInv mem c e4 e6 g4 g6 s q
  v6_entries : ReasmV6Entries zeroOk q.reasm
  kept : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).latest l

/-- State invariant between the translated `Ip` layer and `Whole.whole`.
Every quiescent state (between `arrive`/`HeldThen` steps) has `q.held = none`
via `IpInv.heldNone`; when `arrive` answers `Arrival.Held`, the transient
`q.held = some k` state is discharged directly by `HeldThen` (which either
delivers via `.completeReasm*` or releases via `.releaseHeld k` upon an
explicit upper-layer `.released` event), matching `LayerJoin.chain_arrive` /
`LayerJoin.chain_held` and `LayerRfc.Reach.release` / `Reach.heldRefused`. -/
def IpRelEntries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State, IpRelAt mem c e4 e6 g4 g6 zeroOk s l h q

abbrev IpRelCore
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) :=
  IpRelEntries mem c e4 e6 g4 g6 (V6ZeroOk (hostOf c e4 e6 g4 g6))

end IpLayerTop
