import IpLayer.Top.Rfc.RunsLatestKept

/-! # The relation between the translated `Ip` and `Whole.whole` (`IpRelCore`)

This file: `IpRelAt`, `IpRelEntries`, `IpRelCore`.

The runs start from a state `Whole.State.Initial` and `ct` hold of: `ct` is
`fun _ => True` for `ip_meets_rfc`, and fixes the arena counts `Ip.build`
set for `ip_no_hangs` (`runsInit` reads the runs from `Initial`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Internal invariant relation `IpRelCore` -/

/-- What a call's events leave, before the learned estimates are aged to the host clock: the log `l`
runs to `q`, which `s` is related to, whose IPv6 reassemblies satisfy `zeroOk`, the calls `h` are what
`l` takes and gives, and the host clock is `l`'s latest time. -/
structure IpRelPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (fun q₀ => Whole.State.Initial q₀ ∧ ct q₀)
    (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q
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
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop
    extends IpRelPre mem c e4 e6 g4 g6 ct zeroOk s l h q where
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
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State, IpRelAt mem c e4 e6 g4 g6 ct zeroOk s l h q

abbrev IpRelCore
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) :=
  IpRelEntries mem c e4 e6 g4 g6 ct (V6ZeroOk (hostOf c e4 e6 g4 g6))

/-- A run from a start `P` holds of is a run from any start `P` implies. -/
theorem runs_start_imp {Q E : Type} {P P' : Q → Prop} {step : Q → E → Q → Prop}
    (imp : ∀ q, P q → P' q) {l : List E} {q : Q} (r : Machines.Rfc.Runs P step l q) :
    Machines.Rfc.Runs P' step l q := by
  induction r with
  | nil h => exact .nil (imp _ h)
  | snoc _ st ih => exact .snoc ih st

/-- The runs of a related state, from `Whole.State.Initial`. -/
theorem IpRelPre.runsInit
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelPre mem c e4 e6 g4 g6 ct zeroOk s l h q) :
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q :=
  runs_start_imp (fun _ h => h.1) r.runs

end IpLayerTop
