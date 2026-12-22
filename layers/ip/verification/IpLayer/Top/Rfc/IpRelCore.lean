import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Lemmas.Host.OwedKept
import IpLayer.Lemmas.SpecFields.HostStep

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

/-- The hosts `H` run the state `q` under the configuration `cfg`, and every message `q` owes goes
from an address `cfg` holds, or, for an IGMPv2 message or an MLDv2 report, from the unspecified
address. -/
structure HostIs (H : Whole.Hosts) (q : Whole.State) (cfg : HostConfig) : Prop where
  now : H.now q = cfg
  owed : ∀ f ∈ q.owed, IpLayerOwedSource.OwedSourceHeld cfg f

/-- An event that keeps the host's configuration keeps `HostIs`. -/
theorem HostIs.step {H : Whole.Hosts} {q q' : Whole.State} {cfg : HostConfig} {ch : Choices}
    {e : Whole.Ev} (r : HostIs H q cfg) (st : Whole.Step cfg ch q e q') (hs : ¬ e.SetsHost) :
    HostIs H q' cfg :=
  ⟨by rw [Whole.step_now st hs]; exact r.now, IpLayerOwedSource.step_owedSource st r.owed⟩

/-- What a call's events leave, before the learned estimates are aged to the host clock: the log `l`
runs to `q`, which `s` is related to, whose IPv6 reassemblies satisfy `zeroOk`, the calls `h` are what
`l` takes and gives, and the host clock is `l`'s latest time. -/
structure IpRelPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices) l q
  /-- The configuration of the addresses and router `q` holds is `c`'s with the addresses `e6`. -/
  host : HostIs H q (hostOf c e4 e6 g4 g6)
  inv : IpInv mem c e4 e6 g4 g6 s q
  v6_entries : ReasmV6Entries zeroOk q.reasm
  kept : Machines.Calls.Kept (Whole.whole H ipChoices) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (Whole.whole H ipChoices).latest l

/-- `IpRelEntries` through the formal state `q`: `IpRelPre`, and the learned estimates of `q` are aged
to the host clock (`IpLayerAge.ip_age`), so a call that reads them without moving the clock reads the
RFC state's. -/
structure IpRelAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (q : Whole.State) : Prop
    extends IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q where
  aged : q.aged = s.host.now.val

/-- State invariant between the translated `Ip` layer and `Whole.whole`.
Every quiescent state (between `arrive`/`HeldThen` steps) has `q.held = none`
via `IpInv.heldNone`; when `arrive` answers `Arrival.Held`, the transient
`q.held = some k` state is discharged directly by `HeldThen` (which either
delivers via `.completeReasm*` or releases via `.releaseHeld k` upon an
explicit upper-layer `.released` event), matching `LayerJoin.chain_arrive` /
`LayerJoin.chain_held` and `LayerRfc.Reach.release` / `Reach.heldRefused`. -/
def IpRelEntries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State, IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s l h q

abbrev IpRelCore
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) :=
  IpRelEntries mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)))

/-- `c` is the configuration `c₀` with an IPv6 gateway of its own (the configured one, else the one
the link named), and the IPv4 default gateway, loopback setting, IPv4 reassembly timeout and
`any_ip` last set by calls. -/
def GatewayOf (c₀ c : Config) : Prop :=
  c = { c₀ with
    gateway4 := c.gateway4
    gateway6 := c.gateway6
    loopback := c.loopback
    reassembly_timeout_ms := c.reassembly_timeout_ms
    any_ip := c.any_ip }

/-- The relation of the IP layer to the hosts `H` of the configuration `c₀`: related for the
configuration that differs from `c₀` only in its IPv6 gateway (the configured one, else the one
the link named), IPv4 default gateway, loopback setting, IPv4 reassembly timeout and `any_ip`,
with the IPv6 addresses IP holds. -/
def IpRelHosts
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev)
    (h : List IpEv) : Prop :=
  ∃ (c : Config) (e6 : List Cidr6), GatewayOf c₀ c ∧
    IpRelCore mem H c e4 e6 g4 g6 ct s l h

/-- `HeldThen` of a relation holds of any relation the first implies. -/
theorem _root_.Machines.Calls.HeldThen.mono {S Bl Ab Rf Ur Rq Rd N K E B U W D Q A : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K} {r : Machines.Rfc E B U W D}
    {backUp : Ur → Ab → Prop} {Rel Rel' : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {s : S} {l : List E} {h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (H : Machines.Calls.HeldThen m r backUp Rel s l h now) (imp : ∀ s l h, Rel s l h → Rel' s l h) :
    Machines.Calls.HeldThen m r backUp Rel' s l h now where
  drop := by
    obtain ⟨s', es, a, b, c, d⟩ := H.drop
    exact ⟨s', es, a, imp _ _ _ b, c, d⟩
  held := by
    obtain ⟨o, ho, k⟩ := H.held
    refine ⟨o, ho, fun x hx => ?_⟩
    obtain ⟨⟨s', es, a, b, c, d⟩, f⟩ := k x hx
    refine ⟨⟨s', es, a, imp _ _ _ b, c, d⟩, fun why hb => ?_⟩
    obtain ⟨k', hk, s'', es', a', b', c', d'⟩ := f why hb
    exact ⟨k', hk, s'', es', a', imp _ _ _ b', c', d'⟩

/-- What the RFC host may leave untaken after a log, read under the configuration
the host has after it. -/
theorem controlOnly_of_now {H : Whole.Hosts} {l : List Whole.Ev} {q : Whole.State} {cfg : HostConfig}
    {b : Whole.Below} (hrun : IpLayerRuns.Runs H ipChoices l q) (hH : H.now q = cfg)
    (h : Whole.controlOnly cfg l b) : (Whole.whole H ipChoices).controlOnly l b := by
  intro q' hq'
  obtain ⟨_, _, h6, hlb, ht, hgw⟩ := IpLayerRuns.runs_det_aux hq' q hrun
  have hnow : H.now q' = H.now q := by simp only [Whole.Hosts.now, h6, hlb, ht, hgw]
  rw [hnow, hH]
  exact h

/-- **At most eight IPv6 addresses are configured** (`CONFIGURED6`) in every state the IP
relation relates. -/
theorem IpRelHosts.six_len
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) : s.host.six.len.val ≤ 8 := by
  obtain ⟨_, _, _, _, hrq⟩ := r
  exact hrq.inv.six_len

/-- A run from a start `P` holds of is a run from any start `P` implies. -/
theorem runs_start_imp {Q E : Type} {P P' : Q → Prop} {step : Q → E → Q → Prop}
    (imp : ∀ q, P q → P' q) {l : List E} {q : Q} (r : Machines.Rfc.Runs P step l q) :
    Machines.Rfc.Runs P' step l q := by
  induction r with
  | nil h => exact .nil (imp _ h)
  | snoc _ st ih => exact .snoc ih st

/-- The runs of a related state, from `Whole.State.Initial`. -/
theorem IpRelPre.runsInit
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q) :
    IpLayerRuns.Runs H ipChoices l q :=
  runs_start_imp (fun _ h => h.1) r.runs

/-- One more event of the configuration the host has now, not one that may
reconfigure it or set the loopback setting or reassembly timeout, extends the run, and the host keeps its configuration. -/
theorem IpRelPre.snoc
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q q' : Whole.State}
    {e : Whole.Ev} (r : IpRelPre mem H c e4 e6 g4 g6 ct zeroOk s l h q)
    (st : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q') (hr : ¬ e.Reconfig)
    (hs : ¬ e.SetsHost) :
    Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices) (l ++ [e]) q' ∧
      HostIs H q' (hostOf c e4 e6 g4 g6) :=
  ⟨.snoc r.runs ((Whole.hostStep_iff hr).2 (by rw [r.host.now]; exact st)),
    r.host.step st hs⟩

/-- One more event of the configuration the host has now, not one that may
reconfigure it or set the loopback setting or reassembly timeout, extends a run, and the host keeps its configuration. -/
theorem runs_snoc_nr {H : Whole.Hosts} {cfg : HostConfig} {P : Whole.State → Prop}
    {l : List Whole.Ev} {q q' : Whole.State} {e : Whole.Ev}
    (h1 : Machines.Rfc.Runs P (Whole.HostStep H ipChoices) l q) (hH : HostIs H q cfg)
    (st : Whole.Step cfg ipChoices q e q') (hr : ¬ e.Reconfig) (hs : ¬ e.SetsHost) :
    Machines.Rfc.Runs P (Whole.HostStep H ipChoices) (l ++ [e]) q' ∧ HostIs H q' cfg :=
  ⟨.snoc h1 ((Whole.hostStep_iff hr).2 (by rw [hH.now]; exact st)), hH.step st hs⟩

/-- A run of events of one configuration, none of which may reconfigure the
host or set its loopback setting or reassembly timeout, from the state a run reached extends that run, and the host keeps its
configuration. -/
theorem runs_append_steps {H : Whole.Hosts} {cfg : HostConfig} {P : Whole.State → Prop}
    {l es : List Whole.Ev} {q q' : Whole.State}
    (h1 : Machines.Rfc.Runs P (Whole.HostStep H ipChoices) l q) (hH : HostIs H q cfg)
    (h2 : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) es q')
    (hr : ∀ e ∈ es, ¬ e.Reconfig) (hs : ∀ e ∈ es, ¬ e.SetsHost) :
    Machines.Rfc.Runs P (Whole.HostStep H ipChoices) (l ++ es) q' ∧ HostIs H q' cfg := by
  induction h2 with
  | nil heq => subst heq; simpa using And.intro h1 hH
  | @snoc es0 q0 q1 e _ hstep ih =>
    obtain ⟨r0, h0⟩ := ih (fun e' he' => hr e' (List.mem_append_left _ he'))
      (fun e' he' => hs e' (List.mem_append_left _ he'))
    have hre := hr e (List.mem_append_right _ (List.mem_singleton_self e))
    have hse := hs e (List.mem_append_right _ (List.mem_singleton_self e))
    rw [← List.append_assoc]
    exact ⟨.snoc r0 ((Whole.hostStep_iff hre).2 (by rw [h0.now]; exact hstep)),
      h0.step hstep hse⟩

end IpLayerTop
