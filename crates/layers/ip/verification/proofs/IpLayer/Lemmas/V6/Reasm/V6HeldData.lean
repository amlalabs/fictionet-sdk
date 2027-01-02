import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.Send.V6Parameter
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Join.AgedRun6
import IpLayer.Lemmas.Id4.SixOwes

/-! # What a held IPv6 reassembly carries

This file: `V6HeldStoredData`, `V6HeldData`, `V6HeldCarried`, `v6HeldCarried_live`, `SilentStep6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `V6HeldData` -/

/-- All invariants and RFC proof data carried when `v6.reassembled` returns
`Arrival.Held` — lets `IpLayerTop` discharge `HeldThen` in a few lines. -/
structure V6HeldStoredData
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (protocol : FictionetSpec.Ip.Ipv6Config := protocolConfig6 (hostOf c e4 e6 g4 g6)) where
  idx : Usize
  k : FictionetSpec.Ip.Host.Key
  r : FictionetSpec.Ip.Host.Reassembly
  n : Nat
  z : FictionetSpec.Ip.Host.Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv mem (hostOf c e4 e6 g4 g6) s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit mem s.reasm idx = ok unit
  heldOk : v6.held cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV6 : ∃ sv dv i, k = .v6 sv dv i
  notAbandoned : r.abandoned = false
  notTooLong : ¬ r.TooLong
  finished : Finished r n z
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = rebuildEcn6 z body code
  linkEq : (cast != .Unicast) = z.linkGroup
  outcome :
    (∃ pr rec6,
      Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
      (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧
      ReadUp6 u (.upward (.transport pr rec6)) ∧
      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
        wire dg'.packet.val = wire unit.val ∧ dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
    (∃ pos out pr x,
      Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
      ReadUp6 u (.upward out) ∧
      (∀ (q : Whole.State) now st sent6 sent6Frag,
        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire unit.val) pos
          (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots
            (heldSource := fun src => q.six.held.any (fun a => src == a.1))) ∧
      Icmp6Reads (wire unit.val) pos x)
  hostInv : IpInv0 mem c e4 e6 g4 g6 s { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Stored : ReasmV6Stored protocol (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- The existing live-profile result extends the same held data and stored
remainder, adding only its stronger live-admission certificate. -/
structure V6HeldData
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (storedCfg : HostConfig := hostOf c e4 e6 g4 g6)
    extends V6HeldStoredData mem c e4 e6 g4 g6 s q (protocolConfig6 storedCfg) where
  reasm6Inv : ReasmV6Inv storedCfg
    (q.reasm.filter (fun e => decide (e.1 ≠ toV6HeldStoredData.k)))

/-- The actual held datagram carries stored remainder facts unconditionally
and the old live remainder only under its original incoming guard. -/
def V6HeldCarried
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (live : Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop :=
  ∃ data : V6HeldStoredData mem c e4 e6 g4 g6 s q,
    live → ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ data.k)))

theorem v6HeldCarried_live
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {live : Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (input : live) (held : V6HeldCarried mem c e4 e6 g4 g6 live s q) :
    Nonempty (V6HeldData mem c e4 e6 g4 g6 s q) := by
  obtain ⟨data, admitted⟩ := held
  exact ⟨{ toV6HeldStoredData := data, reasm6Inv := admitted input }⟩

/-- The silent step `ev` from `q1` to `q2` that follows an IPv6 fragment or reassembly (a
completion or a drop): nothing in or out, at no time or at `t`, keeping `IpInv` with `s'`, the
table facts `tableOk`, and the records of sent IPv4 datagrams of `q`. -/
structure SilentStep6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (q1 : Whole.State) (ev : Whole.Ev) (q2 : Whole.State) : Prop where
  step : IpStep mem (hostOf c e4 e6 g4 g6) q1 ev q2
  /-- What it owes, if anything, are IPv6 packets. -/
  undrawn : ev.Silent4 ∨ ev.Answers6 := by first | exact .inl rfl | exact .inr trivial
  not_kept : ∀ t k p group position field, ev ≠ .completeReasmFrag6 t k p group position field := by nofun
  below : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time : ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
    (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t)
  inv : IpInv mem c e4 e6 g4 g6 s' q2
  table : tableOk q2.reasm
  sent4_eq : q2.sent4 = q.sent4

/-- It draws no Identification. -/
theorem SilentStep6.ids {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat} {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q q1 q2 : Whole.State} {tableOk : List (Key × Reassembly) → Prop} {ev : Whole.Ev} {i i' : Whole.Ids4}
    (silent : SilentStep6 mem c e4 e6 g4 g6 t s' q tableOk q1 ev q2) (idle : i.Idle i') :
    IpLayerId4.IdsStep c q1 i ev q2 i' :=
  silent.undrawn.elim (Whole.Ids4.Step.silent · idle) fun answers =>
    IpLayerId4.IdsStep.six (silent.step.kept (by cases ev <;> first | rfl | exact answers.elim)) answers idle

end IpLayerV6
