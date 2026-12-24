import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6EchoWhole
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Param
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import StackProofs.Top.Glue.PollNativeCompletedSilence6
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic

/-! Postcondition structures and gateway-independence helpers for evolved IPv6
reassembly completion (`PollEntryIpConfiguredEvolvedV6Reasm`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpReasmV6R (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6ReassembledEvolvedTypes

variable {R MB : Usize}

/-- `Accepted6` is invariant under static-route gateway override `hostConfigWithStatic`. -/
theorem accepted6_hostConfigWithStatic_iff (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : Bytes) (pr pos : Nat) :
    Accepted6 (hostConfigWithStatic cfg sg4 sg6) p pr pos ↔ Accepted6 cfg p pr pos := by
  have hwalk : ∀ lim nh p0 fld fst,
      walkFrom (hostConfigWithStatic cfg sg4 sg6) p lim nh p0 fld fst =
        walkFrom cfg p lim nh p0 fld fst := by
    intro lim nh p0 fld fst
    have hoptRaw : ∀ grp hp fuel pos0 fin,
        optionsRaw (hostConfigWithStatic cfg sg4 sg6) p grp hp fuel pos0 fin =
          optionsRaw cfg p grp hp fuel pos0 fin := by
      intro grp hp fuel; induction fuel with
      | zero => intros; rfl
      | succ fuel ih => intro pos0 fin; simp only [optionsRaw, ih]; rfl
    have hopt : ∀ grp hp fuel pos0 fin,
        options (hostConfigWithStatic cfg sg4 sg6) p grp hp fuel pos0 fin =
          options cfg p grp hp fuel pos0 fin := by
      intro grp hp fuel pos0 fin; simp only [options, hoptRaw]
    have hw : ∀ grp fuel nh0 pos0 fld0 fst0,
        walk (hostConfigWithStatic cfg sg4 sg6) p lim grp fuel nh0 pos0 fld0 fst0 =
          walk cfg p lim grp fuel nh0 pos0 fld0 fst0 := by
      intro grp fuel; induction fuel with
      | zero => intros; rfl
      | succ fuel ih => intro nh0 pos0 fld0 fst0; simp only [walk, hopt, ih]; rfl
    exact hw _ _ _ _ _ _
  unfold Accepted6 Addressed6
  rw [hwalk]
  rfl

theorem accepted6_hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : Bytes) (pr pos : Nat) (hacc : Accepted6 cfg p pr pos) :
    Accepted6 (hostConfigWithStatic cfg sg4 sg6) p pr pos :=
  (accepted6_hostConfigWithStatic_iff cfg sg4 sg6 p pr pos).mpr hacc

/-- `RecvIcmp6` is invariant under static-route gateway override `hostConfigWithStatic`. -/
theorem recvIcmp6_hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : Bytes) (out : FictionetSpec.Ip.Host.Upward) (hadFrag : Bool)
    (h : RecvIcmp6 cfg p out hadFrag) :
    RecvIcmp6 (hostConfigWithStatic cfg sg4 sg6) p out hadFrag := by
  cases out with
  | transport _ _ => exact h
  | error _ _ =>
    unfold RecvIcmp6 at h ⊢
    simp only [accepted6_hostConfigWithStatic_iff, SpecDest, ↓reduceIte] at h ⊢
    exact h
  | none =>
    unfold RecvIcmp6 at h ⊢
    simp only [accepted6_hostConfigWithStatic_iff] at h ⊢
    exact h

/-- All invariants and RFC proof data carried when `v6.reassembled` returns
`Arrival.Held` on an evolved post-commit state. -/
structure V6HeldEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)  where
  rCfg : HostConfig
  idx : Usize
  k : Key
  r : Reassembly
  n : Nat
  z : Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv (StackEffect.Tx.ipMem R MB) rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (StackEffect.Tx.ipMem R MB) s.reasm idx = ok unit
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
  linkEq : (IpLayerV4.castOf cast != .unicast) = z.linkGroup
  outcome :
    (∃ pr rec6,
      Recv6 wide (wire unit.val) (IpLayerV4.castOf cast != .unicast) (.transport pr rec6) ∧
      (¬ ∃ pos, Accepted6 wide (wire unit.val) 58 pos) ∧
      ReadUp6 u (.upward (.transport pr rec6)) ∧
      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
        wire dg'.packet.val = wire unit.val ∧ dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
    (∃ pos out pr x,
      Accepted6 wide (wire unit.val) 58 pos ∧
      RecvIcmp6 wide (wire unit.val) out true ∧
      ReadUp6 u (.upward out) ∧
      (∀ (q0 : Whole.State) now st sent6 sent6Frag,
        Answer6 (q0.cfg6 wide) ipChoices now st sent6 sent6Frag (wire unit.val) pos
          (.toUpperLayer pr x) [] sent6Frag st true q0.pmtu6Slots) ∧
      Icmp6Reads (wire unit.val) pos x)
  inv_on_free : ∀ r_f : IpReasmV6R R MB,
    ReasmInv (StackEffect.Tx.ipMem R MB) rCfg r_f (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r_f.count = s.reasm.count → r_f.data_max = s.reasm.data_max → r_f.holding = r_f.count →
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r_f }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Inv : ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- The four events that end an IPv6 reassembly: complete for a transport,
complete as ICMPv6, complete with a header error, or drop. -/
def ReasmEnd6 : Whole.Ev → Prop
  | .completeReasm6 .. | .completeReasmIcmp6 .. | .completeReasmReject6 .. | .dropReasm6 .. => True
  | _ => False

/-- A silent completion or drop step following IPv6 fragment reassembly,
allowing static-route IPv6 gateway selection `sg6`. -/
structure SilentStep6Evolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s' : StackDriven.IpState R MB) (q : Whole.State)
    (q1 : Whole.State) (ev : Whole.Ev) (sg6 : Option U128) (q2 : Whole.State)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  not_reconfig : ¬ ev.Reconfig
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 t (some gw.bv)
  takes : TakenStep (hostConfigWithStatic wide none sg6)
    (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q1 ev q2
  below : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  time_if_routed : sg6 ≠ none → (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q2
  table : ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm
  sent4_eq : q2.sent4 = q.sent4
  reasm6_end : ReasmEnd6 ev := by trivial
  dropped : ∀ k, ev = .dropReasm6 k → ∃ r, (k, r) ∈ q1.reasm ∧ IpLayerAcceptance.Runs.ReasmDrop6 wide q1 r := by
    intro _ same; cases same
  replied : ∀ now k full group out reply owe position, ev = .completeReasmIcmp6 now k full group out (.reply reply) owe →
    Accepted6 wide full 58 position → q1.aged = t ∧
    EchoReply6 c e4 e6 r6 g4 g6 (redirOf s'.host) t
      (min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, destination6 full, source6 full, 0⟩)) full position sg6 owe := by
    intro _ _ _ _ _ _ _ _ same; cases same
  quiet : ∀ now k full group out owe position, ev = .completeReasmIcmp6 now k full group out .discard owe →
    Accepted6 wide full 58 position → EchoAt6 full position → NoEchoReply6 c e4 e6 g4 g6 full := by
    intro _ _ _ _ _ _ _ same; cases same
  refused : ∀ now k full group e owe, ev = .completeReasmReject6 now k full group e owe → Refused6 wide full e ∧
    ∀ f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 (redirOf s'.host) t sg6 f := by
    intro _ _ _ _ _ _ same; cases same
  silent : ∀ k full group, ev = .completeReasm6 k full group .none → SilentEnd6 wide q1.loopback full := by
    intro _ _ _ same; cases same

/-- With nothing taken in, the step is one of the configured host. -/
theorem SilentStep6Evolved.step {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s' : StackDriven.IpState R MB} {q q1 : Whole.State} {ev : Whole.Ev} {sg6 : Option U128}
    {q2 : Whole.State} (silent : SilentStep6Evolved c e4 e6 r4 r6 g4 g6 t s' q q1 ev sg6 q2) :
    Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q1 ev q2 :=
  takenStep_self.1 silent.takes

/-- Postcondition of `v6.reassembled` on `IpEvolvedInv`. -/
structure V6ReassembledEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (atIdx : Usize) (k : Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  reassembled_ok : v6.reassembled (StackEffect.Tx.ipMem R MB) s now atIdx = ok (a, s')
  core : HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 }
  routes4 : s'.host.routes4 = s.host.routes4
  routes6 : s'.host.routes6 = s.host.routes6
  last6_until : s'.host.last6_until = s.host.last6_until
  outcome : ((a = .Held ∧ Nonempty (V6HeldEvolved c e4 e6 r4 r6 g4 g6 s' { q with held := some k } wide)) ∨
       (a = .Done ∧ ∃ ag qa ev sg6 q', AgedRun6 c e4 e6 g4 g6 now.val { q with held := some k } ag qa ev ∧
         SilentStep6Evolved c e4 e6 r4 r6 g4 g6 now.val s' q qa ev sg6 q' wide))

end V6ReassembledEvolvedTypes

#print axioms accepted6_hostConfigWithStatic
#print axioms recvIcmp6_hostConfigWithStatic

end StackGlue.Poll
