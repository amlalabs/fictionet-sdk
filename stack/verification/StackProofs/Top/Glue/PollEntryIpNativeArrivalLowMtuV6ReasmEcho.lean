import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Settle
import StackProofs.Top.Glue.PollNativeRefused6

/-! Low-MTU (`68..575`) native IPv6 reassembly structures (`V6HeldNative`,
`SilentStep6Native`, `V6ReassembledNativePost`) and silent `v6.echo_whole`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Reasm

variable {R MB : Usize}

/-! ## Section 1: Native low-MTU reassembly types -/

/-- All invariants and RFC proof data carried when low-MTU `v6.reassembled`
returns `Arrival.Held` on an `IpNativeEvolvedInv` state. -/
structure V6HeldNative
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
  heldInv : ReasmHeldInv (ipMem R MB) rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (ipMem R MB) s.reasm idx = ok unit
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
  inv_on_free : ∀ r_f : IpReasmLowV6 R MB,
    ReasmInv (ipMem R MB) rCfg r_f (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r_f.count = s.reasm.count → r_f.data_max = s.reasm.data_max → r_f.holding = r_f.count →
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r_f }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Inv : ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- A silent normal completion or drop step following low-MTU IPv6 fragment
reassembly on `IpNativeEvolvedInv`. -/
structure SilentStep6Native
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s' : StackDriven.IpState R MB) (q1 : Whole.State) (ev : Whole.Ev) (q2 : Whole.State) : Prop where
  not_reconfig : ¬ ev.Reconfig
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 ev q2
  below : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
    (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q2
  table : ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm
  reasm6_end : ReasmEnd6 ev := by trivial
  dropped : ∀ k, ev = .dropReasm6 k → ∃ r, (k, r) ∈ q1.reasm ∧
      IpLayerAcceptance.Runs.ReasmDrop6 (hostOf c e4 e6 g4 g6) q1 r := by intro _ same; cases same
  replied : ∀ now k full group out reply owe, ev ≠ .completeReasmIcmp6 now k full group out (.reply reply) owe := by
    intro _ _ _ _ _ _ _ same; cases same
  refused : ∀ now k full group e owe, ev = .completeReasmReject6 now k full group e owe →
    Refused6 (hostOf c e4 e6 g4 g6) full e ∧ owe = none := by intro _ _ _ _ _ _ same; cases same
  silent : ∀ k full group, ev = .completeReasm6 k full group .none →
    SilentEnd6 (hostOf c e4 e6 g4 g6) q1.loopback full := by intro _ _ _ same; cases same

/-- Full postcondition of low-MTU `v6.reassembled` on `IpNativeEvolvedInv`. -/
structure V6ReassembledNativePost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (atIdx : Usize) (k : Key)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop where
  reassembled_ok : v6.reassembled (ipMem R MB) s now atIdx = ok (a, s')
  host_eq : s'.host = s.host
  outcome :
    (a = .Held ∧ Nonempty (V6HeldNative c e4 e6 r4 r6 g4 g6 s' { q with held := some k })) ∨
    (a = .Done ∧ ∃ ag qa ev2 q2,
      AgedRun6 c e4 e6 g4 g6 now.val { q with held := some k } ag qa ev2 ∧
      SilentStep6Native c e4 e6 r4 r6 g4 g6 now.val s' qa ev2 q2)

/-! ## Section 2: Low-MTU `v6.echo_whole` (always unchanged) -/

/-- Low-MTU (`c.mtu.val < 1280`) `v6.echo_whole` specification: since every
accepted destination is multicast and the host has no address to answer from,
`v6.echo_whole` always returns `ok s.host` unchanged with a valid `Answer6` and zero owed frames. -/
theorem v6_echo_whole_native_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    v6.echo_whole (ipMem R MB) s.host now h at_ d = ok s.host ∧
    ∃ act,
      Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire d.val) at_.val act [] q.sent6Frag q.paths true q.pmtu6Slots ∧
      (match act with
       | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
       | .reply _ => False
       | _ => True) := by
  let mem := ipMem R MB
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let dst6 := addr6 (destination6 (wire d.val))
  have h40w : 40 ≤ (wire d.val).length := by simpa [wire_length] using h40
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire d.val)) from rfl, destination6_eq (wire d.val) h40w, ← hdst, addr6_natBytes]
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp : v6.echo_whole mem s.host now h at_ d =
      match om with
      | some (.V6EchoRequest _ req) => v6.echo mem s.host h at_ req d
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with
    | none => rfl
    | some m0 => cases m0 <;> first | (dsimp only; rw [settle_owed_of_lt_1280 hinv hlt now, ite_self, bind_ok]) | rfl
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    exact ⟨hdisp, .discard, ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, trivial⟩
  | some msg =>
    obtain ⟨hno_err, _, hmean⟩ := hom_spec
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128; unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_eq_left htr] at hx; cases hx
      rw [ite_eq_right htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_left ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_left ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_right ht129] at hx
      by_cases hlt' : icmpType m < 128
      · exact hlt'
      · rw [ite_eq_right hlt', Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    have herr_close : ∀ (x : Icmp6Message), icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        v6.echo_whole mem s.host now h at_ d = ok s.host →
        v6.echo_whole mem s.host now h at_ d = ok s.host ∧
        ∃ act, Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire d.val) at_.val act [] q.sent6Frag q.paths true q.pmtu6Slots ∧
          (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true | .reply _ => False | _ => True) := by
      intro x hx hptb_ge hact hok
      have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases selected : deliveredQuotedProtocol6 (m.drop 8) with
      | none =>
        exact ⟨hok, .discard, ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl,
          by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩, fun ⟨e, he⟩ => absurd he (hno_err e)⟩, trivial⟩
      | some pr =>
        exact ⟨hok, .toUpperLayer pr x, ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]),
          by cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩⟩,
          fun ⟨e, he⟩ => absurd he (hno_err e)⟩, hrec⟩
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      by_cases hlt1280 : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu
      · exact ⟨hdisp, .discard, ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt1280⟩,
          by unfold Icmp6AllowedAction; simp [hmean], rfl, rfl, rfl⟩,
          fun ⟨e, he⟩ => absurd he (hno_err e)⟩, trivial⟩
      · exact herr_close _ hmean (fun m0 q0 heq => by injection heq with hm _; rw [← hm]; omega) (fun act ha => by
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) :=
            fun h => h.elim hlt1280 (fun hc => by cases hc)
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only; rw [ite_eq_right hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_eq_left htr] at hm'; cases hm'
          rw [ite_eq_right htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [ite_eq_left h1] at hm'; cases hm'
          rw [ite_eq_right h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [ite_eq_left h2] at hm'; cases hm'
          rw [ite_eq_right h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [ite_eq_left h3] at hm'; cases hm'
          rw [ite_eq_right h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [ite_eq_left h4] at hm'; cases hm'
          rw [ite_eq_right h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [ite_eq_left h128] at hm'; cases hm'
          rw [ite_eq_right h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [ite_eq_right h129] at hm'
          by_cases hlt' : icmpType m < 128
          · rw [ite_eq_left hlt'] at hm'; cases hm'
          · rw [ite_eq_right hlt'] at hm'; cases hm'
        rw [ht129]; decide
      exact ⟨hdisp, .toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)),
        ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
            Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩, trivial⟩
    | V6Unknown k _ =>
      dsimp only at hmean hdisp
      by_cases hkv : k.val < 128
      · rw [ite_eq_left hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact herr_close _ hmean (fun _ _ hc => by cases hc) (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha) hdisp
      · rw [ite_eq_right hkv] at hmean
        exact ⟨hdisp, .discard, ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices], rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩, trivial⟩
    | V6EchoRequest _ req =>
      dsimp only at hmean hdisp
      have hmd : multicast6 (natBytes 16 h.destination.val) = true := by
        have hmc := addressed6_multicast_of_lt_1280 hinv.cfgOk hlt h40w haddr
        rw [destination6_eq (wire d.val) h40w, ← hdst] at hmc; exact hmc
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht128 : icmpType m = 128 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_eq_left htr] at hm'; cases hm'
          rw [ite_eq_right htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [ite_eq_left h1] at hm'; cases hm'
          rw [ite_eq_right h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [ite_eq_left h2] at hm'; cases hm'
          rw [ite_eq_right h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [ite_eq_left h3] at hm'; cases hm'
          rw [ite_eq_right h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [ite_eq_left h4] at hm'; cases hm'
          rw [ite_eq_right h4] at hm'
          by_cases h128 : icmpType m = 128; · exact h128
          rw [ite_eq_right h128] at hm'
          by_cases h129 : icmpType m = 129; · rw [ite_eq_left h129] at hm'; cases hm'
          rw [ite_eq_right h129] at hm'
          by_cases hlt' : icmpType m < 128
          · rw [ite_eq_left hlt'] at hm'; cases hm'
          · rw [ite_eq_right hlt'] at hm'; cases hm'
        rw [ht128]; decide
      exact ⟨by rw [hdisp]; exact v6_echo_eq_host_of_lt_1280 hinv hlt h at_ req d hmd, .discard,
        ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩, trivial⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error (addr6 (source6 (wire d.val))) dst6 m hno_err)


end NativeArrivalLowMtuV6Reasm

end StackGlue.Poll
