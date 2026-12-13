import RfcFormTcpInPlace
import LayerJoin
import FictionetLayerLink
import LinkLayer.Effect.Arrive
import RfcFormLinkReading
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.Reasm6Delivers
import UdpLayer.Top.CallForm
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal

/-! # Core whole-stack join bridges over IP, TCP, UDP, and Link

Contains every cross-layer compatibility proof and the generic four-layer
composition theorems applying `Machines.Calls.iface_reach_joined`
(`Chain (Chain Link Ip) (Pair Tcp Udp)`) and `Machines.Calls.stack_reach_joined`
(`Chain Link (Chain Ip (Pair Tcp Udp))`) to:

* `IpLayerTop.ip_meets_rfc` + `IpLayerPads.pads_nothing`
* `UdpLayerTop.udp_meets_rfc` + `UdpLayerTop.pads_nothing`
* `TcpLayerTop.tcp_meets_rfc` + `TcpLayerTop.pads_nothing` (unconditional baseline)
* `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged` + `TcpLayerTop.pads_nothing` (open API)
* Any `MeetsRfc linkTakes linkApi ...` proof for `Link<Arrays>` (plugged with
  `LinkLayerNdBridge.link_meets_rfc` in `StackHeadlineJoin.lean`).

All compatibility proofs are discharged directly from the translated code and
shared `rfc-form` definitions, with only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackHeadlineJoin

/-! ## Section 1: Cross-layer compatibility bridges -/

/-- The translated `Routed` instance on IP's upward records (`Up (Datagram _) (Errored _)`). -/
abbrev ipUpRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

/-- `ipUpRouted.protocol` always returns `ok n`. -/
theorem ipUpRouted_total
    (x : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    ∃ n : U8, ipUpRouted.protocol x = ok n := by
  cases x with
  | Upward u =>
    cases u with
    | Transport p _ => exact ⟨p, rfl⟩
    | Error p _ => exact ⟨p, rfl⟩
  | ProbeDue p _ => exact ⟨p, rfl⟩

private theorem bind_ne_ok_of {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : ∀ a, f a ≠ ok y) : (m >>= f) ≠ ok y := by
  cases m with
  | ret a => simpa only [Std.bind_tc_ok, Std.bind_ok] using h a
  | vis _ _ => simp [Std.bind_tc_vis]
  | div => simp [Std.bind_tc_div]

private theorem bind_pair_fst_ne_ok {α β : Type} {m : Result α} {a₀ : α} {b : β} {b₀ : β}
    (h : m ≠ ok a₀) : (m >>= fun a => ok (a, b)) ≠ ok (a₀, b₀) := by
  cases m with
  | ret a =>
    intro heq
    have h1 : (ok a >>= fun a => ok (a, b)) = ok (a, b) := Std.bind_ok ..
    rw [h1] at heq
    exact h (congrArg ok (Prod.mk.inj (Result.ok_injective heq)).1)
  | vis _ _ => simp [Std.bind_tc_vis]
  | div => simp [Std.bind_tc_div]

private theorem arrive_ip_ne_held (octets : Slice U8) (ipv6_disabled : Bool) :
    fictionet_layer_link.arrive_ip octets ipv6_disabled ≠ ok .Held := by
  unfold fictionet_layer_link.arrive_ip
  apply bind_ne_ok_of; intro b
  split
  · simp
  · apply bind_ne_ok_of; intro i
    apply bind_ne_ok_of; intro i1
    split
    · apply bind_ne_ok_of; intro o
      cases o <;> simp
    · cases ipv6_disabled with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply bind_ne_ok_of; intro o
        cases o <;> simp
    · simp

private theorem link_client_ne_held {M A N O N6 R6 D6 Ow OU : Type}
    (mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU)
    (src : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8)
    (t' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU) :
    fictionet_layer_link.Link.client mem self src kind cast data ≠ ok (.Held, t') := by
  unfold fictionet_layer_link.Link.client
  apply bind_ne_ok_of; intro b
  split
  · simp
  · apply bind_ne_ok_of; intro o
    cases o with
    | none =>
      by_cases hkind : kind = fictionet_layer_link.ARP
      · simp only [hkind, ↓reduceIte]
        apply bind_ne_ok_of; intro s1; simp
      · simp only [hkind, ↓reduceIte]; simp
    | some inp =>
      by_cases hkind : kind = fictionet_layer_link.IPV6
      · simp only [hkind, ↓reduceIte]
        apply bind_ne_ok_of; intro bdis
        cases bdis with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply bind_ne_ok_of; intro p
          rcases p with ⟨b1, s1⟩
          cases b1 <;> simp
      · simp only [hkind, ↓reduceIte]; simp

/-- `Link.arrive` never answers `Arrival.Held` (it hands up directly from the
incoming slice, never reassembling). -/
theorem link_arrive_ne_held {M A N O N6 R6 D6 Ow OU : Type}
    (mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU)
    (t : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU)
    (now : U64) (b : fictionet_interface_frames.Wire (Slice U8))
    (t' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU) :
    (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
      mem).arrive t now b ≠ ok (.Held, t') := by
  intro h
  cases (LinkEffect.arrive_effect mem t now b (.Held, t')).mp h with
  | ip _ _ _ ha => exact absurd ha (arrive_ip_ne_held b.bytes _)
  | eth _ _ _ _ heth =>
    cases heth with
    | client _ _ _ _ _ _ _ hcli => exact absurd hcli (link_client_ne_held mem _ _ _ _ _ t')

/-- IP's `ipBackUp` coincides with `pairBack` of the shared transport refusal relation
(`TcpProtoSpec.HostCalls.tcpBack` = `Udp.Host.udpBack`). -/
theorem ipBackUp_eq_pairBack :
    RfcFormIpReading.ipBackUp = pairBack TcpProtoSpec.HostCalls.tcpBack := by
  funext why x
  apply propext
  cases why with
  | Neither b' =>
    simp [RfcFormIpReading.ipBackUp, pairBack]
  | Refused pu =>
    cases pu with
    | mk dg =>
      simp [RfcFormIpReading.ipBackUp, pairBack, TcpProtoSpec.HostCalls.tcpBack]

private theorem forall₂_append_singleton_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [a]) ys) : ∃ b, R a b := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons hab _ => exact ⟨_, hab⟩
  | cons _ _ ih =>
    cases h with
    | cons _ hrest => exact ih hrest

/-- Strengthen `sizedDown` for any top-of-stack transport (`NoUnit` above, `IpSend` below)
whose `Reading.down` equates emitted octet length with `rq.payload.val`. -/
theorem meetsRfc_strengthen_sizedDown_noUnit
    {S E B U W D Ab Rf Ur Q A N K : Type}
    {m : layer.Takes S
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab Rf Ur layer.NoUnit (fictionet_interface_datagrams.IpSend U32 Unit) N K}
    {api : Api S Q A} {r : Rfc E B U W D}
    {rd : Reading B U W D
      (Took (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) N)
      (Told Ab A N)
      (Asked layer.NoUnit Ur Q)
      (Item (fictionet_interface_datagrams.IpSend U32 Unit) Rf)}
    {bound : Nat}
    {back : Rf → fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) → Prop}
    {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      Ab layer.NoUnit Ur (fictionet_interface_datagrams.IpSend U32 Unit) Rf Q A N) → Prop}
    (hm : MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) (fun _ _ => True))
    (hdown : ∀ (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8) (o : D),
      rd.down (.unit rq octets) o → octets.length = rq.payload.val) :
    MeetsRfc m api r rd bound back backUp Rel
      (fun _ _ => True) (fun rq n => n = rq.payload.val) where
  kept := hm.kept
  arrive := hm.arrive
  call := hm.call
  pull := hm.pull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := fun {s l h} now rel => by
    obtain ⟨o, s', es, eprep, rel', hat, hsome, hnone⟩ := hm.prepare now rel
    refine ⟨o, s', es, eprep, rel', hat, fun hd ho => ?_, hnone⟩
    obtain ⟨hbd, -, hont, hemit, hunsent, hdef⟩ := hsome hd ho
    have hsz : hd.len.val = hd.requested.payload.val := by
      let dummy : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8) (by simp; scalar_tac)
      have hdummy : dummy.length = hd.len.val := by simp [dummy, Slice.length]
      obtain ⟨s'', out', es', -, hout'_len, rel'', -, -⟩ := hemit dummy hdummy
      have hkd := (hm.kept rel'').down
      rw [downs_append] at hkd
      obtain ⟨o', hrel_down⟩ := forall₂_append_singleton_right hkd
      have hlen := hdown hd.requested out'.val o' hrel_down
      have hout'_val : out'.val.length = hd.len.val := hout'_len
      omega
    exact ⟨hbd, hsz, hont, hemit, hunsent, hdef⟩
  unblocked := hm.unblocked
  wake := hm.wake
  progress := hm.progress

theorem udpReading_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : Udp.Host.ToIp) (h : Udp.Host.udpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | send s =>
    rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, hlen⟩
    exact hlen.symm
  | portUnreachable _ => exact False.elim h
  | advise _ => exact False.elim h

theorem tcpReading_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : TcpProtoSpec.HostCalls.tcpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ =>
    rcases h with ⟨-, -, -, hlen, -⟩
    exact hlen.symm
  | conn _ _ ev =>
    cases ev with
    | segment _ _ _ _ =>
      rcases h with ⟨-, -, -, -, -, -, -, hlen, -⟩
      exact hlen.symm
    | negativeAdvice => exact False.elim h

open scoped TcpLayerTop in
theorem tcpReadingN_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : (tcpReadingN).down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ =>
    rcases h with ⟨-, -, -, hlen, -⟩
    exact hlen.symm
  | conn _ _ _ => exact False.elim h

/-- The combined header/unit bounds of Link + IP + max(TCP, UDP) fit inside `Usize.max`
on every platform (`iface_reach_joined` association). -/
theorem iface_bounds_le_usize_max (deviceMtu : Std.U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu + RfcFormIpReading.ipMaxPacketLen +
      max TcpProtoSpec.maxIpPayload Udp.maxLength ≤ Usize.max := by
  unfold _root_.Link.Calls.linkMaxFrameFor RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.maxIpPayload Udp.maxLength
  have hbits : 32 ≤ Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  have hpow : 2 ^ 32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]
    have : 2 ^ 32 = 4294967296 := by norm_num
    omega
  omega

/-- The combined header/unit bounds fit inside `Usize.max` (`stack_reach_joined` association). -/
theorem stack_bounds_le_usize_max (deviceMtu : Std.U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu + (RfcFormIpReading.ipMaxPacketLen +
      max TcpProtoSpec.maxIpPayload Udp.maxLength) ≤ Usize.max := by
  have h := iface_bounds_le_usize_max deviceMtu hmtu
  omega

/-! ## Section 2: Layer abbreviations and generic four-layer join combinators -/

/-- Convenience abbreviation for the concrete `Arrays` link layer state. -/
abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Convenience abbreviation for the concrete `Arrays` link arenas. -/
abbrev ArrayLinkArenas :=
  fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- Convenience abbreviation for the concrete `Arrays` link memory instance. -/
abbrev arrayLinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- Convenience abbreviation for the link layer's `Takes` instance. -/
abbrev linkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    arrayLinkMem

/-- Convenience abbreviation for the link layer's `Api` (matches `LinkLayerNdBridge.link_meets_rfc`). -/
abbrev linkApi : Api ArrayLink fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer :=
  { call := fun s now q => fictionet_layer_link.Link.call arrayLinkMem s now q
    admits := fun _ _ => True }

/-- Convenience abbreviation for the IP layer's `Takes` instance. -/
abbrev ipTakes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    mem

/-- Convenience abbreviation for the TCP layer's `Takes` instance. -/
abbrev tcpTakes {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem

/-- Convenience abbreviation for the UDP layer's `Takes` instance. -/
abbrev udpTakes {X M P R AD : Type}
    (mem : fictionet_layer_udp.memory.Memory X M P R AD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem

/-- Convenience abbreviation for the UDP layer's `Api`. -/
abbrev udpApi {X M P R AD : Type}
    (mem : fictionet_layer_udp.memory.Memory X M P R AD) :
    Api (fictionet_layer_udp.Udp X M P R AD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) :=
  { call := fun s now qy => do
      let (x, s', out') ← fictionet_layer_udp.Udp.call mem s now qy.1 qy.2
      ok ((x, out'), s')
    admits := fun _ _ => True }

/-- Convenience abbreviation for the open-API TCP layer's `Api`. -/
abbrev tcpHostApi {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :
    Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) :=
  { call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall mem s now q
    admits := fun _ _ => True }

/-- **Interface-shaped four-layer join (`Chain (Chain Link Ip) (Pair Tcp Udp)`)**,
combining `IpLayerTop.ip_meets_rfc`, `UdpLayerTop.udp_meets_rfc`, any Link
`MeetsRfc` proof matching `LinkLayerNdBridge.link_meets_rfc`, and any TCP
`MeetsRfc` proof (either `TcpLayerTop.tcp_meets_rfc` or
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`). -/
theorem iface_reach_joined_of_link_and_tcp
    -- Link RFC parameters
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    -- IP
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    -- TCP
    {MT Bf Rn Rw Ow QT AT ET BT UT WT DT : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (tcpApi : Api (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow) QT AT)
    (rTcp : Rfc ET BT UT WT DT)
    (rdTcp : Reading BT UT WT DT
      (Took (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
        AT fictionet_interface_datagrams.SendRefusal)
      (Asked layer.NoUnit fictionet_interface_streams.tcp.TcpError QT)
      (Item (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))))
    (tcpBackUp : fictionet_interface_streams.tcp.TcpError →
      fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError → Prop)
    (hTcpDown : ∀ (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8) (o : DT),
      rdTcp.down (.unit rq octets) o → octets.length = rq.payload.val)
    -- UDP
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    -- Initial & reachable stack states
    {s₀ s : layer.Chain
      (layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
        (fictionet_interface_frames.Wire (Slice U8))
        (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_frames.Device
        fictionet_interface_packets.Taken
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_frames.Device
        fictionet_interface_datagrams.SendRefusal
        Unit
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (layer.PairRefusal
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))))
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal
        (Option fictionet_layer_ip.Refused)
        (fictionet_interface_datagrams.IpSend U32 Unit))
      (layer.Pair (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow) (fictionet_layer_udp.Udp XU MU PU RU ADU)
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))
        fictionet_interface_streams.tcp.TcpError
        layer.NoUnit
        (fictionet_interface_datagrams.IpSend U32 Unit)
        fictionet_interface_datagrams.SendRefusal
        Unit
        (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage)
        fictionet_interface_datagrams_with_ports.RecvError
        layer.NoUnit
        (fictionet_interface_datagrams.IpSend U32 Unit)
        fictionet_interface_datagrams.SendRefusal
        Unit
        layer.NoUnit)
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_frames.Device
      (layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal
      (Option fictionet_layer_ip.Refused)
      (layer.Either
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage))
      (layer.Either
        fictionet_interface_streams.tcp.TcpError
        fictionet_interface_datagrams_with_ports.RecvError)
      (layer.Either layer.NoUnit layer.NoUnit)
      (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_interface_datagrams.SendRefusal
      (layer.Either Unit Unit)
      (layer.Either layer.NoUnit layer.NoUnit)}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    (startTcp : ∃ Rel₃, Rel₃ s₀.upper.first [] [] ∧
      MeetsRfc (tcpTakes tcpMem) tcpApi rTcp rdTcp TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack tcpBackUp Rel₃)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (chainT (ipTakes ipMem) linkTakes))
      (chainApi
        (L := layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (fictionet_interface_frames.Wire (Slice U8))
          (fictionet_interface_packets.ToIp (Slice U8))
          fictionet_interface_frames.Device
          fictionet_interface_packets.Taken
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_frames.Device
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice U8))))
          (fictionet_interface_datagrams.IpSend U32 Unit)
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal
          (Option fictionet_layer_ip.Refused)
          (fictionet_interface_datagrams.IpSend U32 Unit))
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (pairApi tcpApi (udpApi udpMem)))
      (pairBackUp tcpBackUp (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading rTcp rdTcp r₄ Udp.Host.udpReading
        ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ v4 v6 s4 r₄
  obtain ⟨Rel₁, hRel₁, m₁⟩ := startLink
  obtain ⟨Rel₂, hRel₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas
      addrs4 addrs6 groups4 groups6 s₀.lower.upper startIp
  obtain ⟨Rel₃, hRel₃, m₃_raw⟩ := startTcp
  obtain ⟨Rel₄, hRel₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.second
      startUdp
  rw [ipBackUp_eq_pairBack] at m₂
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit m₃_raw hTcpDown
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄_raw udpReading_down_len
  have p₂ : PadsNothing (ipTakes ipMem) (fun t => ∃ l h, Rel₂ t l h) :=
    fun t rq hd _ h => IpLayerPads.pads_nothing ipMem t rq hd trivial h
  have p₃ : PadsNothing (tcpTakes tcpMem) (fun t => ∃ l h, Rel₃ t l h) :=
    fun t rq hd _ h => TcpLayerTop.pads_nothing tcpMem t rq hd trivial h
  have p₄ : PadsNothing (udpTakes udpMem) (fun t => ∃ l h, Rel₄ t l h) :=
    UdpLayerTop.pads_nothing udpMem _
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j₁₂, j₂₃₄⟩ :=
    Machines.Calls.iface_reach_joined
      m₁ m₂ m₃ m₄ p₂ p₃ p₄
      (link_arrive_ne_held arrayLinkMem)
      ipUpRouted_total
      (iface_bounds_le_usize_max deviceMtu hmtu)
      run hRel₁ hRel₂ hRel₃ hRel₄
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j₁₂, j₂₃₄⟩

/-- **Right-nested four-layer join (`Chain Link (Chain Ip (Pair Tcp Udp))`)**,
combining `IpLayerTop.ip_meets_rfc`, `UdpLayerTop.udp_meets_rfc`, any Link
`MeetsRfc` proof, and any TCP `MeetsRfc` proof via
`Machines.Calls.stack_reach_joined`. -/
theorem stack_reach_joined_of_link_and_tcp
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow QT AT ET BT UT WT DT : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (tcpApi : Api (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow) QT AT)
    (rTcp : Rfc ET BT UT WT DT)
    (rdTcp : Reading BT UT WT DT
      (Took (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
        AT fictionet_interface_datagrams.SendRefusal)
      (Asked layer.NoUnit fictionet_interface_streams.tcp.TcpError QT)
      (Item (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))))
    (tcpBackUp : fictionet_interface_streams.tcp.TcpError →
      fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError → Prop)
    (hTcpDown : ∀ (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8) (o : DT),
      rdTcp.down (.unit rq octets) o → octets.length = rq.payload.val)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s : layer.Chain ArrayLink
      (layer.Chain (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
        (layer.Pair (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow) (fictionet_layer_udp.Udp XU MU PU RU ADU)
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (fictionet_interface_streams.Notice
            fictionet_interface_streams.tcp.TcpRowReport
            fictionet_interface_streams.tcp.TcpError)
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8)))
          fictionet_interface_streams.tcp.TcpError
          layer.NoUnit
          (fictionet_interface_datagrams.IpSend U32 Unit)
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
            fictionet_interface_datagrams.IcmpMessage)
          fictionet_interface_datagrams_with_ports.RecvError
          layer.NoUnit
          (fictionet_interface_datagrams.IpSend U32 Unit)
          fictionet_interface_datagrams.SendRefusal
          Unit
          layer.NoUnit)
        (fictionet_interface_packets.ToIp (Slice U8))
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken
        (layer.PairRefusal
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))))
        (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal
        (Option fictionet_layer_ip.Refused)
        (layer.Either
          (fictionet_interface_streams.Notice
            fictionet_interface_streams.tcp.TcpRowReport
            fictionet_interface_streams.tcp.TcpError)
          (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
            fictionet_interface_datagrams.IcmpMessage))
        (layer.Either
          fictionet_interface_streams.tcp.TcpError
          fictionet_interface_datagrams_with_ports.RecvError)
        (layer.Either layer.NoUnit layer.NoUnit)
        (fictionet_interface_datagrams.IpSend U32 Unit)
        fictionet_interface_datagrams.SendRefusal
        (layer.Either Unit Unit)
        (layer.Either layer.NoUnit layer.NoUnit))
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device
      fictionet_interface_packets.Taken
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal
      Unit
      (layer.Either
        (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport
          fictionet_interface_streams.tcp.TcpError)
        (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage))
      (layer.Either
        fictionet_interface_streams.tcp.TcpError
        fictionet_interface_datagrams_with_ports.RecvError)
      (layer.Either layer.NoUnit layer.NoUnit)
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal
      (layer.Either Unit Unit)
      (layer.Either layer.NoUnit layer.NoUnit)}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    (startTcp : ∃ Rel₃, Rel₃ s₀.upper.upper.first [] [] ∧
      MeetsRfc (tcpTakes tcpMem) tcpApi rTcp rdTcp TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack tcpBackUp Rel₃)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (chainT (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (ipTakes ipMem)) linkTakes)
      (chainApi
        (L := ArrayLink)
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (chainApi
          (L := fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (Bl := fictionet_interface_packets.ToIp (Slice U8))
          (Rf := fictionet_interface_packets.Taken)
          (Rd := fictionet_interface_packets.Frame U32)
          (pairApi tcpApi (udpApi udpMem))))
      (pairBackUp tcpBackUp (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading rTcp rdTcp r₄ Udp.Host.udpReading
        ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  intro r₁ r₂ v4 v6 s4 r₄
  obtain ⟨Rel₁, hRel₁, m₁⟩ := startLink
  obtain ⟨Rel₂, hRel₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas
      addrs4 addrs6 groups4 groups6 s₀.upper.lower startIp
  obtain ⟨Rel₃, hRel₃, m₃_raw⟩ := startTcp
  obtain ⟨Rel₄, hRel₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc udpMem hUM hUP hURows udpCfg udpHost udpArenas s₀.upper.upper.second
      startUdp
  rw [ipBackUp_eq_pairBack] at m₂
  have m₃ := meetsRfc_strengthen_sizedDown_noUnit m₃_raw hTcpDown
  have m₄ := meetsRfc_strengthen_sizedDown_noUnit m₄_raw udpReading_down_len
  have p₂ : PadsNothing (ipTakes ipMem) (fun t => ∃ l h, Rel₂ t l h) :=
    fun t rq hd _ h => IpLayerPads.pads_nothing ipMem t rq hd trivial h
  have p₃ : PadsNothing (tcpTakes tcpMem) (fun t => ∃ l h, Rel₃ t l h) :=
    fun t rq hd _ h => TcpLayerTop.pads_nothing tcpMem t rq hd trivial h
  have p₄ : PadsNothing (udpTakes udpMem) (fun t => ∃ l h, Rel₄ t l h) :=
    UdpLayerTop.pads_nothing udpMem _
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, -, -, -, -, j₁₂, j₂₃₄⟩ :=
    Machines.Calls.stack_reach_joined
      m₁ m₂ m₃ m₄ p₂ p₃ p₄
      ipUpRouted_total
      (stack_bounds_le_usize_max deviceMtu hmtu)
      run hRel₁ hRel₂ hRel₃ hRel₄
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j₁₂, j₂₃₄⟩

/-! ## Section 3: Concrete TCP/IP/UDP instantiations (parameterized only on Link `MeetsRfc`) -/

section ConcreteTcpUdp

open scoped TcpLayerTop

/-- Interface-shaped join specialized to `IpLayerTop.ip_meets_rfc`,
`TcpLayerTop.tcp_meets_rfc`, and `UdpLayerTop.udp_meets_rfc`. -/
theorem iface_reach_joined_of_link_real
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    (hTcpLen : s₀.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.first.owed = ok places →
      s₀.upper.first.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.first.deferred_mask = 0#u8)
    (hTcpClock : s₀.upper.first.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (hTcpN : tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.upper.first.rows = ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.upper.first.rows i = ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (chainT (ipTakes ipMem) linkTakes))
      (chainApi
        (L := layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (fictionet_interface_frames.Wire (Slice U8))
          (fictionet_interface_packets.ToIp (Slice U8))
          fictionet_interface_frames.Device
          fictionet_interface_packets.Taken
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_frames.Device
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice U8))))
          (fictionet_interface_datagrams.IpSend U32 Unit)
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal
          (Option fictionet_layer_ip.Refused)
          (fictionet_interface_datagrams.IpSend U32 Unit))
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem)))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ tcpReadingN r₄ Udp.Host.udpReading
        ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_of_link_and_tcp
    medium linkAddr linkSource linkHold linkUpwardNotices linkRouters deviceMtu hmtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem (Api.none _)
    (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcpCfg)
    tcpReadingN (fun _ _ => False) tcpReadingN_down_len
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    startLink startIp
    (TcpLayerTop.tcp_meets_rfc tcpMem cfgOf secret tolPpm tcpCfg s₀.upper.first nTcp
      hOwed hTcpRows hTcpLen hTcpCap hTcpRep hTcpDef hTcpClock hTcpN hTcpClosed)
    startUdp run

/-- Right-nested stack join specialized to `IpLayerTop.ip_meets_rfc`,
`TcpLayerTop.tcp_meets_rfc`, and `UdpLayerTop.udp_meets_rfc`. -/
theorem stack_reach_joined_of_link_real
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    (hTcpLen : s₀.upper.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.upper.first.owed = ok places →
      s₀.upper.upper.first.owed_start.val < places.length ∧
      places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.upper.first.deferred_mask = 0#u8)
    (hTcpClock : s₀.upper.upper.first.clock.val < fictionet_layer_tcp.seq.FAR.val - 1)
    (hTcpN : tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.upper.upper.first.rows =
      ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.upper.upper.first.rows i =
        ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (chainT (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (ipTakes ipMem)) linkTakes)
      (chainApi
        (L := ArrayLink)
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (chainApi
          (L := fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (Bl := fictionet_interface_packets.ToIp (Slice U8))
          (Rf := fictionet_interface_packets.Taken)
          (Rd := fictionet_interface_packets.Frame U32)
          (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem))))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ tcpReadingN r₄ Udp.Host.udpReading
        ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  stack_reach_joined_of_link_and_tcp
    medium linkAddr linkSource linkHold linkUpwardNotices linkRouters deviceMtu hmtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem (Api.none _)
    (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcpCfg)
    tcpReadingN (fun _ _ => False) tcpReadingN_down_len
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    startLink startIp
    (TcpLayerTop.tcp_meets_rfc tcpMem cfgOf secret tolPpm tcpCfg s₀.upper.upper.first nTcp
      hOwed hTcpRows hTcpLen hTcpCap hTcpRep hTcpDef hTcpClock hTcpN hTcpClosed)
    startUdp run

/-- Interface-shaped join specialized to `IpLayerTop.ip_meets_rfc`,
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged` (open API), and `UdpLayerTop.udp_meets_rfc`. -/
theorem iface_reach_joined_of_link_open_api
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    {tcp₀ : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcpMem tcp₀ s₀.upper.first cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (chainT (ipTakes ipMem) linkTakes))
      (chainApi
        (L := layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (fictionet_interface_frames.Wire (Slice U8))
          (fictionet_interface_packets.ToIp (Slice U8))
          fictionet_interface_frames.Device
          fictionet_interface_packets.Taken
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_frames.Device
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice U8))))
          (fictionet_interface_datagrams.IpSend U32 Unit)
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal
          (Option fictionet_layer_ip.Refused)
          (fictionet_interface_datagrams.IpSend U32 Unit))
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (pairApi (tcpHostApi tcpMem) (udpApi udpMem)))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey)
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpReading
        ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_of_link_and_tcp
    medium linkAddr linkSource linkHold linkUpwardNotices linkRouters deviceMtu hmtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem (tcpHostApi tcpMem)
    (TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey))
    TcpProtoSpec.HostCalls.tcpReading (fun _ _ => True) tcpReading_down_len
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    startLink startIp
    ((TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := cookieKey) (deviceMtu := deviceMtu) tcpMem hTBuf hTRuns hTRows hTOwed
      tcpCfg tcpArenas tcpKey tcp₀ startTcp s₀.upper.first installed).imp fun _ h => ⟨h.1, h.2.1⟩)
    startUdp run

/-- Right-nested stack join specialized to `IpLayerTop.ip_meets_rfc`,
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged` (open API), and `UdpLayerTop.udp_meets_rfc`. -/
theorem stack_reach_joined_of_link_open_api
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSource : fictionet_core.entropy.NdSource)
    (linkHold : Std.U64)
    (linkUpwardNotices : Std.Usize)
    (linkRouters : Nat)
    (deviceMtu : Std.U32)
    (hmtu : deviceMtu.val ≤ 65535)
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      ipMem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      ipMem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : ∃ Rel₁, Rel₁ s₀.lower [] [] ∧
      MeetsRfc linkTakes linkApi
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            linkHold
            linkUpwardNotices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            linkRouters
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel₁
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    {tcp₀ : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcpMem tcp₀ s₀.upper.upper.first cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (chainT (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (ipTakes ipMem)) linkTakes)
      (chainApi
        (L := ArrayLink)
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (chainApi
          (L := fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
          (Bl := fictionet_interface_packets.ToIp (Slice U8))
          (Rf := fictionet_interface_packets.Taken)
          (Rd := fictionet_interface_packets.Frame U32)
          (pairApi (tcpHostApi tcpMem) (udpApi udpMem))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSource
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkHold
        linkUpwardNotices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        linkRouters
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey)
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udpMem.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udpMem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpReading
        ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  stack_reach_joined_of_link_and_tcp
    medium linkAddr linkSource linkHold linkUpwardNotices linkRouters deviceMtu hmtu
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem (tcpHostApi tcpMem)
    (TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes deviceMtu tcpKey (tcpCookieTags cookieKey))
    TcpProtoSpec.HostCalls.tcpReading (fun _ _ => True) tcpReading_down_len
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    startLink startIp
    ((TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := cookieKey) (deviceMtu := deviceMtu) tcpMem hTBuf hTRuns hTRows hTOwed
      tcpCfg tcpArenas tcpKey tcp₀ startTcp s₀.upper.upper.first installed).imp fun _ h => ⟨h.1, h.2.1⟩)
    startUdp run

end ConcreteTcpUdp

end StackHeadlineJoin
