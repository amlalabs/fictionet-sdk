import IpLayer.Top.Join.RefusedOwedOnly
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollAnyIpV4Held

/-! A completed IPv4 reassembly held for the transport layer, on the routed
native IP invariant with arbitrary static routes and Redirect state. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Held-datagram invariant for a completed IPv4 reassembly directly on
`IpNativeRoutedInv` across all `68..65535` device MTUs. `judged` names the host that accepted
it: the configured one, or the one that holds the address the stack takes in. -/
structure V4HeldRouted
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) where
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
  heldInv : ReasmHeldInv (ipMem im) rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV4 : ∀ ss, (ipMem im).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V4 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (ipMem im) s.reasm idx = ok unit
  heldOk : v4.held (ipMem im) s.host cast unit = ok (some u)
  cM : Config
  e4M : List Cidr4
  judged : AcceptedAs4 c e4 s.host (wire unit.val) cM e4M
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV4 : ∃ sv dv pr i, k = .v4 sv dv pr i
  finished : Finished r n z
  fitLimit : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length n
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = reassembledEcn4 z.header n code ++ body
  linkEq : (castOf cast != .unicast) = z.linkGroup
  whole : Whole4 (wire unit.val)
  outcome :
    (v4Protocol (wire unit.val) ≠ 1 ∧
      ∃ out, Recv4 (hostOf cM e4M e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        ∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d))) ∨
    (v4Protocol (wire unit.val) = 1 ∧
      IcmpAccepted4 (hostOf cM e4M e6 g4 g6) (wire unit.val) (castOf cast) ∧
      ∃ out, RecvIcmp4 (hostOf cM e4M e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
        ∀ t st cache longest, ∃ act, Answer4 (hostOf cM e4M e6 g4 g6) ipChoices t st cache longest (wire unit.val)
            (castOf cast) act [] st)
  transportEq : ∀ pr dg, u = .Upward (.Transport pr dg) →
    wire dg.packet.val = wire unit.val ∧ dg.link = cast
  invAfterRelease : ∀ r',
    ReasmInv (ipMem im) rCfg r' (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r'.count = s.reasm.count → r'.data_max = s.reasm.data_max → r'.holding = r'.count →
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }

/-- Native `Takes.held` on `V4HeldRouted` returns `ok (some hd.u)`. -/
theorem v4_held_routed_held
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q) :
    (ipTakes im).held s = ok (some hd.u) := by
  let mem := ipMem im
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  have hge_f : ¬ (hd.idx ≥ s.reasm.count) := by have := hd.idxLt; scalar_tac
  obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
  have hss' : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss := hsl.slots_ref
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held mem s = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
  rw [hd.holdingEq]
  simp only [hge_f, ↓reduceIte, hss', bind_ok, hsl_ok, hunit']
  rw [hsl_eq, hv4, hcast]; exact hd.heldOk

/-- The release of the held reassembly leaves the relation without it. What the host says of the datagram first is `told`. -/
private theorem v4_held_release_run
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ r', IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none } ∧
      ∀ (refused : Option (Option Refused)) (host : StackHost im),
        (match refused with
          | none | some none => ok s.host
          | some (some which) => do
            let (now1, h1) ← Host.tick (ipMem im) s.host now
            v4.refused (ipMem im) h1 now1 hd.cast false hd.unit which) = ok host →
        (ipTakes im).HoldsInst.release s now refused = ok { s with host, reasm := r' } := by
  let mem := ipMem im
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  refine ⟨r', hd.invAfterRelease r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count,
    fun refused host told => ?_⟩
  change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now refused = _
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  rw [hd.holdingEq]; simp only [hlt_idx, ↓reduceIte, hslot_ok, bind_ok, hunit']
  rcases refused with _ | _ | which
  · obtain rfl := Library.ok_inj told
    simp only [hrel_post.ok_eq, bind_ok]
  · obtain rfl := Library.ok_inj told
    simp only [hrel_post.ok_eq, bind_ok]
  · have hv4_s : (ss.val[hd.idx.val]'hvl_s).key.version = .V4 := hv4
    have hcast_s : (ss.val[hd.idx.val]'hvl_s).cast = hd.cast := hcast
    simp only [hv4_s, hcast_s]
    simp only at told
    rw [told, bind_ok, hrel_post.ok_eq, bind_ok]

/-- The upper layer took the held record, or hands back an ICMP error: the host is as it was. -/
theorem v4_held_routed_release
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) {refused : Option (Option Refused)} (took : refused = none ∨ refused = some none) :
    ∃ s', (ipTakes im).HoldsInst.release s now refused = ok s' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none } ∧
      s'.host = s.host := by
  obtain ⟨r', inv, run⟩ := v4_held_release_run hd now
  exact ⟨_, run refused s.host (by rcases took with rfl | rfl <;> rfl), inv, rfl⟩

/-- The upper layer hands the held datagram back. -/
theorem v4_held_routed_refused
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q) (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (which : Refused) :
    let qRel : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
    ∃ s' ev left drops q',
      (ipTakes im).HoldsInst.release s now (some (some which)) = ok s' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ left = { qRel with owed := left.owed } ∧
      IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) s'.host.now.val c.path_mtu_expiry_ms.2 qRel drops left.owed False ∧
      redirOf s'.host = redirOf s.host ∧ s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      SaysBack4 c (hostTaking4 c e4 e6 g4 g6 { s.host with now := s'.host.now } (wire hd.unit.val)) r4 r6 left s'.host.now.val
        (wire hd.unit.val) (castOf hd.cast) (handBackOf which) s.host.limit4 s'.host.limit4 (IpLayerId4.hostIds { s.host with now := s'.host.now })
        (IpLayerId4.hostIds s'.host) ev q' := by
  intro qRel
  obtain ⟨r', inv, run⟩ := v4_held_release_run hd now
  obtain ⟨eff, _, tick⟩ := host_tick_val (ipMem im) s.host now
  obtain rfl := tick.host_eq
  have clock : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [tick.eff_val]; exact Nat.max_comm _ _
  have later : s.host.now.val ≤ eff.val := by rw [clock]; exact le_max_right _ _
  have below : eff.val < U64.max := by have : s.host.now.val < U64.max := inv.nowBelowMax; rw [clock]; omega
  obtain ⟨host, ev, left, drops, q', refused⟩ := native_v4_refused_routed
    (inv.with_now (now' := eff) later below) noStale eff rfl hd.cast hd.unit which
  refine ⟨_, ev, left, drops, q', run _ host (by simp only [tick.run, bind_ok]; exact refused.run), refused.inv, refused.retained,
    by rw [refused.now_kept]; exact refused.room, refused.redirect, by rw [refused.now_kept]; exact clock, ?_⟩
  rw [refused.now_kept]
  exact refused.said

end StackGlue.Poll
