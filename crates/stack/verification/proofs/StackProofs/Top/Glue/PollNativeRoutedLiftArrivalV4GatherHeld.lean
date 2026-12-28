import IpLayer.Top.Join.RefusedOwedOnly
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollAnyIpV4Held

/-! A completed IPv4 reassembly held for the transport layer, on the routed
native IP invariant with arbitrary static routes and Redirect state. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native IPv4 refusal leaves the installed Redirect unchanged. -/
theorem v4_refused_keeps_redirect {h h' : StackHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {why : Refused}
    (run : v4.refused (ipMem R MB) h now cast p why = ok h') : redirOf h' = redirOf h := by
  have frame := IpLayerTop.v4_refused_owed (ipMem R MB) h now cast p why
  rw [run, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  rfl

/-- Held-datagram invariant for a completed IPv4 reassembly directly on
`IpNativeRoutedInv` across all `68..65535` device MTUs. `judged` names the host that accepted
it: the configured one, or the one that holds the address the stack takes in. -/
structure V4HeldRouted
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) where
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
  slotV4 : ∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V4 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (ipMem R MB) s.reasm idx = ok unit
  heldOk : v4.held (ipMem R MB) s.host cast unit = ok (some u)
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
    ReasmInv (ipMem R MB) rCfg r' (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r'.count = s.reasm.count → r'.data_max = s.reasm.data_max → r'.holding = r'.count →
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }

/-- Native `Takes.held` on `V4HeldRouted` returns `ok (some hd.u)`. -/
theorem v4_held_routed_held
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q) :
    (ipTakes R MB).held s = ok (some hd.u) := by
  let mem := ipMem R MB
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  have hge_f : ¬ (hd.idx ≥ s.reasm.count) := by have := hd.idxLt; scalar_tac
  obtain ⟨sl, hsl_ok, hsl_eq⟩ := ok_of_spec (Slice.index_usize_spec ss hd.idx (by simpa [Slice.length] using hvl))
  have hss' : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss := hsl.slots_ref
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s = _
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
  rw [hd.holdingEq]
  simp only [hge_f, ↓reduceIte, hss', bind_ok, hsl_ok, hunit']
  rw [hsl_eq, hv4, hcast]; exact hd.heldOk

/-- Native `Holds.release` on `V4HeldRouted`, with the actual native refusal of
the held datagram when the transport layer hands it back. -/
theorem v4_held_routed_release
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldRouted c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (refused : Option (Option Refused)) :
    let qRel : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
    ∃ s' owe,
      (ipTakes R MB).HoldsInst.release s now refused = ok s' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' { qRel with owed := qRel.owed ++ owe } ∧
      s'.host.limit.last = s.host.limit.last ∧ redirOf s'.host = redirOf s.host ∧
      ((refused = none ∨ refused = some none) → s'.host = s.host ∧ owe = []) ∧
      (∀ which, refused = some (some which) →
        s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
        Whole.Step (hostTaking4 c e4 e6 g4 g6 { s.host with now := s'.host.now } (wire hd.unit.val)) ipChoices qRel
          (.handBack4 s'.host.now.val (wire hd.unit.val) (castOf hd.cast)
            (match which with | .Protocol => .noTransport | .Port => .noPort) owe)
          { qRel with owed := qRel.owed ++ owe } ∧
        IpLayerId4.IdsOwe c qRel.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds s'.host) ∧
        (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths →
          RefusedMessage4 (hostTaking4 c e4 e6 g4 g6 { s.host with now := s'.host.now } (wire hd.unit.val)) r4 r6 qRel
            s'.host.now.val (wire hd.unit.val) (castOf hd.cast) s.host.limit4 s'.host.limit4 owe)) := by
  intro qRel
  let mem := ipMem R MB
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt_idx : hd.idx < s.reasm.count := hd.idxLt
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  obtain ⟨r', hrel_post⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hinv_rel : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' } qRel :=
    hd.invAfterRelease r' hrel_post.inv hrel_post.count_eq hrel_post.data_max_eq hrel_post.holding_count
  have hrel_run : ∀ (h_out : StackHost R MB),
      (match refused with
       | none => ok s.host
       | some o => match o with
         | none => ok s.host
         | some which => do
             let (now1, h1) ← Host.tick mem s.host now
             v4.refused mem h1 now1 hd.cast hd.unit which) = ok h_out →
      (ipTakes R MB).HoldsInst.release s now refused = ok { s with host := h_out, reasm := r' } := by
    intro h_out hmatch
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now refused = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt_idx, ↓reduceIte, hslot_ok, bind_ok, hunit']
    cases refused with
    | none =>
      simp only [Result.ok.injEq] at hmatch; subst hmatch
      simp only [hrel_post.ok_eq, bind_ok]
    | some o =>
      cases o with
      | none =>
        simp only [Result.ok.injEq] at hmatch; subst hmatch
        simp only [hrel_post.ok_eq, bind_ok]
      | some which =>
        have hv4_s : (ss.val[hd.idx.val]'hvl_s).key.version = .V4 := hv4
        have hcast_s : (ss.val[hd.idx.val]'hvl_s).cast = hd.cast := hcast
        simp only [hv4_s, hcast_s]
        simp only at hmatch
        rw [hmatch, bind_ok, hrel_post.ok_eq, bind_ok]
  cases refused with
  | none =>
    exact ⟨{ s with reasm := r' }, [], hrel_run s.host rfl, by simpa using hinv_rel, rfl, rfl,
      fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  | some o =>
    cases o with
    | none =>
      exact ⟨{ s with reasm := r' }, [], hrel_run s.host rfl, by simpa using hinv_rel, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
    | some which =>
      obtain ⟨eff, h1, htp⟩ := host_tick_val mem s.host now
      have hh1_eq := htp.host_eq; subst hh1_eq
      have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [htp.eff_val]; exact Nat.max_comm _ _
      have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact le_max_right _ _
      have hnbm : s.host.now.val < U64.max := hinv_rel.nowBelowMax
      have heff_lt : eff.val < U64.max := by rw [heff_val]; omega
      have hinv_t : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff }, reasm := r' } qRel :=
        hinv_rel.with_now heff_ge heff_lt
      obtain ⟨h', owe, href⟩ := native_v4_refused_routed hinv_t eff hd.cast hd.unit which
      have hmatch : (do let (now1, h1) ← Host.tick mem s.host now; v4.refused mem h1 now1 hd.cast hd.unit which) = ok h' := by
        rw [htp.run, bind_ok]; exact href.run
      have hnow_h' : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [href.now_kept]; exact heff_val
      refine ⟨{ s with host := h', reasm := r' }, owe, hrel_run h' hmatch, href.inv, href.limit_last, (v4_refused_keeps_redirect href.run).trans rfl,
        (fun h => by rcases h with h | h <;> cases h), fun w hw => ?_⟩
      injection hw with hw; injection hw with hw; subst hw
      exact ⟨hnow_h', by rw [href.now_kept]; cases which <;> exact href.step,
        href.ids.after (IpLayerId4.hostIds_idle rfl heff_ge),
        fun noStale => by rw [href.now_kept]; exact href.message rfl noStale⟩

#print axioms v4_refused_keeps_redirect
#print axioms v4_held_routed_held
#print axioms v4_held_routed_release

end StackGlue.Poll
