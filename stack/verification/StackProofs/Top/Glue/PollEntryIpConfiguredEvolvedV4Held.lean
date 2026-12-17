import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Deliver
import IpLayer.Lemmas.Reassemble.ReasmUnitMut

/-! Held-datagram invariant and native `held`/`release` proofs for completed
IPv4 reassemblies directly on `IpEvolvedInv` (`V4HeldEvolved`,
`v4_held_evolved_held`, `v4_held_evolved_release`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4HeldEvolvedSection

variable {R MB : Usize}

private abbrev IpTakesEv4 (R MB : Usize) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (StackEffect.Tx.ipMem R MB)

/-- Held-datagram invariant for a completed IPv4 reassembly directly on
`IpEvolvedInv` with live `r4`/`r6` and retained legacy reassemblies/owed frames. -/
structure V4HeldEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) where
  rCfg : HostConfig
  rCfgTimeout : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0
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
  slotV4 : ∀ ss, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V4 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (StackEffect.Tx.ipMem R MB) s.reasm idx = ok unit
  heldOk : v4.held (StackEffect.Tx.ipMem R MB) s.host cast unit = ok (some u)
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
      ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        ∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d))) ∨
    (v4Protocol (wire unit.val) = 1 ∧
      IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
      ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
        ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st)
  transportEq : ∀ pr dg, u = .Upward (.Transport pr dg) →
    wire dg.packet.val = wire unit.val ∧ dg.link = cast
  invAfterRelease : ∀ r',
    ReasmInv (StackEffect.Tx.ipMem R MB) rCfg r' (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r'.count = s.reasm.count → r'.data_max = s.reasm.data_max → r'.holding = r'.count →
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }

/-- Native `Takes.held` on `V4HeldEvolved` returns `ok (some hd.u)`. -/
theorem v4_held_evolved_held
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldEvolved c e4 e6 r4 r6 g4 g6 s q) :
    (IpTakesEv4 R MB).held s = ok (some hd.u) := by
  let mem := StackEffect.Tx.ipMem R MB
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

/-- Native `Holds.release` on `V4HeldEvolved`: frees the held slot, keeps all
other slots and owed frames, and when `refused = some (some which)` ticks
monotonically and runs `v4_refused_evolved` (producing an exact `.handBack4`
step unconditionally). -/
theorem v4_held_evolved_release
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hd : V4HeldEvolved c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (refused : Option (Option Refused))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    let qRel : Whole.State := { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none }
    ∃ s' owe,
      (IpTakesEv4 R MB).HoldsInst.release s now refused = ok s' ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' { qRel with owed := qRel.owed ++ owe } ∧
      s'.host.limit.last = s.host.limit.last ∧
      ((refused = none ∨ refused = some none) → s'.host = s.host ∧ owe = []) ∧
      (∀ which, refused = some (some which) →
        s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qRel
          (.handBack4 s'.host.now.val (wire hd.unit.val) (castOf hd.cast)
            (match which with | .Protocol => .noTransport | .Port => .noPort) owe)
          { qRel with owed := qRel.owed ++ owe }) := by
  intro qRel
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨r', hrel⟩ := reasm_release_spec mem hd.rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ hd.k))) hd.idx hd.k hd.heldInv
  have hinv_rel : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r' } qRel :=
    hd.invAfterRelease r' hrel.inv hrel.count_eq hrel.data_max_eq hrel.holding_count
  obtain ⟨ss, _, hsl⟩ := hd.heldInv.wf.memSlices
  obtain ⟨hvl, hv4, hcast⟩ := hd.slotV4 ss hsl.slots_ref
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm hd.idx hd.heldInv.wf hd.idxLt ss hsl.slots_ref
  have hlt : hd.idx < s.reasm.count := by have := hd.idxLt; scalar_tac
  have hunit' : reasm.Reassembly.unit mem s.reasm hd.idx = ok hd.unit := hd.unitOk
  cases refused with
  | none =>
    refine ⟨{ s with reasm := r' }, [], ?_, by simpa only [List.append_nil] using hinv_rel,
      rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now none = _
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
    rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel.ok_eq]
  | some o =>
    cases o with
    | none =>
      refine ⟨{ s with reasm := r' }, [], ?_, by simpa only [List.append_nil] using hinv_rel,
        rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
      change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some none) = _
      unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
      rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit', hrel.ok_eq]
    | some which =>
      obtain ⟨eff, h1, htp⟩ := host_tick_val mem s.host now
      have hnow_lt : s.host.now.val < U64.max := hinv_rel.nowBelowMax
      have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
        rw [htp.eff_val]; exact Nat.max_comm _ _
      have heff_ge : s.host.now.val ≤ eff.val := by omega
      have heff_lt : eff.val < U64.max := by omega
      have hinv1 : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r' } qRel := by
        rw [htp.host_eq]; exact hinv_rel.with_now heff_ge heff_lt
      obtain ⟨h2, owe, href⟩ := v4_refused_evolved (plain4 := plain4) hinv1 eff hd.cast hd.unit which
      have hnow2 : h2.now = eff := by rw [href.now_kept, htp.host_eq]
      have hrun : (IpTakesEv4 R MB).HoldsInst.release s now (some (some which)) = ok { s with host := h2, reasm := r' } := by
        have hrr : v4.refused mem h1 eff hd.cast hd.unit which = ok h2 := href.run
        change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some which)) = _
        unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
        rw [hd.holdingEq]; simp only [hlt, ↓reduceIte, hslot_ok, bind_ok, hunit']
        rw [hv4, hcast, htp.run, bind_ok]
        change (do
          let h ← v4.refused mem h1 eff hd.cast hd.unit which
          let r ← reasm.Reassembly.release mem s.reasm
          ok { s with host := h, reasm := r }) = _
        rw [hrr, bind_tc_ok, hrel.ok_eq, bind_tc_ok]
      refine ⟨{ s with host := h2, reasm := r' }, owe, hrun, href.inv,
        (by rw [href.limit_last, htp.host_eq]),
        (fun h => by rcases h with h | h <;> cases h),
        fun w hw => ?_⟩
      injection hw with hw; injection hw with hw; subst hw
      exact ⟨by rw [hnow2]; exact heff_val, by rw [hnow2]; cases which <;> exact href.step⟩

end V4HeldEvolvedSection

#print axioms v4_held_evolved_held
#print axioms v4_held_evolved_release

end StackGlue.Poll
