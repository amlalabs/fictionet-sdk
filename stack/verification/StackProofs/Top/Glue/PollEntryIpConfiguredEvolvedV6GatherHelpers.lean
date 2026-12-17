import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Reasm
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedInv
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedEntry

/-! Shared `IpEvolvedInv` helpers for IPv6 fragment gathering (`v6.gather`):
- `FragBody6Evolved`, `V6GatherEvolvedPost`
- `v6_gather_free_drop_evolved`
- `v6_gather_finish_evolved`
- `v6_gather_abandoned_overlap_evolved` -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6G (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

private abbrev IpReasmV6G (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6GatherEvolvedHelpers

variable {R MB : Usize}

/-- What an IPv6 fragment does after `Ip.expire_key` on `IpEvolvedInv`. -/
def FragBody6Evolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (eff : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step wide ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf cast != .unicast) .none) q) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 } ∧
    s'.host.routes4 = s.host.routes4 ∧ s'.host.routes6 = s.host.routes6 ∧ s'.host.last6_until = s.host.last6_until ∧
    ∃ q1 ev1, Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val field ev1 ∧
      Whole.Step wide ipChoices q ev1 q1 ∧
      ((IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧ q1.sent4 = q.sent4) ∨
       (∃ ag qa ev2 sg6 q2, AgedRun6 c e4 e6 g4 g6 t q1 ag qa ∧
         SilentStep6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t s' q qa ev2 sg6 q2 wide))) ∨
  (a = .Held ∧ s'.host.now.val = t ∧
    HostSameCore { s.host with now := eff } { s'.host with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 } ∧
    s'.host.routes4 = s.host.routes4 ∧ s'.host.routes6 = s.host.routes6 ∧ s'.host.last6_until = s.host.last6_until ∧
    ∃ q1 ev1, Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val field ev1 ∧
      Whole.Step wide ipChoices q ev1 q1 ∧
      Nonempty (V6HeldEvolved (times := times) c e4 e6 r4 r6 g4 g6 s' q1 wide) ∧ q1.sent4 = q.sent4)

/-- Full postcondition of `v6.gather` on `IpEvolvedInv`. -/
structure V6GatherEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Prop where
  gather_ok : v6.gather (StackEffect.Tx.ipMem R MB) s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre,
    let eff := if now > s.host.now then now else s.host.now
    ((pre = [] ∧ s1 = s ∧ q0 = q) ∨
      (∃ k_e owe sg6, pre = [IpEvolvedEv.routed (.expireReasm6 eff.val k_e owe) eff.val none sg6] ∧
        (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 eff.val (some gw.bv)) ∧
        Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
          (.expireReasm6 eff.val k_e owe) q0 ∧
        s1.host.now = eff ∧ q0.sent4 = q.sent4)) ∧
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 q0 ∧
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧
    q0.sent4 = q.sent4 ∧
    FragBody6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s1 q0 a s' wide

/-- Freeing a dropped IPv6 reassembly slot preserves `IpEvolvedInv` on the remaining table. -/
theorem v6_gather_free_drop_evolved {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s_o : StackDriven.IpState R MB) (now : U64) (p : Slice U8) (at_f : Usize)
    (heff_lt : (if now > s_o.host.now then now else s_o.host.now).val < U64.max)
    (key : reasm.Key) (hcanon : KeyCanonical key)
    (hkey_eq : keyOf key = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (heff_ge : s.host.now.val ≤ (if now > s_o.host.now then now else s_o.host.now).val)
    (atIdx : Usize) (r0 : IpReasmV6G R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding)
    (hat_lt0 : atIdx.val < r0.count.val) (qr0 : List (Key × Reassembly))
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv0 : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r0 qr0)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
    (hsl0 : ReasmSlices (StackEffect.Tx.ipMem R MB) r0 ss0 bs0)
    (hblen0 : r0.count.val * slotBytesNat r0.data_max.val ≤ bs0.length)
    (hvl0 : atIdx.val < ss0.val.length) (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (kr : Key)
    (hkr : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ kr)),
      e.1 ≠ Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
    (hpw_rest : (q.reasm.filter (fun e => decide (e.1 ≠ kr))).Pairwise (fun a b => a.1 ≠ b.1))
    (hact_qr0 : ∀ i < r0.count.val, ∀ (hilen : i < ss0.val.length),
      (ss0.val[i]'hilen).phase.isActive = true →
        ∃ q0, (keyOf (ss0.val[i]'hilen).key, q0) ∈ qr0 ∧
          SlotMatches (life := life) rCfg r0.data_max.val bs0 i (ss0.val[i]'hilen)
            (keyOf (ss0.val[i]'hilen).key) q0)
    (hqr_act0 : ∀ (k : Key) (q0 : Reassembly), (k, q0) ∈ qr0 →
      ∃ i, ActiveSlotFor (life := life) rCfg r0 ss0 bs0 k q0 i)
    (hmem_rest_iff : ∀ (k0 : Key) (q0 : Reassembly),
      k0 ≠ Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val) →
        ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ q.reasm.filter (fun e => decide (e.1 ≠ kr))))
    (hhold_ne0 : r0.holding.val ≠ atIdx.val) :
    let eff := if now > s_o.host.now then now else s_o.host.now
    let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ kr))
    let host_eff := { s.host with now := eff }
    ∀ (r_x : IpReasmV6G R MB),
      ReasmWfExc (StackEffect.Tx.ipMem R MB) r_x atIdx.val →
      r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
      (∀ (bsx : Slice U8),
        (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
          bsx.length = bs0.length ∧
          ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]?) →
      (∀ (ssx : Slice reasm.Slot),
        (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hssx_len)) →
      ∃ r_f, reasm.Reassembly.free (StackEffect.Tx.ipMem R MB) r_x atIdx = ok r_f ∧
        IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
  intro eff qrRest host_eff r_x hwfx hcntx hdmx hholdx hbsrel hssx_eq
  let mem := StackEffect.Tx.ipMem R MB
  have huniq0 := hsl0.keys_distinct
  obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
  have hssx := hslx.slots_ref; have hbsx := hslx.memory_ref
  obtain ⟨hbsx_len, hbsx_ot⟩ := hbsrel bsx hbsx
  obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
  have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
      ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
        r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
        (∀ (i : Nat) (hi : i < r_x.count.val),
          SlotWfExc atIdx.val r_x.data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
        (∀ (i : Nat) (hi : i < r_x.count.val), i ≠ atIdx.val →
          ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = r_x.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r_x.count.val) (hj : j < r_x.count.val), i ≠ j →
          (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
        (∀ (i : Nat), i < r_x.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
          (ss1.val[i]'hilen).phase.isActive = true →
            ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
              SlotMatches (life := life) rCfg r_x.data_max.val bs1 i (ss1.val[i]'hilen)
                (keyOf (ss1.val[i]'hilen).key) q0) ∧
        (∀ k0 q0, (k0, q0) ∈ qrRest →
          ∃ (i : Nat), i < r_x.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
            (ss1.val[i]'hilen).phase.isActive = true ∧
            SlotMatches (life := life) rCfg r_x.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
    refine ⟨ssx, bsx, hssx, hbsx, hslx.count_le, hslx.memory_fit, hslx.slot_wf,
      fun i hi _ => hslx.held_iff i hi, hslx.keys_distinct, ?_, ?_⟩
    · intro i hi hilen hne hact; rw [hcntx] at hi
      have hilen0 : i < ss0.val.length := Nat.lt_of_lt_of_eq hilen hssx_len
      have hsi_eq := hssx_ne i hilen hne
      rw [hsi_eq] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hilen0 hact
      have hkne : keyOf (ss0.val[i]'hilen0).key ≠
          Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val) := by
        intro heq
        exact huniq0 i atIdx.val hi hat_lt0 hne hact (by rw [hgath0]; rfl)
          (keyOf_inj hmt0.keyCanon (by rw [hkey0]; exact hcanon) (heq.trans (by rw [hkey0, hkey_eq])))
      refine ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, ?_⟩
      rw [hdmx]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0
    · intro k0 q0 hm0
      have hkne := hkr (k0, q0) hm0
      obtain ⟨i, hi, hilen0, hact0, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff _ _ hkne).mpr hm0)
      have hne : i ≠ atIdx.val := fun heq => hkne (by subst heq; exact hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilenx : i < ssx.val.length := Nat.lt_of_lt_of_eq hilen0 hssx_len.symm
      have hsi_eq := hssx_ne i hilenx hne
      refine ⟨i, by rw [hcntx]; exact hi, hilenx, hne, by rw [hsi_eq]; exact hact0, ?_⟩
      rw [hdmx, hsi_eq]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0
  obtain ⟨r_f, hfp⟩ := reasm_free_other_exc_spec mem rCfg r_x qrRest atIdx hwfx.laws
    hwfx.dataMaxBound hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0)
    (by rw [hholdx]; exact hhold_ne0) hpw_rest hslices
  have hinv_eff := hinv.with_now heff_ge heff_lt
  exact ⟨r_f, hfp.ok_eq, hinv_eff.with_reasm_eq r_f qrRest (hto_eq.filter _).own hfp.inv
    ((hfp.count_eq.trans hcntx).trans hcnt0) ((hfp.data_max_eq.trans hdmx).trans hdm0)
    ((hfp.holding_eq.trans hholdx).trans hhold0)
    (fun k0 r0' hm0 => hinv.sound k0 r0' (List.mem_filter.mp hm0).1)
    (fun s0 d0 p0 i0 r0' hm0 => hinv.v4Live s0 d0 p0 i0 r0' (List.mem_filter.mp hm0).1)⟩

/-- Shared tail of `v6.gather` on `IpEvolvedInv`: run `complete` and (when complete)
`v6.reassembled`. -/
structure GatherFinishEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (eff : U64) (t : Nat) (k : Key) (r_new : Reassembly)
    (s : StackDriven.IpState R MB) (atIdx : Usize) (r_cur : IpReasmV6G R MB)
    (q1 : Whole.State) (host_eff : IpHostV6G R MB)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete (StackEffect.Tx.ipMem R MB) r_cur atIdx
    if b4 then v6.reassembled (StackEffect.Tx.ipMem R MB) { s with host := host_eff, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_cur } : StackDriven.IpState R MB))) = ok (a, s')
  core : HostSameCore host_eff { s'.host with pmtu6 := host_eff.pmtu6, has_pmtu6 := host_eff.has_pmtu6 }
  routes4 : s'.host.routes4 = host_eff.routes4
  routes6 : s'.host.routes6 = host_eff.routes6
  last6_until : s'.host.last6_until = host_eff.last6_until
  outcome : ((a = .Done ∧
     ((IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
       (¬ ∃ n z, Finished r_new n z) ∧ q1.sent4 = q.sent4) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ag qa ev2 sg6 q2, AgedRun6 c e4 e6 g4 g6 t { q1 with held := some k } ag qa ∧
        SilentStep6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t s' q qa ev2 sg6 q2 wide))) ∨
    (a = .Held ∧ Nonempty (V6HeldEvolved (times := times) c e4 e6 r4 r6 g4 g6 s' { q1 with held := some k } wide) ∧ q1.sent4 = q.sent4))

theorem v6_gather_finish_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress} (fits : taken.Fits6 e6)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i) (r_new : Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : IpReasmV6G R MB)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State) (kr : Key)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] })
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv_c : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧ (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (life := life) rCfg r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff := { s.host with now := eff }
    ∃ a s', GatherFinishEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 q eff t k r_new s atIdx r_cur q1 host_eff a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  intro host_eff; subst hq1_eq
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  have hssc := hslc.slots_ref; have hbsc := hslc.memory_ref
  have hblenc := hslc.memory_fit; have hswfsc := hslc.slot_wf
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := hinv.with_now heff_ge heff_lt
  have joined : times.Reads life (q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)]) :=
    (hto_eq.filter _).join hinv.within hk_v6 r_new
  have hinv_q1 : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] } :=
    hinv_eff.with_reasm_eq r_cur _ joined.own hrinv_c hcnt_c hdm_c hhold_c
      (fun k0 r0 hm0 => by
        simp only [List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · exact hinv.sound k0 r0 (List.mem_filter.mp hm_r).1
        · rw [(Prod.mk.inj hpair).2]; exact IpLayerSound.sound_of_slot hmatch_c hgath_c (hswfsc atIdx.val hat_lt))
      (fun s0 d0 p0 i0 r0 hm0 => by
        simp only [List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · exact hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
        · exfalso; have hk0_eq : Key.v4 s0 d0 p0 i0 = k := (Prod.mk.inj hpair).1
          obtain ⟨_, _, _, hk6⟩ := hk_v6; rw [hk6] at hk0_eq; cases hk0_eq)
  have hinv6_q1 : ReasmV6Inv (hostOf c e4 e6 g4 g6)
      (q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)]) := by
    intro k0 r0 hm0 hk0
    simp only [List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · exact hinv6 k0 r0 (List.mem_filter.mp hm_r).1 hk0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hzok_new, hpos_new, hkey_new⟩
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hssc, Result.ok.injEq] at hssx; subst hssx; rw [hgath_c]; intro hc; cases hc
  obtain ⟨_, b4, hcomp, hb4_iff⟩ := reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hssc hbsc
  cases b4 with
  | false =>
    have hunf_new : ¬ ∃ n z, Finished r_new n z :=
      reasm_incomplete_unfinished hmatch_c hgath_c hrinv_c.wf.dataMaxAligned
        (fun htne => by
          rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
          · exact absurd hu htne
          · exact hle)
        (fun hc => absurd (hb4_iff.mpr hc) (by simp))
    exact ⟨.Done, { s with host := host_eff, reasm := r_cur },
      { run_ok := v6_step_bind hcomp rfl, core := hostSameCore_refl host_eff
        routes4 := rfl, routes6 := rfl, last6_until := rfl
        outcome := Or.inl ⟨rfl, Or.inl ⟨hinv_q1, hinv6_q1, hunf_new, rfl⟩⟩ }⟩
  | true =>
    obtain ⟨hhd_ne, htot_ne_c, hall_c⟩ := hb4_iff.mp rfl
    have htot_le_c : (ssc.val[atIdx.val]'hvlc).total.val ≤ r_cur.data_max.val := by
      rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
      · exact absurd hu htot_ne_c
      · exact hle
    have hblen_c : slotBase r_cur.data_max.val (atIdx.val + 1) ≤ bsc.val.length := by
      simp only [Slice.length] at hblenc; exact Nat.le_trans (Nat.mul_le_mul_right _ hat_lt) hblenc
    obtain ⟨z_fin, hfin_c, hreasm_c⟩ :=
      reasm_complete_rfc hmatch_c hgath_c hrinv_c.wf.dataMaxAligned hblen_c hhd_ne htot_ne_c htot_le_c hall_c
    obtain ⟨a', s', hre⟩ :=
      v6_reassembled_taking { s with host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] } fits
        hinv_q1 hinv6_q1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) joined hrinv_c hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2)
        (hkey_new z_fin hfin_c.2.2)
    refine ⟨a', s',
      { run_ok := by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact hre.reassembled_ok
        core := hre.core, routes4 := hre.routes4, routes6 := hre.routes6, last6_until := hre.last6_until
        outcome := ?_ }⟩
    rcases hre.outcome with ⟨rfl, hhd_d⟩ | ⟨rfl, ag, qa, ev2, sg6, q2, hag, hsilent⟩
    · exact Or.inr ⟨rfl, hhd_d, rfl⟩
    · rw [heff_val] at hag hsilent
      exact Or.inl ⟨rfl, Or.inr ⟨⟨_, z_fin, hfin_c⟩, ag, qa, ev2, sg6, q2, hag,
        { not_reconfig := hsilent.not_reconfig, route_ok := hsilent.route_ok, takes := hsilent.takes
          below := hsilent.below, above := hsilent.above, up := hsilent.up, down := hsilent.down
          time := hsilent.time, time_if_routed := hsilent.time_if_routed
          inv := hsilent.inv, table := hsilent.table, sent4_eq := hsilent.sent4_eq
          reasm6_end := hsilent.reasm6_end }⟩⟩

/-- The same with nothing taken in. -/
theorem v6_gather_finish_evolved {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i) (r_new : Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : IpReasmV6G R MB)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State) (kr : Key)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] })
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv_c : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧ (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (life := life) rCfg r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff := { s.host with now := eff }
    ∃ a s', GatherFinishEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 q eff t k r_new s atIdx r_cur q1 host_eff a s' := by
  have law := v6_gather_finish_taking (TakenAddress.fits6_none e6)
    s q hinv hinv6 eff t heff_val heff_ge heff_lt key hkv6 k hk_v6 r_new hzok_new
    (by rw [hostConfigTaking_none]; exact headerAdmitted) hpos_new hkey_new atIdx r_cur hat_lt hcnt_c hdm_c hhold_c
    q1 kr hq1_eq hto_eq hrinv_c hslot_c
  rwa [hostConfigTaking_none] at law

/-- Abandoning an overlapping IPv6 fragment preserves `IpEvolvedInv` and `ReasmV6Inv`. -/
theorem v6_gather_abandoned_overlap_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress}
    (s_o : StackDriven.IpState R MB) (q_o : Whole.State)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (eff : U64) (key : reasm.Key) (k : Key)
    (key_kind : k = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
    (heff_val : eff.val = t) (heff_lt : eff.val < U64.max)
    (hcanon : KeyCanonical key) (hkey_eq : keyOf key = k)
    (s : StackDriven.IpState R MB) (q : Whole.State) (qrRest : List (Key × Reassembly))
    (hrest : qrRest = q.reasm.filter (fun e => decide (e.1 ≠ k)))
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (fin : (∃ a s', v6.gather (StackEffect.Tx.ipMem R MB) s_o now cast p h at_f = ok (a, s') ∧
        FragBody6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s q a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) →
      ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken))
    (atIdx : Usize) (r0 : IpReasmV6G R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding)
    (hat_lt0 : atIdx.val < r0.count.val) (qr0 : List (Key × Reassembly))
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv0 : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r0 qr0)
    (hqr0_cases : (qr0 = q.reasm ∧ ∃ entry, (keyOf key, entry) ∈ q.reasm ∧ entry.abandoned = false) ∨
      (∀ entry : Reassembly, (keyOf key, entry) ∉ q.reasm) ∧
        qr0 = q.reasm ++ [(keyOf key, { first := eff.val, fragments := [], last := none, zero := none, abandoned := false })])
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
    (hss0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length) (q_base : Reassembly)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key) (hmem0 : (keyOf key, q_base) ∈ qr0)
    (hmatch0 : SlotMatches (life := life) rCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) (keyOf key) q_base)
    (g : Fragment) (hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest)
    (r_next : Reassembly) (hnext_abandoned : r_next = { q_base with abandoned := true })
    (hstep1 : (¬ ∃ n z, Finished r_next n z) →
      Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q (.frag6 t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val h.field.val)
        { q with reasm := qrRest ++ [(k, r_next)] })
    (hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hqbase_key : ∀ z, q_base.zero = some z → ∀ source destination ident,
      k = Key.v6 source destination ident → destination6 z.header = destination)
    (hmk_rinv : ∀ (r_cur : IpReasmV6G R MB) (ssc : Slice reasm.Slot) (bsc : Slice U8),
      ReasmWf (StackEffect.Tx.ipMem R MB) r_cur →
      r_cur.count = r0.count → r_cur.data_max = r0.data_max → r_cur.earliest = r0.earliest →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
      (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
      (∀ (h_1 : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'h_1).phase.isActive = true ∧ (ssc.val[atIdx.val]'h_1).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
        (ssc.val[atIdx.val]'h_1).key = key ∧
        SlotMatches (life := life) rCfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h_1) k r_next) →
      (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
        bsc.val[pos]? = bs0.val[pos]?) →
      ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r_cur (qrRest ++ [(k, r_next)]))
    (overlap_run : ∀ r, reasm.Reassembly.abandon (StackEffect.Tx.ipMem R MB) r0 atIdx = ok r →
      v6.gather (StackEffect.Tx.ipMem R MB) s_o now cast p h at_f =
        ok (.Done, { s with host := { s.host with now := eff }, reasm := r }))
    (hgath_fn0 : ∀ ss, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
      ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering)
    (hov : ∃ h0 ∈ q_base.fragments, Overlap g h0) :
    ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_next)] }
  let host_eff := { s.host with now := eff }
  have hbase_present : (k, q_base) ∈ q.reasm := by
    rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
    · rwa [hkey_eq] at hmem0
    · exfalso; obtain ⟨_, member, _⟩ := hov
      rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
      rcases hmem0 with member | newEntry
      · exact hnot_in q_base member
      · rw [(Prod.mk.inj newEntry).2] at member; cases member
  have hsound_next : IpLayerRuns.Sound r_next := by
    rw [hnext_abandoned]; have orig := hinv.sound k q_base hbase_present
    exact ⟨orig.ecn, orig.within_known_end, orig.within_final_fragment⟩
  have hnfin_next : ¬ ∃ n z', Finished r_next n z' := by
    rw [hnext_abandoned]; intro ⟨n, z', hfin⟩; exact hunfq (k, q_base) hbase_present ⟨n, z', hfin⟩
  have hact0 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase.isActive = true := by
    intro ssx hssx h0; rw [hgath_fn0 ssx hssx h0]; rfl
  obtain ⟨r4', habandon_post⟩ := reasm_abandon_wf_spec mem r0 atIdx hrinv0.wf hat_lt0 hact0
  obtain ⟨ss4, bs4, hsl4⟩ := habandon_post.wf.memSlices
  have hbs4_eq : bs4 = bs0 := by
    have := hsl4.memory_ref; rw [habandon_post.memory_eq, hbs0, Result.ok.injEq] at this; exact this.symm
  subst bs4
  obtain ⟨hss4_len, hss4_at⟩ := habandon_post.slots_after ss0 ss4 hss0 hsl4.slots_ref
  have hss4_set := hss4_at hvl0
  have hvl4 : atIdx.val < ss4.val.length := by change atIdx.val < ss4.length; rw [hss4_len]; exact hvl0
  have hsl4_eq : ss4.val[atIdx.val]'hvl4 = { ss0.val[atIdx.val]'hvl0 with phase := .Abandoned } := by
    simp only [hss4_set, List.getElem_set_self]
  have hmatch4 : SlotMatches (life := life) rCfg r0.data_max.val bs0 atIdx.val (ss4.val[atIdx.val]'hvl4) k r_next := by
    rw [hsl4_eq, hnext_abandoned]
    exact
      { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
        keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
        phaseMatch := Or.inr ⟨rfl, rfl⟩
        deadlineEq := by rw [← hkey_eq]; exact hmatch0.deadlineEq
        firstEq := hmatch0.firstEq, timeoutEq := by rw [← hkey_eq]; exact hmatch0.timeoutEq
        lastWitness := (fun hc => by cases hc), gathering := fun hc => by cases hc }
  have hrinv4 : ReasmInv (life := life) mem rCfg r4' q1.reasm :=
    hmk_rinv r4' ss4 bs0 habandon_post.wf habandon_post.count_eq habandon_post.data_max_eq
      habandon_post.earliest_eq hsl4.slots_ref hsl4.memory_ref hss4_len rfl
      (fun i hi hne => by simp only [hss4_set, List.getElem_set_ne (Ne.symm hne)])
      (fun _ => ⟨by rw [hsl4_eq]; rfl, by rw [hsl4_eq], by rw [hsl4_eq]; exact hkey0, hmatch4⟩)
      (fun _ _ _ _ _ => rfl)
  have hinv_eff := hinv.with_now heff_ge heff_lt
  have joined : times.Reads life q1.reasm := by
    show times.Reads life (qrRest ++ [(k, r_next)])
    rw [hrest]; exact (hto_eq.filter _).join hinv.within ⟨_, _, _, key_kind⟩ r_next
  have hinv4 : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r4' } q1 :=
    hinv_eff.with_reasm_eq r4' q1.reasm joined.own hrinv4 (habandon_post.count_eq.trans hcnt0)
      (habandon_post.data_max_eq.trans hdm0) (habandon_post.holding_eq.trans hhold0)
      (fun k0 r0' hm0 => by
        simp only [q1, List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · rw [hrest] at hm_r; exact hinv.sound k0 r0' (List.mem_filter.mp hm_r).1
        · rw [(Prod.mk.inj hpair).2]; exact hsound_next)
      (fun s0 d0 p0 i0 r0' hm0 => by
        simp only [q1, List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · rw [hrest] at hm_r; exact hinv.v4Live s0 d0 p0 i0 r0' (List.mem_filter.mp hm_r).1
        · exfalso; have hk0_eq := (Prod.mk.inj hpair).1; rw [key_kind] at hk0_eq; cases hk0_eq)
  have hinv6_4 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm := by
    intro k0 r0' hm0 hk0
    simp only [q1, List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · exact hinv6_rest k0 r0' hm_r hk0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rw [hnext_abandoned]; exact ⟨hqbase_zok, hqbase_pos, hqbase_key⟩
  exact fin ⟨.Done, { s with host := host_eff, reasm := r4' }, overlap_run r4' habandon_post.ok_eq,
    Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, rfl, rfl, rfl,
      q1, _, Or.inl rfl, hstep1 hnfin_next, Or.inl ⟨hinv4, hinv6_4, rfl⟩⟩)⟩

end V6GatherEvolvedHelpers

section V6GatherCfgHelpers

variable {R MB : Usize}

/-- For any IPv6 slot, `SlotMatches` depends on `cfg` only through `timeout`. -/
theorem slotMatches_v6_cfg
    {cfg₁ cfg₂ : HostConfig} {life₁ life₂ : Key → Nat}
    {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot} {k : Key} {r : Reassembly}
    (hto : life₁ k = life₂ k)
    (hv6 : sl.key.version = .V6)
    (hm : SlotMatches (life := life₁) cfg₁ dataMax bs i sl k r) :
    SlotMatches (life := life₂) cfg₂ dataMax bs i sl k r where
  keyEq := hm.keyEq
  keyCanon := hm.keyCanon
  phaseMatch := hm.phaseMatch
  deadlineEq := by rw [← hto]; exact hm.deadlineEq
  firstEq := hm.firstEq
  timeoutEq := by rw [← hto]; exact hm.timeoutEq
  lastWitness := hm.lastWitness
  gathering hg :=
    let g := hm.gathering hg
    { reach_eq := g.reach_eq, total_last := g.total_last, ecn_eq := g.ecn_eq
      ecn_no_mix := g.ecn_no_mix, fragments_ok := g.fragments_ok
      blocks_marked := g.blocks_marked, data_held := g.data_held
      head_zero_iff := g.head_zero_iff, zero_source_route := g.zero_source_route
      zero_kept := fun z hz => by
        obtain ⟨h1, h2, h3, h4⟩ := g.zero_kept z hz
        refine ⟨h1, h2, h3, ?_⟩
        rw [hv6] at h4 ⊢; exact h4 }

/-- Build `ReasmInv` after updating active slot `atIdx` for any `rCfg : HostConfig`. -/
theorem v6_gather_reasm_inv_cfg
    (rCfg : HostConfig) {life : Key → Nat} (atIdx : Usize) (r0 r_cur : IpReasmV6G R MB)
    (qr0 qrRest : List (Key × Reassembly))
    (key : reasm.Key) (k : Key) (r_next : Reassembly)
    (ss0 ssc : Slice reasm.Slot) (bs0 bsc : Slice U8)
    (hat_lt0 : atIdx.val < r0.count.val)
    (hrinv0 : ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r0 qr0)
    (hss0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length)
    (hgath0 : (ss0.val[atIdx.val]'hvl0).phase = .Gathering)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
    (hcanon : KeyCanonical key) (hkey_eq : keyOf key = k)
    (hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest))
    (hrest_ne : ∀ e ∈ qrRest, e.1 ≠ k)
    (hpw1 : (qrRest ++ [(k, r_next)]).Pairwise (fun a b => a.1 ≠ b.1))
    (hwf_c : ReasmWf (StackEffect.Tx.ipMem R MB) r_cur)
    (hcnt_c : r_cur.count = r0.count) (hdm_c : r_cur.data_max = r0.data_max)
    (hearl_c : r_cur.earliest = r0.earliest)
    (hssc : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc)
    (hbsc : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc)
    (hsscl : ssc.length = ss0.length) (hbscl : bsc.length = bs0.length)
    (hother_s : ∀ i (hi : i < ssc.val.length), i ≠ atIdx.val →
      ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega))
    (hat_c : ∀ (h : atIdx.val < ssc.val.length),
      (ssc.val[atIdx.val]'h).phase.isActive = true ∧
      (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
      (ssc.val[atIdx.val]'h).key = key ∧
      SlotMatches (life := life) rCfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_next)
    (hother_b : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
      pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) :
    ReasmInv (life := life) (StackEffect.Tx.ipMem R MB) rCfg r_cur (qrRest ++ [(k, r_next)]) := by
  obtain ⟨ss0', bs0', hsl0⟩ := hrinv0.wf.memSlices
  have hs0' := hsl0.slots_ref; rw [hss0, Result.ok.injEq] at hs0'; subst ss0'
  have hb0' := hsl0.memory_ref; rw [hbs0, Result.ok.injEq] at hb0'; subst bs0'
  obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
  refine ⟨hwf_c, hpw1, fun ss1 bs1 hss1 hbs1 => ?_⟩
  rw [hssc, Result.ok.injEq] at hss1; subst hss1
  rw [hbsc, Result.ok.injEq] at hbs1; subst hbs1
  have hvl_c : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  have hcnt0_le := hsl0.count_le; have hblen0 := hsl0.memory_fit
  have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
    rw [hearl_c, hcnt_c, hearl0]
    have htake_eq : ssc.val.take r0.count.val =
        (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvl_c) := by
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_set]
        have hl : ssc.val.length = ss0.val.length := by simpa [Slice.length] using hsscl
        rw [hl]) fun i hi1 hi2 => ?_
      have hi_lt : i < r0.count.val := by rw [List.length_take] at hi1; omega
      have hi_ssc : i < ssc.val.length := by simp only [Slice.length] at hsscl hcnt0_le; omega
      simp only [List.getElem_take, List.getElem_set]
      by_cases heq : atIdx.val = i
      · subst heq; simp only [↓reduceIte]
      · simp only [heq, ↓reduceIte]; exact hother_s i hi_ssc (Ne.symm heq)
    have hlt_take : atIdx.val < (ss0.val.take r0.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega
    obtain ⟨hp, hd, _, _⟩ := hat_c hvl_c
    rw [htake_eq]
    exact (minWake_set_same_wake (ss0.val.take r0.count.val) atIdx.val (ssc.val[atIdx.val]'hvl_c) hlt_take
      (by simp only [List.getElem_take, slotWakeOpt, hp, hgath0, hd]; rfl)).symm
  refine ⟨hearl_eq, ?_, ?_⟩
  · intro i hi hilen hact; rw [hcnt_c] at hi
    by_cases heq : i = atIdx.val
    · subst heq; obtain ⟨_, _, hk_c, hmt_c⟩ := hat_c hilen
      refine ⟨r_next, by rw [hk_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
      rw [hdm_c, hk_c, hkey_eq]; exact hmt_c
    · have hi0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
      have hsi := hother_s i hilen heq; rw [hsi] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hi0 hact
      have hkne : keyOf (ss0.val[i]'hi0).key ≠ k := by
        intro hk
        exact hsl0.keys_distinct i atIdx.val hi hat_lt0 heq hact (by rw [hgath0]; rfl)
          (keyOf_inj hmt0.keyCanon (by rw [hkey0]; exact hcanon) (hk.trans (by rw [hkey0, hkey_eq])))
      refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
      rw [hdm_c]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i heq) hmt0
  · intro k0 q0 hm0; simp only [List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · have hkne := hrest_ne (k0, q0) hm_r
      obtain ⟨i, hi, hi0, hact0, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
      have hne : i ≠ atIdx.val := fun heq => hkne (by subst heq; exact hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hil : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
      have hsi := hother_s i hil hne
      refine ⟨i, by rw [hcnt_c]; exact hi, hil, by rw [hsi]; exact hact0, ?_⟩
      rw [hdm_c, hsi]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hother_b i hne) hmt0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hp, _, _, hmt_c⟩ := hat_c hvl_c
      exact ⟨atIdx.val, by rw [hcnt_c]; exact hat_lt0, hvl_c, hp, by rw [hdm_c]; exact hmt_c⟩

end V6GatherCfgHelpers

#print axioms v6_gather_free_drop_evolved
#print axioms v6_gather_finish_taking
#print axioms v6_gather_finish_evolved
#print axioms v6_gather_abandoned_overlap_taking
#print axioms slotMatches_v6_cfg
#print axioms v6_gather_reasm_inv_cfg

end StackGlue.Poll
