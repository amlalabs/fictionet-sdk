import IpLayer.Lemmas.V4.Arrive.V4FragmentKeepZero
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Inv.Reasm.FrameTactic

/-! # IP layer proofs: an IPv4 fragment's reassembly slot

This file: `V4FragmentAfterPre`, `V4FragmentPost` and `FragmentRun4` (what `v4.fragment` gives),
and the slot facts the proof of `v4_fragment_spec` uses: `v4_fragment_free_drop` (freeing the
slot), `v4_fragment_past_last_drops` (a fragment past the known last one drops the reassembly),
`v4_fragment_new_fragments`, `v4_fragment_reasm_inv` and `v4_fragment_slot_matches` (the slot
after the new piece is written). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- The state `s1`, `q0` the events `pre` (an expired reassembly of the fragment's key) leave
before the IPv4 fragment `p` arrives, and what its arrival then does, ending in `a` and `s'`. -/
structure V4FragmentAfterPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  arrival_pre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  sent4 : q0.sent4 = q.sent4
  errors6 : q0.errors6 = q.errors6
  limit_last : s1.host.limit.last = s.host.limit.last
  body : FragBody mem c e4 e6 g4 g6 t link p s1 q0 a s'

/-- What `v4.fragment` does with the IPv4 fragment `p`: its run to the arrival `a` and state `s'`,
and the events before it and what it refines. -/
structure V4FragmentPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.fragment mem s now link p = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  after_pre : ∃ s1 q0 pre, V4FragmentAfterPre mem c e4 e6 g4 g6 s q t link p a s' s1 q0 pre

/-- A run of `v4.fragment` from `s_o` to the arrival `a` and state `s'`, keeping the limit's last
time of `s`, and what it does from `s`, `q` (`FragBody`). -/
structure FragmentRun4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.fragment mem s_o now link p = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  body : FragBody mem c e4 e6 g4 g6 t link p s q a s'


/-- Freeing slot `atIdx` of any `r_x` whose memory, and whose slots other than `atIdx`, are those
of `r0` gives the IP invariant for `{ q with reasm := qrRest }`. -/
theorem v4_fragment_free_drop
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config)
    (e4 : List Cidr4)
    (e6 : List Cidr6)
    (g4 : List U32)
    (g6 : List U128)
    (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (now : U64)
    (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (htl_le : UScalar.val h.total_len ≤ p.length) :
    let eff : U64 := if now > s_o.host.now then now else s_o.host.now;
    ∀ (heff_lt : UScalar.val eff < U64.max),
    let key : reasm.Key :=
        { source := core.convert.num.FromU128U32.from h.source,
          destination := core.convert.num.FromU128U32.from h.destination,
          id := core.convert.num.FromU32U16.from h.identification,
          version := .V4, protocol := h.protocol };
    ∀ (hcanon : KeyCanonical key),
    ∀ (hkey_eq : keyOf key = Host.key4 (wire p.val)),
    ∀ (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (q : State),
    ∀ (hinv : IpInv mem c e4 e6 g4 g6 s q),
    ∀ (hcntx : s.reasm.count = s_o.reasm.count),
    ∀ (hdmx : s.reasm.data_max = s_o.reasm.data_max),
    ∀ (hholdx : s.reasm.holding = s_o.reasm.holding),
    ∀ (heff_ge : s.host.now.val ≤ eff.val),
    ∀ (atIdx : Usize),
    ∀ (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hcnt0 : r0.count = s.reasm.count),
    ∀ (hdm0 : r0.data_max = s.reasm.data_max),
    ∀ (hhold0 : r0.holding = s.reasm.holding),
    ∀ (hat_lt0 : atIdx.val < r0.count.val),
    ∀ (qr0 : List (Key × Reassembly)),
    ∀ (ss0 : Slice reasm.Slot),
    ∀ (bs0 : Slice U8),
    ∀ (hbs0 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0),
    ∀ (hcnt0_le : UScalar.val r0.count ≤ ss0.length),
    ∀ (hblen0 : UScalar.val r0.count * slotBytesNat (UScalar.val r0.data_max) ≤ bs0.length),
    ∀ (huniq0 : ∀ (i j : ℕ) (hi : i < UScalar.val r0.count) (hj : j < UScalar.val r0.count),
          i ≠ j → (ss0.val[i]'(by simp only [Slice.length] at hcnt0_le; omega)).phase.isActive = true →
          (ss0.val[j]'(by simp only [Slice.length] at hcnt0_le; omega)).phase.isActive = true →
          (ss0.val[i]'(by simp only [Slice.length] at hcnt0_le; omega)).key ≠
          (ss0.val[j]'(by simp only [Slice.length] at hcnt0_le; omega)).key),
    ∀ (hvl0 : UScalar.val atIdx < ss0.val.length),
    ∀ (hgath0 : ss0.val[UScalar.val atIdx].phase = reasm.Phase.Gathering),
    ∀ (hkey0 : ss0.val[UScalar.val atIdx].key = key),
    let k := Host.key4 (wire p.val);
    let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k));
    ∀ (hpw_rest : qrRest.Pairwise (fun (a b : Key × Reassembly) => a.1 ≠ b.1)),
    ∀ (hact_qr0 : ∀ i < UScalar.val r0.count,
          ∀ (hilen : i < ss0.val.length),
            ss0.val[i].phase.isActive = true →
              ∃ q,
                (keyOf ss0.val[i].key, q) ∈ qr0 ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) (UScalar.val r0.data_max) bs0 i ss0.val[i] (keyOf ss0.val[i].key) q),
    ∀ (hqr_act0 : ∀ (k : Key) (q : Reassembly), (k, q) ∈ qr0 → ∃ i, ActiveSlotFor (hostOf c e4 e6 g4 g6) r0 ss0 bs0 k q i),
    ∀ (hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest)),
    ∀ (hhold_ne0 : r0.holding.val ≠ atIdx.val),
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff };
    ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        ReasmWf mem r_x → r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
        r_x.memory = r0.memory →
        (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) →
        ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
          IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
  intro eff heff_lt key hcanon hkey_eq s q hinv hcntx hdmx hholdx heff_ge atIdx r0 hcnt0 hdm0
    hhold0 hat_lt0 qr0 ss0 bs0 hbs0 hcnt0_le hblen0 huniq0 hvl0 hgath0 hkey0 k qrRest hpw_rest
    hact_qr0 hqr_act0 hmem_rest_iff hhold_ne0 host_eff r_x hwfx hcntx hdmx hholdx hmemx hssx_eq
  obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
  have hssx := hslx.slots_ref
  have hbsx := hslx.memory_ref
  have hcntx_le := hslx.count_le
  have hblenx := hslx.memory_fit
  have hswfsx := hslx.slot_wf
  have hheldx := hslx.held_iff
  have huniqx := hslx.keys_distinct
  have hbsx_eq : bsx = bs0 := by rw [hmemx, hbs0, Result.ok.injEq] at hbsx; exact hbsx.symm
  subst bsx
  obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
  have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
      ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
        r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
        (∀ (i : Nat) (hi : i < r_x.count.val),
          SlotWf r_x.data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
        (∀ (i : Nat) (hi : i < r_x.count.val), i ≠ atIdx.val →
          ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = r_x.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r_x.count.val) (hj : j < r_x.count.val),
          i ≠ j →
          (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
          (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
        (∀ (i : Nat), i < r_x.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
          (ss1.val[i]'hilen).phase.isActive = true →
            ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen)
                (keyOf (ss1.val[i]'hilen).key) q0) ∧
        (∀ k0 q0, (k0, q0) ∈ qrRest →
          ∃ (i : Nat), i < r_x.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
            (ss1.val[i]'hilen).phase.isActive = true ∧
            SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
    refine ⟨ssx, bs0, hssx, hbsx, hcntx_le, hblenx, hswfsx, fun i hi _ => hheldx i hi, huniqx, ?_, ?_⟩
    · intro i hi hilen hne hact
      have hi0 : i < r0.count.val := by rw [← hcntx]; exact hi
      have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hssx_len; omega
      rw [hssx_ne i hilen hne] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi0 hilen0 hact
      have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
        intro heq
        have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
        exact huniq0 i atIdx.val hi0 hat_lt0 hne hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
      exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by rw [hdmx]; exact hmt0⟩
    · intro k0 q0 hm0
      have hkne : k0 ≠ k := (List.mem_filter.mp hm0).2 |> of_decide_eq_true
      obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
      have hne : i ≠ atIdx.val := by
        intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilenx : i < ssx.val.length := by simp only [Slice.length] at hssx_len; omega
      refine ⟨i, by rw [hcntx]; exact hi, hilenx, hne, by rw [hssx_ne i hilenx hne]; exact hact,
        by rw [hssx_ne i hilenx hne, hdmx]; exact hmt0⟩
  obtain ⟨r_f, hfree_post⟩ :=
    reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
      hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0)
      hpw_rest hslices
  have hfree := hfree_post.ok_eq
  have hrinv_f := hfree_post.inv
  have hcf := hfree_post.count_eq
  have hdf := hfree_post.data_max_eq
  have hhf := hfree_post.holding_eq
  have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
  refine ⟨r_f, hfree,
    { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
      pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
      groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
      last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
      reasm := hrinv_f,
      reasmV4Ok := fun k0 r0 hm0 hv40 => hinv_eff.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
      owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
      owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
      limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
      sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
      holdNone := by
        show r_f.holding = r_f.count
        rw [hhf, hcf, hholdx, hcntx, hhold0, hcnt0]; exact hinv.holdNone,
      defaults := hinv_eff.defaults,
      frozen := hinv_eff.frozen_of rfl rfl (hcf.trans (hcntx.trans hcnt0)) rfl (hdf.trans (hdmx.trans hdm0)),
      sound := fun k0 r0 hm0 => hinv_eff.sound k0 r0 (List.mem_filter.mp hm0).1,
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1, pmtu := hinv_eff.pmtu,
      pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4 }⟩

/-- `v4.fragment` when `ends` refuses the fragment (it reaches past the known last
fragment): the slot is freed and the reassembly dropped. -/
theorem v4_fragment_past_last_drops
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config)
    (e4 : List Cidr4)
    (e6 : List Cidr6)
    (g4 : List U32)
    (g6 : List U128)
    (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (q_o : State)
    (now : U64)
    (t : ℕ)
    (link : fictionet_interface_packets.LinkCast)
    (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (htl_le : UScalar.val h.total_len ≤ p.length)
    (startU : UScalar UScalarTy.Usize)
    (data : Slice U8) :
    let eff : U64 := if now > s_o.host.now then now else s_o.host.now;
    ∀ (heff_val : UScalar.val eff = t),
    ∀ (endU : UScalar UScalarTy.Usize),
    let key : reasm.Key :=
        { source := core.convert.num.FromU128U32.from h.source,
          destination := core.convert.num.FromU128U32.from h.destination,
          id := core.convert.num.FromU32U16.from h.identification,
          version := .V4, protocol := h.protocol };
    ∀ (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (q : State),
    ∀ (hinv : IpInv mem c e4 e6 g4 g6 s q),
    ∀ (fin : (∃ a s', FragmentRun4 mem c e4 e6 g4 g6 t link p s_o now s q a s') →
        ∃ a s', V4FragmentPost mem c e4 e6 g4 g6 s_o q_o now t link p a s'),
    ∀ (atIdx : Usize),
    ∀ (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (ss0 : Slice reasm.Slot),
    ∀ (bs0 : Slice U8),
    ∀ (hcnt0_le : UScalar.val r0.count ≤ ss0.length),
    ∀ (hblen0 : UScalar.val r0.count * slotBytesNat (UScalar.val r0.data_max) ≤ bs0.length),
    ∀ (hvl0 : UScalar.val atIdx < ss0.val.length),
    ∀ (q_base : Reassembly),
    ∀ (hgath0 : ss0.val[UScalar.val atIdx].phase = reasm.Phase.Gathering),
    ∀ (hmatch0 : SlotMatches (hostOf c e4 e6 g4 g6) (UScalar.val r0.data_max) bs0 (UScalar.val atIdx) ss0.val[UScalar.val atIdx]
          (keyOf key) q_base),
    let k := Host.key4 (wire p.val);
    let g := piece4 (wire p.val);
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g;
    let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k));
    ∀ (hg_finish : g.finish = endU.val),
    ∀ (hg_more : g.more = h.more_fragments),
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 };
    let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_new)] };
    ∀ (hstep1_drop : ∃ q1x, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1x ∧
        ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) q' →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm4 k) q'),
    ∀ (hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest),
    ∀ (hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i),
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff };
    ∀ (hinv_free_drop : ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        ReasmWf mem r_x → r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
        r_x.memory = r0.memory →
        (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) →
        ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
          IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f } { q with reasm := qrRest }),
    ∀ (hfrag_prefix : v4.fragment mem s_o now link p = (do
        let (b1, r1) ← reasm.Reassembly.ends mem r0 atIdx endU h.more_fragments
        if b1 then
          let i9 ← lift (h.tos &&& 3#u8)
          let (b2, r2) ← reasm.Reassembly.mark_ecn mem r1 atIdx i9
          if b2 then
            let (_, r3) ← reasm.Reassembly.place mem r2 atIdx startU data reasm.Overlaps.Allowed
            if startU = 0#usize then
              let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
              let s1 ← Slice.index_usize s_sl atIdx
              if s1.head = 0#usize then
                let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
                  { «end» := h.header_len }
                let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
                let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
                let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
                let i10 := Slice.len data
                let i11 := Slice.len data
                let qlen ← if i11 < 8#usize then ok (Slice.len data) else ok 8#usize
                let (s4, index_mut_back1) ← core.array.Array.index_mut
                  (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
                  slot.zero_quote { «end» := qlen }
                let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
                  data { «end» := qlen }
                let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
                let a := index_mut_back1 s6
                let s7 := index_mut_back { slot with zero := i10, cast := link, zero_quote := a }
                let t_sl := as_mut_back s7
                let b3 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
                if b3 then v4.reassembled mem { host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                else ok (.Done, { host := host_eff, reasm := { r4 with slots := t_sl } })
              else
                let b3 ← reasm.Reassembly.complete mem r3 atIdx
                if b3 then v4.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                else ok (.Done, { host := host_eff, reasm := r3 })
            else
              let b3 ← reasm.Reassembly.complete mem r3 atIdx
              if b3 then v4.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
              else ok (.Done, { host := host_eff, reasm := r3 })
          else
            let r3 ← reasm.Reassembly.free mem r2 atIdx
            ok (.Done, { host := host_eff, reasm := r3 })
        else
          let r2 ← reasm.Reassembly.free mem r1 atIdx
          ok (.Done, { host := host_eff, reasm := r2 }))),
    ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hwf1 : ReasmWf mem r1),
    ∀ (hcnt1 : r1.count = r0.count),
    ∀ (hdm1 : r1.data_max = r0.data_max),
    ∀ (hhold1 : r1.holding = r0.holding),
    ∀ (hmem1 : r1.memory = r0.memory),
    ∀ (ss1 : Slice reasm.Slot),
    ∀ (hss1 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1),
    ∀ (hss1_len : ss1.length = ss0.length),
    ∀ (htot0 : ss0.val[UScalar.val atIdx].total = reasm.UNKNOWN ∧ q_base.last = none ∨
          ss0.val[UScalar.val atIdx].total ≠ reasm.UNKNOWN ∧ q_base.last = some (UScalar.val ss0.val[UScalar.val atIdx].total)),
    ∀ (hreach0 : UScalar.val ss0.val[UScalar.val atIdx].reach = q_base.reach),
    ∀ (hends : reasm.Reassembly.ends mem r0 atIdx endU h.more_fragments = ok (false, r1)),
    ∀ (hm1_iff : h.more_fragments = true →
          (false = true ↔
              ss0.val[UScalar.val atIdx].total = reasm.UNKNOWN ∨ endU.val ≤ UScalar.val ss0.val[UScalar.val atIdx].total) ∧
            ss1.val = ss0.val),
    ∀ (hm0_iff : h.more_fragments = false →
          (false = true ↔
              (ss0.val[UScalar.val atIdx].total = reasm.UNKNOWN ∨ ss0.val[UScalar.val atIdx].total = endU) ∧
                UScalar.val ss0.val[UScalar.val atIdx].reach ≤ endU.val) ∧
            (false = false → ss1.val = ss0.val) ∧
              (false = true →
                ss1.val =
                    ss0.val.set (UScalar.val atIdx)
                      { phase := ss0.val[UScalar.val atIdx].phase, key := ss0.val[UScalar.val atIdx].key,
                        deadline := ss0.val[UScalar.val atIdx].deadline, first := ss0.val[UScalar.val atIdx].first,
                        timeout_ms := ss0.val[UScalar.val atIdx].timeout_ms, head := ss0.val[UScalar.val atIdx].head,
                        zero := ss0.val[UScalar.val atIdx].zero, total := endU, reach := ss0.val[UScalar.val atIdx].reach,
                        ecn := ss0.val[UScalar.val atIdx].ecn, cast := ss0.val[UScalar.val atIdx].cast,
                        next := ss0.val[UScalar.val atIdx].next, field := ss0.val[UScalar.val atIdx].field,
                        zero_quote := ss0.val[UScalar.val atIdx].zero_quote } ∧
                  endU ≠ reasm.UNKNOWN)),
    ∃ a s', V4FragmentPost mem c e4 e6 g4 g6 s_o q_o now t link p a s' := by
  intro eff heff_val endU key s q hinv fin atIdx r0 ss0 bs0 hcnt0_le hblen0 hvl0 q_base hgath0
    hmatch0 k g z0 qrRest hg_finish hg_more r_new q1 hstep1_drop hqr1_filter hk_v4 host_eff
    hinv_free_drop hfrag_prefix r1 hwf1 hcnt1 hdm1 hhold1 hmem1 ss1 hss1 hss1_len htot0 hreach0
    hends hm1_iff hm0_iff
  have hss1_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
      ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
        ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
    intro ssx hssx; rw [hss1, Result.ok.injEq] at hssx; subst hssx
    have hv : ss1.val = ss0.val := by
      cases hm : h.more_fragments with
      | true => exact (hm1_iff hm).2
      | false => exact (hm0_iff hm).2.1 rfl
    exact ⟨hss1_len, fun i hi _ => by simp only [hv]⟩
  obtain ⟨r2, hfree2, hinv2⟩ := hinv_free_drop r1 hwf1 hcnt1 hdm1 hhold1 hmem1 hss1_eq_all
  have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) { q with reasm := qrRest } := by
    refine StepDropReasm4Facts.step_of (r := r_new) (mem := List.mem_append_right _ List.mem_cons_self)
      (key_v4 := hk_v4) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
    cases hm : h.more_fragments with
    | true =>
      have hcond := (hm1_iff hm).1
      simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
      obtain ⟨htne, hlt_end⟩ := hcond
      have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
        rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩
        · exact absurd hu htne
        · exact hl
      refine ⟨.beyondLast g (ss0.val[atIdx.val]'hvl0).total.val {
        mem := List.mem_append_right _ List.mem_cons_self
        last_eq := ?_
        past := by rw [hg_finish]; exact hlt_end }⟩
      simp only [r_new, hg_more, hm, ↓reduceIte, hlast_eq]
    | false =>
      have hcond := (hm0_iff hm).1
      simp only [Bool.false_eq_true, false_iff] at hcond
      by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
      · rw [hreach0] at hreach_lt
        unfold Reassembly.reach at hreach_lt
        obtain ⟨f_old, hf_mem, hf_gt⟩ := reach_gt_exists q_base.fragments endU.val hreach_lt
        exact ⟨.pastLastFragment g f_old {
          final_mem := List.mem_append_right _ List.mem_cons_self
          final := by rw [hg_more]; exact hm
          mem := List.mem_append_left _ hf_mem
          past := by rw [hg_finish]; exact hf_gt }⟩
      · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) := by
          intro hc; exact hcond ⟨hc, by omega⟩
        push Not at hnot_tot
        have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
          rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩
          · exact absurd hu hnot_tot.1
          · exact hl
        obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
        have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val :=
          fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
        by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
        · exact ⟨.pastLastFragment f_old g {
            final_mem := List.mem_append_left _ hf_mem
            final := hf_m0
            mem := List.mem_append_right _ List.mem_cons_self
            past := by rw [hf_fin, hg_finish]; exact hlt_t }⟩
        · exact ⟨.pastLastFragment g f_old {
            final_mem := List.mem_append_right _ List.mem_cons_self
            final := by rw [hg_more]; exact hm
            mem := List.mem_append_left _ hf_mem
            past := by rw [hg_finish, hf_fin]; omega }⟩
  have hrun : v4.fragment mem s_o now link p = ok (.Done, { host := host_eff, reasm := r2 }) := by
    rw [hfrag_prefix]; refine step_bind hends ?_; change (if false = true then _ else _) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact step_bind hfree2 rfl
  obtain ⟨q1x, hstep1x, hdrop_lift⟩ := hstep1_drop
  exact fin ⟨.Done, { host := host_eff, reasm := r2 }, {
    run := hrun
    limit_last := rfl
    body := Or.inr (Or.inl ⟨rfl, heff_val, q1x, {
      step := hstep1x
      after := Or.inr ⟨.dropReasm4 k, { q with reasm := qrRest }, {
        step := hdrop_lift _ hdrop_ev
        below_nil := rfl
        above_nil := rfl
        up_nil := rfl
        down_nil := rfl
        time_ok := Or.inl rfl
        inv := hinv2
        sent4_eq := rfl
        errors6_eq := rfl }⟩ }⟩) }⟩

/-- Every fragment of the reassembly after the new piece is placed is aligned, inside the
data area, has an ECN value below 4, and a last fragment fixes the end. -/
theorem v4_fragment_new_fragments
    (c : Config)
    (e4 : List Cidr4)
    (e6 : List Cidr6)
    (g4 : List U32)
    (g6 : List U128)
    (link : fictionet_interface_packets.LinkCast)
    (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (htl_le : UScalar.val h.total_len ≤ p.length)
    (startU : UScalar UScalarTy.Usize)
    (hstart_eq : startU.val = 8 * v4FragmentOffset (wire p.val))
    (data : Slice U8)
    (haligned : Aligned (piece4 (wire p.val)))
    (endU : UScalar UScalarTy.Usize)
    (hend_eq : endU.val = startU.val + data.length) :
    let key : reasm.Key :=
        { source := core.convert.num.FromU128U32.from h.source,
          destination := core.convert.num.FromU128U32.from h.destination,
          id := core.convert.num.FromU32U16.from h.identification,
          version := .V4, protocol := h.protocol };
    ∀ (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val),
    ∀ (atIdx : Usize),
    ∀ (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hdm0 : r0.data_max = s.reasm.data_max),
    ∀ (ss0 : Slice reasm.Slot),
    ∀ (hcnt0_le : UScalar.val r0.count ≤ ss0.length),
    ∀ (hvl0 : UScalar.val atIdx < ss0.val.length),
    ∀ (q_base : Reassembly),
    let g := piece4 (wire p.val);
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g;
    ∀ (hg_start : g.start = startU.val),
    ∀ (hg_finish : g.finish = endU.val),
    ∀ (hg_more : g.more = h.more_fragments),
    ∀ (hg_ecn : g.ecn = h.tos.val % 4),
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 };
    ∀ (ss1 : Slice reasm.Slot),
    ∀ (htot0 : ss0.val[UScalar.val atIdx].total = reasm.UNKNOWN ∧ q_base.last = none ∨
          ss0.val[UScalar.val atIdx].total ≠ reasm.UNKNOWN ∧ q_base.last = some (UScalar.val ss0.val[UScalar.val atIdx].total)),
    ∀ (hfrags0 : ∀ f ∈ q_base.fragments,
          Aligned f ∧
            f.start % 8 = 0 ∧
              f.finish ≤ UScalar.val r0.data_max ∧ f.ecn < 4 ∧ (f.more = false → q_base.last = some f.finish)),
    ∀ (hm0_iff : h.more_fragments = false →
          (true = true ↔
              (ss0.val[UScalar.val atIdx].total = reasm.UNKNOWN ∨ ss0.val[UScalar.val atIdx].total = endU) ∧
                UScalar.val ss0.val[UScalar.val atIdx].reach ≤ endU.val) ∧
            (true = false → ss1.val = ss0.val) ∧
              (true = true →
                ss1.val =
                    ss0.val.set (UScalar.val atIdx)
                      { phase := ss0.val[UScalar.val atIdx].phase, key := ss0.val[UScalar.val atIdx].key,
                        deadline := ss0.val[UScalar.val atIdx].deadline, first := ss0.val[UScalar.val atIdx].first,
                        timeout_ms := ss0.val[UScalar.val atIdx].timeout_ms, head := ss0.val[UScalar.val atIdx].head,
                        zero := ss0.val[UScalar.val atIdx].zero, total := endU, reach := ss0.val[UScalar.val atIdx].reach,
                        ecn := ss0.val[UScalar.val atIdx].ecn, cast := ss0.val[UScalar.val atIdx].cast,
                        next := ss0.val[UScalar.val atIdx].next, field := ss0.val[UScalar.val atIdx].field,
                        zero_quote := ss0.val[UScalar.val atIdx].zero_quote } ∧
                  endU ≠ reasm.UNKNOWN)),
    ∀ (hvl1 : atIdx.val < ss1.val.length),
    ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
        (f.more = false → r_new.last = some f.finish) := by
  intro key s hfit_dm atIdx r0 hdm0 ss0 hcnt0_le hvl0 q_base g z0 hg_start hg_finish hg_more
    hg_ecn r_new ss1 htot0 hfrags0 hm0_iff hvl1 f hf
  simp only [r_new, List.mem_append, List.mem_singleton] at hf
  rcases hf with hm_o | rfl
  · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := hfrags0 f hm_o
    refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
    have hlo := hm0 hfm
    cases hgm : g.more with
    | true => dsimp only [r_new]; simp [hgm, hlo]
    | false =>
      have hm_f : h.more_fragments = false := hg_more.symm.trans hgm
      obtain ⟨hcond0, _, _⟩ := hm0_iff hm_f
      have hc0 := hcond0.mp rfl
      rcases htot0 with ⟨_, hno⟩ | ⟨htne, hls⟩
      · rw [hlo] at hno; cases hno
      · rw [hlo] at hls
        rcases hc0.1 with hu | heq_e
        · exact absurd hu htne
        · have hf_eq : f.finish = endU.val := by
            have := Option.some.inj hls; rw [this, heq_e]
          dsimp only [r_new]; simp [hgm, hg_finish, hf_eq]
  · refine ⟨haligned, by rw [hg_start, hstart_eq]; omega, by rw [hg_finish, hend_eq, hdm0]; exact hfit_dm,
      by rw [hg_ecn]; exact Nat.mod_lt _ (by decide), fun hgm => by dsimp only [r_new]; simp [hgm]⟩

/-- `ReasmInv` for a reassembly `r_cur` whose slots are those of `r0` except slot `atIdx`, which
holds `r_new` with the same phase, deadline and key, and whose memory is unchanged outside slot
`atIdx`. -/
theorem v4_fragment_reasm_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config)
    (e4 : List Cidr4)
    (e6 : List Cidr6)
    (g4 : List U32)
    (g6 : List U128)
    (link : fictionet_interface_packets.LinkCast)
    (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (htl_le : UScalar.val h.total_len ≤ p.length) :
    let key : reasm.Key :=
        { source := core.convert.num.FromU128U32.from h.source,
          destination := core.convert.num.FromU128U32.from h.destination,
          id := core.convert.num.FromU32U16.from h.identification,
          version := .V4, protocol := h.protocol };
    ∀ (hcanon : KeyCanonical key),
    ∀ (hkey_eq : keyOf key = Host.key4 (wire p.val)),
    ∀ (q : State),
    ∀ (atIdx : Usize),
    ∀ (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hat_lt0 : atIdx.val < r0.count.val),
    ∀ (qr0 : List (Key × Reassembly)),
    ∀ (hrinv0 : ReasmInv mem (hostOf c e4 e6 g4 g6) r0 qr0),
    ∀ (ss0 : Slice reasm.Slot),
    ∀ (bs0 : Slice U8),
    ∀ (hcnt0_le : UScalar.val r0.count ≤ ss0.length),
    ∀ (hblen0 : UScalar.val r0.count * slotBytesNat (UScalar.val r0.data_max) ≤ bs0.length),
    ∀ (huniq0 : ∀ (i j : ℕ) (hi : i < UScalar.val r0.count) (hj : j < UScalar.val r0.count),
          i ≠ j → (ss0.val[i]'(by simp only [Slice.length] at hcnt0_le; omega)).phase.isActive = true →
          (ss0.val[j]'(by simp only [Slice.length] at hcnt0_le; omega)).phase.isActive = true →
          (ss0.val[i]'(by simp only [Slice.length] at hcnt0_le; omega)).key ≠
          (ss0.val[j]'(by simp only [Slice.length] at hcnt0_le; omega)).key),
    ∀ (hvl0 : UScalar.val atIdx < ss0.val.length),
    ∀ (q_base : Reassembly),
    ∀ (hgath0 : ss0.val[UScalar.val atIdx].phase = reasm.Phase.Gathering),
    ∀ (hkey0 : ss0.val[UScalar.val atIdx].key = key),
    let k := Host.key4 (wire p.val);
    let g := piece4 (wire p.val);
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g;
    let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k));
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 };
    let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_new)] };
    ∀ (hqr1_pw : q1.reasm.Pairwise (fun (a b : Key × Reassembly) => a.1 ≠ b.1)),
    ∀ (hearl0 : UScalar.val r0.earliest = minWake (List.take (UScalar.val r0.count) ss0.val)),
    ∀ (hact_qr0 : ∀ i < UScalar.val r0.count,
          ∀ (hilen : i < ss0.val.length),
            ss0.val[i].phase.isActive = true →
              ∃ q,
                (keyOf ss0.val[i].key, q) ∈ qr0 ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) (UScalar.val r0.data_max) bs0 i ss0.val[i] (keyOf ss0.val[i].key) q),
    ∀ (hqr_act0 : ∀ (k : Key) (q : Reassembly), (k, q) ∈ qr0 → ∃ i, ActiveSlotFor (hostOf c e4 e6 g4 g6) r0 ss0 bs0 k q i),
    ∀ (hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest)),
    ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
        (ssc : Slice reasm.Slot) (bsc : Slice U8),
        ReasmWf mem r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max →
        r_cur.earliest = r0.earliest →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
        ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
        (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega)) →
        (∀ (h : atIdx.val < ssc.val.length),
          (ssc.val[atIdx.val]'h).phase = .Gathering ∧
          (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
          (ssc.val[atIdx.val]'h).key = key ∧
          SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_new) →
        (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
          pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) →
        ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm := by
  intro key hcanon hkey_eq q atIdx r0 hat_lt0 qr0 hrinv0 ss0 bs0 hcnt0_le hblen0 huniq0 hvl0
    q_base hgath0 hkey0 k g z0 qrRest r_new q1 hqr1_pw hearl0 hact_qr0 hqr_act0 hmem_rest_iff
    r_cur ssc bsc hwfc hcntc hdmc hearlc hssc hbsc hsscl hbscl hss_ne hat_p hbs_ot
  have hvlc : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
  obtain ⟨hgath_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc
  refine hrinv0.frame [.part .memory, .part .slots, .part .holding, .table]
    (by reasm_same [hcntc, hdmc, hearlc]) ?_
  reasm_rest
  case wf => exact hwfc
  case pairwise => exact hqr1_pw
  intro ss' bs' hss' hbs'
  rw [hssc, Result.ok.injEq] at hss'; subst hss'
  rw [hbsc, Result.ok.injEq] at hbs'; subst hbs'
  have htake_eq : ssc.val.take r0.count.val = (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvlc) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_set]; simp only [Slice.length] at hsscl; omega
    · intro i hi1 hi2
      rw [List.getElem_take]
      by_cases hieq : i = atIdx.val
      · subst hieq; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hieq), List.getElem_take, hss_ne i _ hieq]
  have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
    rw [hearlc, hcntc, hearl0, htake_eq]
    symm
    apply minWake_set_same_wake _ atIdx.val (ssc.val[atIdx.val]'hvlc)
      (by rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega)
    rw [List.getElem_take]; unfold slotWakeOpt
    rw [hgath_c, hgath0, hdl_c]
  refine ⟨hearl_eq, ?_, ?_⟩
  · intro i hi hilen hact
    rw [hcntc] at hi
    by_cases hieq : i = atIdx.val
    · subst hieq
      refine ⟨r_new, ?_, ?_⟩
      · rw [hkey_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self
      · rw [hdmc, hkey_c, hkey_eq]; exact hmatch_c
    · have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
      rw [hss_ne i hilen hieq] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hilen0 hact
      have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
        intro heq
        have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
        exact huniq0 i atIdx.val hi hat_lt0 hieq hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
      rw [hdmc]
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hieq) hmt0
  · intro k0 q0 hm0
    simp only [q1, List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · have hkne : k0 ≠ k := of_decide_eq_true (List.mem_filter.mp hm_r).2
      obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
      have hine : i ≠ atIdx.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilenc : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
      refine ⟨i, by rw [hcntc]; exact hi, hilenc, by rw [hss_ne i hilenc hine]; exact hact, ?_⟩
      rw [hss_ne i hilenc hine, hdmc]
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hine) hmt0
    · have hk0_eq : k0 = k := (Prod.mk.inj hpair).1
      have hq0_eq : q0 = r_new := (Prod.mk.inj hpair).2
      rw [hk0_eq, hq0_eq]
      exact ⟨atIdx.val, by rw [hcntc]; exact hat_lt0, hvlc, by rw [hgath_c]; rfl, by rw [hdmc]; exact hmatch_c⟩

/-- The slot `atIdx` after the piece is written matches the new reassembly `r_new`. -/
theorem v4_fragment_slot_matches
    (c : Config)
    (e4 : List Cidr4)
    (e6 : List Cidr6)
    (g4 : List U32)
    (g6 : List U128)
    (link : fictionet_interface_packets.LinkCast)
    (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (htl_le : UScalar.val h.total_len ≤ p.length) :
    let key : reasm.Key :=
        { source := core.convert.num.FromU128U32.from h.source,
          destination := core.convert.num.FromU128U32.from h.destination,
          id := core.convert.num.FromU32U16.from h.identification,
          version := .V4, protocol := h.protocol };
    ∀ (hcanon : KeyCanonical key),
    ∀ (hkey_eq : keyOf key = Host.key4 (wire p.val)),
    ∀ (atIdx : Usize),
    ∀ (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
    ∀ (hat_lt0 : atIdx.val < r0.count.val),
    ∀ (ss0 : Slice reasm.Slot),
    ∀ (bs0 : Slice U8),
    ∀ (hcnt0_le : UScalar.val r0.count ≤ ss0.length),
    ∀ (hblen0 : UScalar.val r0.count * slotBytesNat (UScalar.val r0.data_max) ≤ bs0.length),
    ∀ (hvl0 : UScalar.val atIdx < ss0.val.length),
    ∀ (q_base : Reassembly),
    ∀ (hgath0 : ss0.val[UScalar.val atIdx].phase = reasm.Phase.Gathering),
    ∀ (hkey0 : ss0.val[UScalar.val atIdx].key = key),
    ∀ (hmatch0 : SlotMatches (hostOf c e4 e6 g4 g6) (UScalar.val r0.data_max) bs0 (UScalar.val atIdx) ss0.val[UScalar.val atIdx]
          (keyOf key) q_base),
    let k := Host.key4 (wire p.val);
    let g := piece4 (wire p.val);
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g;
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 };
    ∀ (hhd0_0 : UScalar.val ss0.val[UScalar.val atIdx].head = 0 ↔ q_base.zero = none),
    ∀ (hzero0 : ∀ (z : Host.Zero),
          q_base.zero = some z →
            0 < UScalar.val ss0.val[UScalar.val atIdx].head ∧
              UScalar.val ss0.val[UScalar.val atIdx].head ≤ 128 ∧
                z.linkGroup = (linkOf ss0.val[UScalar.val atIdx].cast != StackBoundary.LinkCast.unicast) ∧
                  match ss0.val[UScalar.val atIdx].key.version with
                  | reasm.Version.V4 =>
                    wire
                          (slotHeadBytes bs0 (UScalar.val r0.data_max) (UScalar.val atIdx)
                            (UScalar.val ss0.val[UScalar.val atIdx].head)) =
                        z.header ∧
                      20 ≤ UScalar.val ss0.val[UScalar.val atIdx].head ∧
                        UScalar.val ss0.val[UScalar.val atIdx].head ≤ 60 ∧
                          z.invoking.length =
                              UScalar.val ss0.val[UScalar.val atIdx].head + UScalar.val ss0.val[UScalar.val atIdx].zero ∧
                            List.take (UScalar.val ss0.val[UScalar.val atIdx].head) z.invoking = z.header ∧
                              wire
                                    (List.take (min (UScalar.val ss0.val[UScalar.val atIdx].zero) (8))
                                      ss0.val[UScalar.val atIdx].zero_quote.val) =
                                  List.take (min (UScalar.val ss0.val[UScalar.val atIdx].zero) (8))
                                    (List.drop (UScalar.val ss0.val[UScalar.val atIdx].head) z.invoking) ∧
                                V4HeaderTrusted z.invoking ∧
                                  v4FragmentOffset z.invoking = 0 ∧
                                    v4MF z.invoking = true ∧
                                      v4HeaderLen z.invoking = UScalar.val ss0.val[UScalar.val atIdx].head ∧
                                        v4TotalLength z.invoking = z.invoking.length ∧
                                          source4 z.invoking =
                                              natBytes (4)
                                                (UScalar.val ss0.val[UScalar.val atIdx].key.source %
                                                  2 ^ 32) ∧
                                            destination4 z.invoking =
                                                natBytes (4)
                                                  (UScalar.val ss0.val[UScalar.val atIdx].key.destination %
                                                    2 ^ 32) ∧
                                              destined4 (hostOf c e4 e6 g4 g6) (destination4 z.invoking) = true ∧
                                                v4Protocol z.invoking = UScalar.val ss0.val[UScalar.val atIdx].key.protocol ∧
                                                  byteAt z.header (1) % 4 ∈
                                                    List.map Fragment.ecn q_base.fragments
                  | reasm.Version.V6 =>
                    UScalar.val ss0.val[UScalar.val atIdx].zero ≤ UScalar.val r0.data_max ∧
                      UScalar.val ss0.val[UScalar.val atIdx].next = z.nextHeader ∧
                        UScalar.val ss0.val[UScalar.val atIdx].field = z.nextHeaderField ∧
                          (wire
                                    (slotHeadBytes bs0 (UScalar.val r0.data_max) (UScalar.val atIdx)
                                      (UScalar.val ss0.val[UScalar.val atIdx].head))).set
                                (UScalar.val ss0.val[UScalar.val atIdx].field)
                                (UInt8.ofNat (UScalar.val ss0.val[UScalar.val atIdx].next)) =
                              z.header ∧
                            z.invoking =
                                wire
                                      (slotHeadBytes bs0 (UScalar.val r0.data_max) (UScalar.val atIdx)
                                        (UScalar.val ss0.val[UScalar.val atIdx].head)) ++
                                    wire ss0.val[UScalar.val atIdx].zero_quote.val ++
                                  wire
                                    (slotDataBytes bs0 (UScalar.val r0.data_max) (UScalar.val atIdx)
                                      (UScalar.val ss0.val[UScalar.val atIdx].zero)) ∧
                              byteAt z.header (1) / 16 % 4 ∈
                                  List.map Fragment.ecn q_base.fragments ∧
                                ∃ f0 ∈ q_base.fragments,
                                  f0.start = 0 ∧
                                    f0.finish = UScalar.val ss0.val[UScalar.val atIdx].zero ∧ f0.more = true),
    ∀ (newTot : Usize),
    ∀ (htot1 : newTot = reasm.UNKNOWN ∧ r_new.last = none ∨ newTot ≠ reasm.UNKNOWN ∧ r_new.last = some (UScalar.val newTot)),
    ∀ (ecn' : U8),
    ∀ (hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0),
    ∀ (hecn'_nmix : (ecn'.val &&& 9) ≠ 9),
    ∀ (ss3 : Slice reasm.Slot),
    ∀ (bs3 : Slice U8),
    ∀ (newReach : Usize),
    ∀ (hbs3_len : bs3.length = bs0.length),
    ∀ (hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
        bs3.val[pos]? = bs0.val[pos]?),
    ∀ (hvl3 : atIdx.val < ss3.val.length),
    ∀ (hsl3_eq : ss3.val[atIdx.val]'hvl3 =
        { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach }),
    ∀ (hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
        (f.more = false → r_new.last = some f.finish)),
    ∀ (hreach_new : newReach.val = r_new.reach),
    ∀ (hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n),
    ∀ (hblks_new : ∀ b < r0.data_max.val / 8,
        bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
          ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish),
    ∀ (hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
        ∃ f ∈ r_new.fragments, ∃ u : U8,
          bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
          f.byteAt pos = some (UInt8.ofBitVec u.bv)),
    ∀ (hrnew_z : r_new.zero = q_base.zero),
    SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new := by
  intro key hcanon hkey_eq atIdx r0 hat_lt0 ss0 bs0 hcnt0_le hblen0 hvl0 q_base hgath0 hkey0
    hmatch0 k g z0 r_new hhd0_0 hzero0 newTot htot1 ecn' hecn'_fold hecn'_nmix ss3 bs3 newReach
    hbs3_len hbs3_hd hvl3 hsl3_eq hfrags_new hreach_new hlw_new hblks_new hdat_new hrnew_z
  rw [hsl3_eq]
  refine
    { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
      keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
      phaseMatch := Or.inl ⟨hgath0, by rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩; exact hab; rw [hgath0] at hab; cases hab⟩
      deadlineEq := hmatch0.deadlineEq
      firstEq := hmatch0.firstEq
      timeoutEq := hmatch0.timeoutEq
      lastWitness := fun _ => hlw_new
      gathering := fun _ => ?_ }
  refine
    { total_last := htot1
      reach_eq := hreach_new
      fragments_ok := hfrags_new
      blocks_marked := hblks_new
      data_held := hdat_new
      ecn_eq := hecn'_fold
      ecn_no_mix := hecn'_nmix
      head_zero_iff := by rw [hrnew_z]; exact hhd0_0
      zero_kept := fun z hz => ?_ }
  rw [hrnew_z] at hz
  obtain ⟨hpos, hle128, hlg, hv4m⟩ := hzero0 z hz
  refine ⟨hpos, hle128, hlg, ?_⟩
  rw [hkey0] at hv4m ⊢; dsimp only [key] at hv4m ⊢
  obtain ⟨hsh_w, h20, h60, hinv_l, hinv_t, hzq, htr, hfoz, hmfz, hhlz, htlz, hsz, hdz, hdestz, hprz, hecnf⟩ := hv4m
  have hhead_same : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
      slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
    unfold slotHeadBytes
    have hsb : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
      have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hblen0
      unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul] at hsb0
      simp only [Slice.length] at hsb0; omega
    have hsb3 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs3.val.length := by
      simp only [Slice.length] at hbs3_len; omega
    apply List.ext_getElem
    · simp only [List.slice_length, hbs3_len]
    · intro j hj1 hj2
      have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by
        rw [List.slice_length] at hj1
        have : min (slotBase r0.data_max.val atIdx.val + 128) bs3.val.length =
            slotBase r0.data_max.val atIdx.val + 128 := Nat.min_eq_left hsb3
        omega
      have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
        (slotBase r0.data_max.val atIdx.val + 128) j bs3.val ⟨hsb3, by omega⟩
      have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
        (slotBase r0.data_max.val atIdx.val + 128) j bs0.val ⟨hsb, by omega⟩
      have h3 := hbs3_hd (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j)
        (by omega) (by omega)
      rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
      exact Option.some.inj (h1.trans (h3.trans h2.symm))
  refine ⟨by rw [hhead_same]; exact hsh_w, h20, h60, hinv_l, hinv_t, hzq, htr, hfoz, hmfz, hhlz, htlz,
    hsz, hdz, hdestz, hprz, ?_⟩
  simp only [r_new, List.map_append, List.mem_append]; exact Or.inl hecnf

end IpLayerV4
