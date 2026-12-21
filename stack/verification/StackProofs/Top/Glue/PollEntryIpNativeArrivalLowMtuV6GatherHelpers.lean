import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Reasm
import IpLayer.Top.LaterClock

/-! Shared `IpNativeEvolvedInv` helpers for low-MTU (`68..575`) IPv6 fragment
gathering (`v6.gather`):
- `v6_expire_key_native_of_lt_1280`: `Ip.expire_key` on an IPv6 key when
  `c.mtu.val < 1280` (silent `v6.timed_out`, zero owed frames);
- `FragBody6Native`, `V6GatherNativePost`, `GatherFinishNativePost`;
- `v6_gather_free_drop_native`, `v6_gather_finish_native`, and
  `v6_gather_abandoned_overlap_native`. -/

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

section NativeArrivalLowMtuV6GatherHelpers

variable {R MB : Usize}

private theorem exp_bind_low {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-! ## Section 1: Silent low-MTU `Ip.expire_key` on an IPv6 key -/

/-- Postcondition of low-MTU `Ip.expire_key` on an IPv6 key in
`IpNativeEvolvedInv`, emitting at most one silent `.normal (.expireReasm6 ... none)`
event. -/
structure ExpireKey6NativeLowPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpEvolvedEv)
    (times : IpTimes := .steady c) : Prop where
  expire_key_ok : Ip.expire_key (ipMem R MB) s key eff = ok s1
  pre_cases : (pre = [] ∧ s1 = s ∧ q0 = q) ∨
    (pre = [.normal (.expireReasm6 eff.val (keyOf key) none)] ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val (keyOf key) none) q0 ∧
      s1.host.now = eff)
  inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 q0
  reasm6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  now_le : s1.host.now.val ≤ eff.val
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ q.reasm
  key_unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key)

/-- Low-MTU (`c.mtu.val < 1280`) `Ip.expire_key` on an IPv6 key in
`IpNativeEvolvedInv`: uses `v6_timed_out_eq_host_of_v6_len_zero`, so expiry
never queues an ICMPv6 error frame. -/
theorem v6_expire_key_native_of_lt_1280 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv6 : key.version = .V6)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey6NativeLowPost (times := times) c e4 e6 r4 r6 g4 g6 s q key eff s1 q0 pre := by
  let mem := ipMem R MB
  obtain ⟨rCfg, life, hto_eq, hreasm⟩ := hinv.slots.reads hinv.within
  have hk6 : ∃ sv dv iv, keyOf key = .v6 sv dv iv := by unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
  obtain ⟨ss, bs, idx, hfind_post⟩ := reasm_find_spec mem rCfg s.reasm q.reasm key hreasm hcanon
  have hss := hfind_post.slots_ref; have hbs := hfind_post.memory_ref
  have hfind := hfind_post.ok_eq; have hle := hfind_post.le_count; have hmiss := hfind_post.missing
  by_cases hlt_idx : idx.val < s.reasm.count.val
  · obtain ⟨r_ent, hfound_at⟩ := hfind_post.found_at hlt_idx
    have hact := hfound_at.active; have hkey := hfound_at.key_eq
    have hmemq := hfound_at.mem; have hmatch := hfound_at.slot_matches
    obtain ⟨ss', bs', b, hexp_at⟩ := reasm_expired_at mem rCfg s.reasm q.reasm idx eff hreasm hlt_idx
    have hvl' := hexp_at.idx_lt; have hexp_post := hexp_at.post
    have hss' := hexp_post.slots_ref; have hbs' := hexp_post.memory_ref
    have hexp_ok := hexp_post.ok_eq; have hb_iff := hexp_post.expired_iff
    rw [hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) := by
        intro h; have := hb_iff.mpr h; cases this
      exact ⟨s, q, [], {
        expire_key_ok := by
          unfold Ip.expire_key; refine exp_bind_low hfind ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          refine exp_bind_low hexp_ok ?_; simp
        pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, reasm6 := hinv6
        count := rfl, data_max := rfl, holding := rfl, now_le := heff_ge
        reasm_subset := fun _ he => he
        key_unexpired := fun r hr => by
          have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq; subst hq_eq
          have h1 := hmatch.firstEq; have h2 := hmatch.timeoutEq; rw [hto_eq.timeout6 hk6 (hostOf c e4 e6 g4 g6)] at h2
          have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
            fun h => hnot ⟨hact, h⟩
          omega }⟩
    | true =>
      obtain ⟨hsl_act, _⟩ := hb_iff.mp rfl
      obtain ⟨r_e2, hentry⟩ := hexp_post.on_expired rfl
      have hmem2 := hentry.mem
      have hexp2 : r_e2.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[idx.val]'hvl').key) ≤ eff.val := by
        rw [← hto_eq.timeout6 (by rw [show (ss.val[idx.val]'hvl').key = key from hkey]; exact hk6) (hostOf c e4 e6 g4 g6)]
        exact hentry.past_timeout
      have hkey_eq : (ss.val[idx.val]'hvl').key = key := hkey
      have hmem3 : (keyOf (ss.val[idx.val]'hvl').key, r_ent) ∈ q.reasm := by rw [hkey_eq]; exact hmemq
      have hq_eq : r_e2 = r_ent := pairwise_unique_val hreasm.pairwise hmem2 hmem3; subst hq_eq
      have hv6' : (ss.val[idx.val]'hvl').key.version = .V6 := by rw [hkey_eq]; exact hv6
      obtain ⟨_, hv6z⟩ := hinv.e6_nil_and_v6_len_zero_of_lt_1280 hlt
      obtain ⟨s6, hs6, _, _⟩ := hinv.addr6
      obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem s.reasm idx hreasm.wf hlt_idx ss hss
      have hsl_s : ss.val[idx.val]'hvl_s = ss.val[idx.val]'hvl' := rfl; rw [hsl_s] at hslot_ok
      obtain ⟨ss0, bs0, hsl0⟩ := hreasm.wf.memSlices
      have hss0 := hsl0.slots_ref; rw [hss, Result.ok.injEq] at hss0; subst ss0
      have hhold_ne : s.reasm.holding.val ≠ idx.val := by
        intro heq; have hh := (hsl0.held_iff idx.val hlt_idx).mpr heq.symm
        rw [hh] at hsl_act; cases hsl_act
      obtain ⟨hvl_f, r1, hfree_post⟩ := reasm_free_spec mem rCfg s.reasm q.reasm idx hreasm hlt_idx hhold_ne ss hss
      have hqr'_eq : (if (ss.val[idx.val]'hvl_f).phase.isActive then
          q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[idx.val]'hvl_f).key)) else q.reasm) =
          q.reasm.filter (fun e => decide (e.1 ≠ keyOf key)) := by
        have : ss.val[idx.val]'hvl_f = ss.val[idx.val]'hvl' := rfl; rw [this, hsl_act, hkey_eq]; rfl
      have hrinv1 := hfree_post.inv; rw [hqr'_eq] at hrinv1
      have hinv1 := (hinv.with_now heff_ge heff_lt).with_reasm_eq r1 _ (hto_eq.filter _).own hrinv1
        hfree_post.count_eq hfree_post.data_max_eq hfree_post.holding_eq
        (fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1)
        (fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1)
      have hend_ok : Ip.end_slot mem s idx eff = ok { s with host := { s.host with now := eff }, reasm := r1 } := by
        unfold Ip.end_slot; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, IpLayerHost.later_clock_of_le heff_ge, bind_ok]
        refine v6_low_bind hslot_ok ?_
        cases hp : (ss.val[idx.val]'hvl').phase with
        | Free | Abandoned | Held => simp [bind_ok, hfree_post.ok_eq]
        | Gathering =>
          simp only [bind_ok, Bool.true_and]
          by_cases hhd : (ss.val[idx.val]'hvl').head > 0#usize
          · simp only [hhd, decide_true, ↓reduceIte, hv6']
            have hto6 := v6_timed_out_eq_host_of_v6_len_zero mem { s.host with now := eff } s6 s.reasm idx eff
              hs6 hv6z hreasm.wf hlt_idx ss bs hss hbs hvl' hp
            rw [hto6, bind_ok, hfree_post.ok_eq, bind_ok]
          · simp only [hhd, decide_false, Bool.false_eq_true, ↓reduceIte, hfree_post.ok_eq, bind_ok]
      have hk6 : ∃ sv dv iv, keyOf key = .v6 sv dv iv := by unfold keyOf; rw [hv6]; exact ⟨_, _, _, rfl⟩
      have hexp2' : r_e2.first + timeout (hostOf c e4 e6 g4 g6) (keyOf key) ≤ eff.val := by rwa [hkey_eq] at hexp2
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val (keyOf key) none)
          { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ keyOf key)) } :=
        StepExpireReasm6Facts.step (r := r_e2) {
          mem := hmemq, key_v6 := hk6, timed_out := hexp2', unfinished := hunf _ hmemq, reply := trivial
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn] }
      exact ⟨{ s with host := { s.host with now := eff }, reasm := r1 },
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ keyOf key)) },
        [.normal (.expireReasm6 eff.val (keyOf key) none)], {
          expire_key_ok := by
            unfold Ip.expire_key; refine exp_bind_low hfind ?_
            simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
            refine exp_bind_low hexp_ok ?_; simp only [↓reduceIte]; exact hend_ok
          pre_cases := Or.inr ⟨rfl, hstep, rfl⟩, inv := hinv1
          reasm6 := fun k0 r0 hm0 hk0 => hinv6 k0 r0 (List.mem_filter.mp hm0).1 hk0
          count := hfree_post.count_eq, data_max := hfree_post.data_max_eq, holding := hfree_post.holding_eq
          now_le := le_refl _, reasm_subset := fun _ he => (List.mem_filter.mp he).1
          key_unexpired := fun r hr => by have := (List.mem_filter.mp hr).2; simp at this }⟩
  · have hidx : idx = s.reasm.count := UScalar.eq_of_val_eq (by omega)
    exact ⟨s, q, [], {
      expire_key_ok := by
        unfold Ip.expire_key; refine exp_bind_low hfind ?_
        simp only [show ¬ (idx < s.reasm.count) from by scalar_tac, ↓reduceIte]
      pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, reasm6 := hinv6
      count := rfl, data_max := rfl, holding := rfl, now_le := heff_ge
      reasm_subset := fun _ he => he
      key_unexpired := fun r hr => absurd hr (hmiss hidx r) }⟩

/-! ## Section 2: Native fragment-gathering postconditions and helpers -/

/-- What a low-MTU IPv6 fragment does after `Ip.expire_key` on `IpNativeEvolvedInv`. -/
def FragBody6Native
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
    (times : IpTimes := .steady c) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (IpLayerV4.castOf cast != .unicast) .none) q) ∨
  (a = .Done ∧ s'.host = { s.host with now := eff } ∧ s'.host.now.val = t ∧
    ∃ q1 ev1, Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val field ev1 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev1 q1 ∧
      ((IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm) ∨
       (∃ ag qa ev2 q2, AgedRun6 c e4 e6 g4 g6 t q1 ag qa ∧
         SilentStep6Native (times := times) c e4 e6 r4 r6 g4 g6 t s' qa ev2 q2))) ∨
  (a = .Held ∧ s'.host = { s.host with now := eff } ∧ s'.host.now.val = t ∧
    ∃ q1 ev1, Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val field ev1 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev1 q1 ∧
      Nonempty (V6HeldNative (times := times) c e4 e6 r4 r6 g4 g6 s' q1))

/-- Full postcondition of low-MTU `v6.gather` on `IpNativeEvolvedInv`. -/
structure V6GatherNativePost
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
    (times : IpTimes := .steady c) : Prop where
  gather_ok : v6.gather (ipMem R MB) s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre,
    let eff := if now > s.host.now then now else s.host.now
    ((pre = [] ∧ s1 = s ∧ q0 = q) ∨
      (∃ k_e, pre = [IpEvolvedEv.normal (.expireReasm6 eff.val k_e none)] ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k_e none) q0 ∧
        s1.host.now = eff)) ∧
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 q0 ∧
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧
    FragBody6Native (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s1 q0 a s'

/-- Freeing a dropped IPv6 reassembly slot preserves `IpNativeEvolvedInv` on the
remaining table. -/
theorem v6_gather_free_drop_native {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s_o : StackDriven.IpState R MB) (now : U64) (p : Slice U8) (at_f : Usize)
    (heff_lt : (if now > s_o.host.now then now else s_o.host.now).val < U64.max)
    (key : reasm.Key) (hcanon : KeyCanonical key)
    (hkey_eq : keyOf key = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (heff_ge : s.host.now.val ≤ (if now > s_o.host.now then now else s_o.host.now).val)
    (atIdx : Usize) (r0 : IpReasmLowV6 R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding)
    (hat_lt0 : atIdx.val < r0.count.val) (qr0 : List (Key × Reassembly))
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv0 : ReasmInv (life := life) (ipMem R MB) rCfg r0 qr0)
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
    (hsl0 : ReasmSlices (ipMem R MB) r0 ss0 bs0)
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
    ∀ (r_x : IpReasmLowV6 R MB),
      ReasmWfExc (ipMem R MB) r_x atIdx.val →
      r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
      (∀ (bsx : Slice U8),
        (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
          bsx.length = bs0.length ∧
          ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]?) →
      (∀ (ssx : Slice reasm.Slot),
        (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hssx_len)) →
      ∃ r_f, reasm.Reassembly.free (ipMem R MB) r_x atIdx = ok r_f ∧
        IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
  intro eff qrRest host_eff r_x hwfx hcntx hdmx hholdx hbsrel hssx_eq
  let mem := ipMem R MB
  let k := Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
  obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
  have hssx := hslx.slots_ref; have hbsx := hslx.memory_ref
  obtain ⟨hssx_len, hssx_other⟩ := hssx_eq ssx hssx
  obtain ⟨hbsx_len, hbsx_other⟩ := hbsrel bsx hbsx
  have hmem_other : ∀ i, i ≠ atIdx.val →
      ∀ pos, slotBase r0.data_max.val i ≤ pos → pos < slotBase r0.data_max.val (i + 1) →
        bsx.val[pos]? = bs0.val[pos]? := hbsx_other
  have hss0_len_eq : ssx.val.length = ss0.val.length := hssx_len
  have huniq0 := hsl0.keys_distinct
  have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
      ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
        r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
        (∀ (i : Nat) (hi : i < r_x.count.val),
          SlotWfExc atIdx.val r_x.data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
        (∀ (i : Nat) (hi : i < r_x.count.val), i ≠ atIdx.val →
          ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = r_x.holding.val)) ∧
        (∀ (i j : Nat) (hi : i < r_x.count.val) (hj : j < r_x.count.val),
          i ≠ j → (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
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
    · intro i hi hilen hne hact
      have hilen0 : i < ss0.val.length := by omega
      have hsame := hssx_other i hilen hne
      rw [hsame] at hact ⊢
      obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i (by rw [← hcntx]; exact hi) hilen0 hact
      have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
        intro heq
        exact huniq0 i atIdx.val (by rw [← hcntx]; exact hi) hat_lt0 hne hact (by rw [hgath0]; rfl)
          (keyOf_inj hmt0.keyCanon (by rw [hkey0]; exact hcanon) (heq.trans (by rw [hkey0, hkey_eq])))
      refine ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, ?_⟩
      rw [hdmx]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ (by rw [← hcntx]; exact hi)) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hmem_other i hne) hmt0
    · intro k0 q0 hm0
      have hkne : k0 ≠ k := hkr (k0, q0) hm0
      obtain ⟨i, hi_act⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
      have hne : i ≠ atIdx.val := fun heq => hkne (by subst heq; exact hi_act.slot_matches.keyEq.trans (by rw [hkey0, hkey_eq]))
      have hilen : i < ssx.val.length := by rw [hss0_len_eq]; exact hi_act.lt_len
      have hsame := hssx_other i hilen hne
      refine ⟨i, by rw [hcntx]; exact hi_act.lt_count, hilen, hne, by rw [hsame]; exact hi_act.active, ?_⟩
      rw [hdmx, hsame]
      have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
        simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi_act.lt_count) hblen0
      exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hmem_other i hne) hi_act.slot_matches
  obtain ⟨r_f, hfp⟩ := reasm_free_other_exc_spec mem rCfg r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
    hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0) hpw_rest hslices
  have hinv_eff := hinv.with_now heff_ge heff_lt
  refine ⟨r_f, hfp.ok_eq, hinv_eff.with_reasm_eq r_f qrRest (hto_eq.filter _).own hfp.inv
    (hfp.count_eq.trans (hcntx.trans hcnt0)) (hfp.data_max_eq.trans (hdmx.trans hdm0))
    (hfp.holding_eq.trans (hholdx.trans hhold0))
    (fun k0 r0' hm0 => hinv.sound k0 r0' (List.mem_filter.mp hm0).1)
    (fun s0 d0 p0 i0 r0' hm0 => hinv.v4Live s0 d0 p0 i0 r0' (List.mem_filter.mp hm0).1)⟩

/-- Postcondition of the completion tail of low-MTU `v6.gather`. -/
structure GatherFinishNativePost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (eff : U64) (t : Nat) (k : Key) (r_new : Reassembly)
    (s : StackDriven.IpState R MB) (atIdx : Usize) (r_cur : IpReasmLowV6 R MB)
    (q1 : Whole.State) (host_eff : IpHostLowV6 R MB)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB)
    (times : IpTimes := .steady c) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete (ipMem R MB) r_cur atIdx
    if b4 then v6.reassembled (ipMem R MB) { s with host := host_eff, reasm := r_cur } eff atIdx
    else ok (.Done, { s with host := host_eff, reasm := r_cur })) = ok (a, s')
  host_eq : s'.host = host_eff
  outcome :
    (a = .Done ∧
     ((IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q1 ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
       (¬ ∃ n z, Finished r_new n z)) ∨
      ((∃ n z, Finished r_new n z) ∧ ∃ ag qa ev2 q2, AgedRun6 c e4 e6 g4 g6 t { q1 with held := some k } ag qa ∧
        SilentStep6Native (times := times) c e4 e6 r4 r6 g4 g6 t s' qa ev2 q2))) ∨
    (a = .Held ∧ Nonempty (V6HeldNative (times := times) c e4 e6 r4 r6 g4 g6 s' { q1 with held := some k }))

theorem v6_gather_finish_native {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 576)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i) (r_new : Reassembly)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : IpReasmLowV6 R MB)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State) (kr : Key)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] })
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv_c : ReasmInv (life := life) (ipMem R MB) rCfg r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧ (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (life := life) rCfg r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    let host_eff := { s.host with now := eff }
    ∃ a s', GatherFinishNativePost (times := times) c e4 e6 r4 r6 g4 g6 q eff t k r_new s atIdx r_cur q1 host_eff a s' := by
  intro host_eff; subst hq1_eq
  let mem := ipMem R MB
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  have hssc := hslc.slots_ref; have hbsc := hslc.memory_ref
  have hblenc := hslc.memory_fit; have hswfsc := hslc.slot_wf
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := hinv.with_now heff_ge heff_lt
  have joined : times.Reads life (q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)]) :=
    (hto_eq.filter _).join hinv.within hk_v6 r_new
  have hinv_q1 : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_cur }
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
  have hinv6_q1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)]) := by
    intro k0 r0 hm0 hk0
    simp only [List.mem_append, List.mem_singleton] at hm0
    rcases hm0 with hm_r | hpair
    · exact hinv6 k0 r0 (List.mem_filter.mp hm_r).1 hk0
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨hzok_new, hpos_new, hkey_new⟩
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
    exact ⟨.Done, { s with host := host_eff, reasm := r_cur }, {
      run_ok := v6_low_bind hcomp rfl, host_eq := rfl
      outcome := Or.inl ⟨rfl, Or.inl ⟨hinv_q1, hinv6_q1, hunf_new⟩⟩ }⟩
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
      v6_reassembled_native_of_lt_576 { s with host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_new)] }
        hinv_q1 hlt hinv6_q1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin (List.mem_append_right _ List.mem_cons_self) joined hrinv_c hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2) (hkey_new z_fin hfin_c.2.2)
    refine ⟨a', s', {
      run_ok := by refine v6_low_bind hcomp ?_; simp only [↓reduceIte]; exact hre.reassembled_ok
      host_eq := hre.host_eq
      outcome := ?_ }⟩
    rcases hre.outcome with ⟨rfl, hhd_d⟩ | ⟨rfl, ag, qa, ev2, q2, hag, hsilent⟩
    · exact Or.inr ⟨rfl, hhd_d⟩
    · rw [heff_val] at hag hsilent
      exact Or.inl ⟨rfl, Or.inr ⟨⟨_, z_fin, hfin_c⟩, ag, qa, ev2, q2, hag, hsilent⟩⟩

/-- Abandoning an overlapping IPv6 fragment preserves `IpNativeEvolvedInv` and
`ReasmV6Inv`. -/
theorem v6_gather_abandoned_overlap_native {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s_o : StackDriven.IpState R MB) (q_o : Whole.State)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (eff : U64) (key : reasm.Key) (k : Key)
    (key_kind : k = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
    (heff_val : eff.val = t) (heff_lt : eff.val < U64.max)
    (hcanon : KeyCanonical key) (hkey_eq : keyOf key = k)
    (s : StackDriven.IpState R MB) (q : Whole.State) (qrRest : List (Key × Reassembly))
    (hrest : qrRest = q.reasm.filter (fun e => decide (e.1 ≠ k)))
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (heff_ge : s.host.now.val ≤ eff.val)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (fin : (∃ a s', v6.gather (ipMem R MB) s_o now cast p h at_f = ok (a, s') ∧
        FragBody6Native (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s q a s') →
      ∃ a s', V6GatherNativePost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s')
    (atIdx : Usize) (r0 : IpReasmLowV6 R MB)
    (hcnt0 : r0.count = s.reasm.count) (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding)
    (hat_lt0 : atIdx.val < r0.count.val) (qr0 : List (Key × Reassembly))
    {rCfg : HostConfig} {life : Key → Nat}
    (hto_eq : times.Reads life q.reasm)
    (hrinv0 : ReasmInv (life := life) (ipMem R MB) rCfg r0 qr0)
    (hqr0_cases : (qr0 = q.reasm ∧ ∃ entry, (keyOf key, entry) ∈ q.reasm ∧ entry.abandoned = false) ∨
      (∀ entry : Reassembly, (keyOf key, entry) ∉ q.reasm) ∧
        qr0 = q.reasm ++ [(keyOf key, { first := eff.val, fragments := [], last := none, zero := none, abandoned := false })])
    (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
    (hss0 : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
    (hbs0 : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0)
    (hvl0 : atIdx.val < ss0.val.length) (q_base : Reassembly)
    (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key) (hmem0 : (keyOf key, q_base) ∈ qr0)
    (hmatch0 : SlotMatches (life := life) rCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) (keyOf key) q_base)
    (g : Fragment) (hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest)
    (r_next : Reassembly) (hnext_abandoned : r_next = { q_base with abandoned := true })
    (hstep1 : (¬ ∃ n z, Finished r_next n z) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag6 t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val h.field.val)
        { q with reasm := qrRest ++ [(k, r_next)] })
    (hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hqbase_key : ∀ z, q_base.zero = some z → ∀ source destination ident,
      k = Key.v6 source destination ident → destination6 z.header = destination)
    (hmk_rinv : ∀ (r_cur : IpReasmLowV6 R MB) (ssc : Slice reasm.Slot) (bsc : Slice U8),
      ReasmWf (ipMem R MB) r_cur →
      r_cur.count = r0.count → r_cur.data_max = r0.data_max → r_cur.earliest = r0.earliest →
      (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
      (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
      (∀ (h_1 : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'h_1).phase.isActive = true ∧ (ssc.val[atIdx.val]'h_1).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
        (ssc.val[atIdx.val]'h_1).key = key ∧
        SlotMatches (life := life) rCfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h_1) k r_next) →
      (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
        bsc.val[pos]? = bs0.val[pos]?) →
      ReasmInv (life := life) (ipMem R MB) rCfg r_cur (qrRest ++ [(k, r_next)]))
    (overlap_run : ∀ r, reasm.Reassembly.abandon (ipMem R MB) r0 atIdx = ok r →
      v6.gather (ipMem R MB) s_o now cast p h at_f =
        ok (.Done, { s with host := { s.host with now := eff }, reasm := r }))
    (hgath_fn0 : ∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
      ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering)
    (hov : ∃ h0 ∈ q_base.fragments, Overlap g h0) :
    ∃ a s', V6GatherNativePost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' := by
  let mem := ipMem R MB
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
  have hinv4 : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r4' } q1 :=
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
    Or.inr (Or.inl ⟨rfl, rfl, heff_val, q1, _, Or.inl rfl, hstep1 hnfin_next, Or.inl ⟨hinv4, hinv6_4⟩⟩)⟩

end NativeArrivalLowMtuV6GatherHelpers

#print axioms v6_expire_key_native_of_lt_1280
#print axioms v6_gather_free_drop_native
#print axioms v6_gather_finish_native
#print axioms v6_gather_abandoned_overlap_native

end StackGlue.Poll
