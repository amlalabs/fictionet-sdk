import IpLayer.Lemmas.Sound
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedResult
import IpLayer.Lemmas.V6.Arrive.V6GatherMoves
import IpLayer.Lemmas.V6.Arrive.V6NestedGather
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic
import IpLayer.Inv.Reasm.Builders
import IpLayer.Inv.IpInv.FrameTactic

/-! # The end of `v6.gather`

`v6_gather_finish_spec`: complete the slot and run `v6.completed`, or leave it gathering. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What finishing an IPv6 gather gives: `v6.completed` runs when the slot is complete; the arrival `a`, the state
`s'`, and what becomes of the fragment. -/
structure GatherFinishPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (q : Whole.State) (live : Prop) (eff : U64) (t : Nat) (k : FictionetSpec.Ip.Host.Key)
    (r_new : FictionetSpec.Ip.Host.Reassembly) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (atIdx : Usize)
    (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run_ok : (do
    let b4 ← reasm.Reassembly.complete mem r_cur atIdx
    if b4 then v6.completed mem { s with host := { s.host with now := eff }, reasm := r_cur } eff atIdx
    else ok (fictionet_core.layer.Arrival.Done,
      ({ s with host := { s.host with now := eff }, reasm := r_cur } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) = ok (a, s')
  clock : s'.host.now.val = t
  outcome :
    ((¬ ∃ n z, Finished r_new n z) ∧ Settles6 mem c e4 e6 g4 g6 t (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
      (V6HeldCarried mem c e4 e6 g4 g6 live) q q1 a s') ∨
    ((∃ n z, Finished r_new n z) ∧ Settles6 mem c e4 e6 g4 g6 t (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
      (V6HeldCarried mem c e4 e6 g4 g6 live) q { q1 with held := some k } a s')

/-- What becomes of a finished reassembly that ends in a fragment of another: what `v6.gather` does with that fragment,
at a host with fewer than `n` reassemblies. -/
theorem V6ReassembledNested.settles
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {live : Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {i : Usize} {k : Key} {entry : Reassembly}
    {r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cast : fictionet_interface_packets.LinkCast}
    {made : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {n : Nat}
    (nested : V6ReassembledNested mem c e4 e6 g4 g6 s q now i k entry r r1 cast made h at_f)
    (smaller : GathersBelow mem c e4 e6 g4 g6 live n) (stored : (k, entry) ∈ q.reasm) (inv : IpInv mem c e4 e6 g4 g6 s q)
    (fewer : (q.reasm.filter (fun e => decide (e.1 ≠ k))).length < n)
    (table : ReasmV6Carried (hostOf c e4 e6 g4 g6) live (q.reasm.filter (fun e => decide (e.1 ≠ k))))
    (unfinished : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)), ¬ ∃ n z, Finished e.2 n z)
    (clock : s.host.now = now) (now_lt : now.val < U64.max) {before : Whole.State} (sent : q.sent4 = before.sent4) :
    ∃ a s', v6.completed mem s now i = ok (a, s') ∧ s'.host.now = now ∧
      Settles6 mem c e4 e6 g4 g6 now.val (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
        (V6HeldCarried mem c e4 e6 g4 g6 live) before { q with held := some k } a s' := by
  have props := decode_fragment_props c e4 e6 g4 g6 made h at_f nested.decoded nested.tail
  obtain ⟨a, s', ran, s1, q0, pre, arrival⟩ := smaller { s with reasm := r1 }
    { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } fewer nested.inv table unfinished now now.val
    (by dsimp only; rw [clock, Nat.max_self]) now_lt cast made h at_f nested.decoded nested.tail nested.long
    nested.version nested.addressed nested.source nested.destination
  have at_now : s'.host.now = now := by
    have moves := (IpLayerMoves.v6_gather_moves nested.inv.memLaws ran).host
    have low := moves.clock
    have high := moves.late
    dsimp only at low high
    rw [clock] at low high
    exact UScalar.eq_of_val_eq (by omega)
  have still : WithHeld k entry { q with held := some k }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } := ⟨rfl, stored, rfl, inv.heldNone⟩
  refine ⟨a, s', nested.completed c nested.inv.memLaws clock ran, at_now, ?_⟩
  rcases arrival.body with ⟨rfl, rfl, step⟩ | ⟨-, -, -, -, step⟩ | taken
  · rcases (step_recv6_facts step).recv with ⟨silent, no_echo, why⟩ | ⟨-, -, large⟩
    · exact nested.completes.settles_dropped still arrival.pre_ok.runs arrival.pre_ok.expiries silent no_echo why
        (arrival.sent4_eq.trans sent) arrival.inv arrival.table
    · have small := props.payload_le
      unfold limit6 payloadLength6 at large
      omega
  · obtain ⟨_, facts⟩ := step_drop_full6_facts step
    have full := facts.full
    rw [IpLayerExpire.expiries_slots arrival.pre_ok.runs arrival.pre_ok.expiries] at full
    have slots := inv.slotsFrozen
    have room := IpLayerExpire.reasm_length_le inv.reasm
    have less : (q.reasm.filter (fun e => decide (e.1 ≠ k))).length < q.reasm.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_, stored, by simp⟩
    have most := List.Subperm.length_le (List.subperm_of_subset
      (arrival.inv.reasm.pairwise.imp fun apart same => apart (congrArg Prod.fst same)) arrival.pre_ok.reasm_sub)
    dsimp only at full most
    omega
  · obtain ⟨q1, step, settled⟩ := taken.next
    exact nested.completes.settles still arrival.pre_ok.runs arrival.pre_ok.expiries step (arrival.sent4_eq.trans sent)
      settled

/-- Shared tail of `v6.gather`: once the slot matches `q1.reasm`, run `complete` and (when complete)
`v6.completed`. -/
theorem v6_gather_finish_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (eff : U64) (t : Nat) (heff_val : eff.val = t) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (key : reasm.Key) (hkv6 : key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (hk_v6 : ∃ sv dv i, k = .v6 sv dv i)
    (r_new : FictionetSpec.Ip.Host.Reassembly)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    {n : Nat} (smaller : GathersBelow mem c e4 e6 g4 g6 live n)
    (fewer : (∃ n z, Finished r_new n z) → (q.reasm.filter (fun e => decide (e.1 ≠ k))).length < n)
    (hzok_new : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (hzeroLive : live → ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
    (headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header)
    (hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish)
    (hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)
    (atIdx : Usize) (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hat_lt : atIdx.val < r_cur.count.val)
    (hcnt_c : r_cur.count = s.reasm.count) (hdm_c : r_cur.data_max = s.reasm.data_max)
    (hhold_c : r_cur.holding = s.reasm.holding)
    (q1 : Whole.State)
    (hq1_eq : q1 = { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] })
    (hrinv_c : ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm)
    (hslot_c : ∀ ssc bsc,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
      ∃ (hvlc : atIdx.val < ssc.val.length),
        (ssc.val[atIdx.val]'hvlc).phase = .Gathering ∧
        (ssc.val[atIdx.val]'hvlc).key = key ∧
        SlotMatches (hostOf c e4 e6 g4 g6) r_cur.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'hvlc) k r_new) :
    ∃ a s', GatherFinishPost mem c e4 e6 g4 g6 q live eff t k r_new s atIdx r_cur q1 a s' := by
  let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
  have carriedQ1 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm := by
    rw [hq1_eq]
    exact reasmV6Carried_append_v6 (reasmV6Carried_filter hinv6 _) hzok_new hzeroLive hpos_new hkey_new
  subst heff_val
  subst hq1_eq
  obtain ⟨ssc, bsc, hslc⟩ := hrinv_c.wf.memSlices
  have hssc := hslc.slots_ref
  have hbsc := hslc.memory_ref
  have hcntc_le := hslc.count_le
  have hblenc := hslc.memory_fit
  have hswfsc := hslc.slot_wf
  obtain ⟨hvlc, hgath_c, hkey_c, hmatch_c⟩ := hslot_c ssc bsc hssc hbsc
  have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
  have hinv_q1 : IpInv mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] } :=
    IpInvFrame.inv_frame hinv_eff [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
        (by ip_frame_same [hcnt_c, hdm_c, hhold_c])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case reasm => exact hrinv_c
          case reasmV4Ok =>
            intro k0 r0' hm0 hv40
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
            · exfalso
              have hk0_eq : k0 = k := (Prod.mk.inj hpair).1
              obtain ⟨_, _, _, _, hk4⟩ := hv40; obtain ⟨_, _, _, hk6⟩ := hk_v6
              rw [hk0_eq, hk6] at hk4; cases hk4
          case sound =>
            intro k0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
            · rw [(Prod.mk.inj hpair).2]
              exact IpLayerSound.sound_of_slot hmatch_c hgath_c (hswfsc atIdx.val hat_lt)
          case v4Live =>
            intro s0 d0 p0 i0 r0 hm0
            simp only [List.mem_append, List.mem_singleton] at hm0
            rcases hm0 with hm_r | hpair
            · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
            · exfalso
              have hk0_eq : Key.v4 s0 d0 p0 i0 = k := (Prod.mk.inj hpair).1
              obtain ⟨_, _, _, hk6⟩ := hk_v6
              rw [hk6] at hk0_eq; cases hk0_eq)
  have hnf_c : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase ≠ .Free := by
    intro ssx hssx h0; rw [hssc, Result.ok.injEq] at hssx; subst hssx
    rw [hgath_c]; intro hc; cases hc
  obtain ⟨hvlc2, b4, hcomp, hb4_iff⟩ :=
    reasm_complete_spec mem r_cur atIdx hrinv_c.wf hat_lt hnf_c ssc bsc hssc hbsc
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
      { run_ok := by refine v6_step_bind hcomp rfl
        clock := rfl
        outcome := Or.inl ⟨hunf_new, .waits hinv_q1 carriedQ1 rfl⟩ }⟩
  | true =>
    obtain ⟨hhd_ne, htot_ne_c, hall_c⟩ := hb4_iff.mp rfl
    have htot_le_c : (ssc.val[atIdx.val]'hvlc).total.val ≤ r_cur.data_max.val := by
      rcases (hswfsc atIdx.val hat_lt).totalBound (by rw [hgath_c]; intro hc; cases hc) with hu | ⟨_, hle⟩
      · exact absurd hu htot_ne_c
      · exact hle
    have hblen_c : slotBase r_cur.data_max.val (atIdx.val + 1) ≤ bsc.val.length := by
      simp only [Slice.length] at hblenc
      exact Nat.le_trans (Nat.mul_le_mul_right _ hat_lt) hblenc
    obtain ⟨z_fin, hfin_c, hreasm_c⟩ :=
      reasm_complete_rfc hmatch_c hgath_c hrinv_c.wf.dataMaxAligned hblen_c hhd_ne htot_ne_c htot_le_c hall_c
    have finished : ∃ n z, Finished r_new n z := ⟨_, z_fin, hfin_c⟩
    have stored : (k, r_new) ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] :=
      List.mem_append_right _ List.mem_cons_self
    rcases
      v6_reassembled_static_spec mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_cur }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)] }
        hinv_q1 (protocolConfig6 (hostOf c e4 e6 g4 g6)) carriedQ1.1 eff rfl atIdx hat_lt ssc bsc hssc hbsc hvlc hgath_c
        (by rw [hkey_c, hkv6]) k r_new z_fin stored hmatch_c
        htot_ne_c hfin_c hreasm_c z_fin.header (headerAdmitted z_fin hfin_c.2.2)
        (hkey_new z_fin hfin_c.2.2) with ⟨a', s', hre⟩ | ⟨r_made, r_free, cast, made, h, at_f, nested⟩
    · refine ⟨a', s',
        { run_ok := by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact v6_completed_once hre.reassembled_ok
          clock := congrArg UScalar.val hre.core.now_eq
          outcome := Or.inr ⟨finished, ?_⟩ }⟩
      rcases hre.outcome with ⟨rfl, ⟨data⟩⟩ | ⟨rfl, ag, qa, ev, q2, hag, silent⟩
      · exact .held ⟨data, fun input => reasmV6Inv_filter (carriedQ1.2 input) _⟩ rfl
      · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
          intro t p group position field equal
          have below := silent.below
          rw [equal] at below
          change [Whole.Below.input (.ipv6 p group)] = [] at below
          contradiction
        exact .silent ⟨ag, qa, ev, q2, hag,
          { silent with
            table := ⟨silent.table, fun input => reasmV6Entries_of_step silent.step noFragment silent.not_kept
              (by rw [hag.reasm_eq]; exact carriedQ1.2 input)⟩ }⟩
    · have rest : (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_new)]).filter (fun e => decide (e.1 ≠ k)) =
          q.reasm.filter (fun e => decide (e.1 ≠ k)) := by simp
      obtain ⟨a', s', ran, clock, settled⟩ := nested.settles smaller stored hinv_q1
        (by dsimp only; rw [rest]; exact fewer finished) (reasmV6Carried_filter carriedQ1 _)
        (by dsimp only; rw [rest]; exact fun e inside => unfinished e (List.mem_filter.mp inside).1) rfl heff_lt (before := q) rfl
      exact ⟨a', s',
        { run_ok := by refine v6_step_bind hcomp ?_; simp only [↓reduceIte]; exact ran
          clock := congrArg UScalar.val clock
          outcome := Or.inr ⟨finished, settled⟩ }⟩

end IpLayerV6
