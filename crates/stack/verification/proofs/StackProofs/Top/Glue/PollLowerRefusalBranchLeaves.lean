import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Driven.States
import UdpLayer.Lemmas.Sim.Bind
import IpLayer.Top.Ready
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollInitialIfaceReadback
import IpLayer.Top.LaterClock

/-! Bare IP constructor MTU coherence,
`Ip.unsent` single-entry pop framing, and IP prepare after a refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Constructor-established Bare IP MTU and medium coherence from `Stack.new`
followed by `Stack.set_loopback`. -/
theorem bareIp_mtu_coherent_of_stack_new
    (address : Std.Array U8 6#usize) (mtu : Usize)
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (initMs : U64) (loopback : Bool)
    {st0 st : Stack R MB}
    (start : Stack.new R MB .Ip address mtu sources ipv4Ids initMs = ok (some st0))
    (setLb : Stack.set_loopback st0 loopback = ok st) :
    st.link.medium = .Ip ∧
    st.link.device_mtu = UScalar.cast .U32 mtu ∧
    st.link.nd.link_mtu = UScalar.cast .U32 mtu ∧
    (UScalar.cast .U32 mtu : U32).val = mtu.val ∧
    st.ip.host.config.mtu = mtu := by
  obtain ⟨_, _, _, _, _, _, hMed, hDev, hNd, hCast, _, _, _, _, _, _, _, _, hCfg, _⟩ :=
    stack_new_set_loopback_parts .Ip address mtu sources ipv4Ids initMs loopback start setLb
  exact ⟨hMed, hDev, hNd, hCast, by rw [hCfg]; rfl⟩

/-! ## `Ip.unsent` single-entry pop frame and post-refusal IP prepare leaves -/

/-- Exact framing of `(ipLayer R MB).unsent`: it mutates only `host.icmp` via
`icmp.Icmp.pop`, decrementing `icmp.len` by 1 when nonempty (and leaving all
other IP/Host fields, including `reasm`, `deferred_at`, `retry`, and clocks,
verbatim unchanged). -/
theorem ip_unsent_pop_frame {ip ipNext : StackDriven.IpState R MB} {tick : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipLayer R MB).unsent ip tick why = ok ipNext) :
    ipNext = { ip with host := { ip.host with icmp := ipNext.host.icmp } } ∧
    ipNext.host.icmp.queue = ip.host.icmp.queue ∧
    ipNext.host.icmp.bytes = ip.host.icmp.bytes ∧
    ipNext.host.icmp.count = ip.host.icmp.count ∧
    ipNext.host.icmp.size = ip.host.icmp.size ∧
    (ip.host.icmp.len = 0#usize → ipNext = ip) ∧
    (0 < ip.host.icmp.len.val → ipNext.host.icmp.len.val = ip.host.icmp.len.val - 1) ∧
    (ip.host.icmp.len = 1#usize → ipNext.host.icmp.len = 0#usize) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem R MB) ip tick why = ok ipNext at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  obtain ⟨ic, hic, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  unfold icmp.Icmp.pop at hic
  by_cases hz : ip.host.icmp.len = 0#usize
  · simp only [hz, ↓reduceIte, ok.injEq] at hic
    subst hic
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · intro hpos; rw [hz] at hpos; simp at hpos
    · intro h1; rw [hz] at h1; cases h1
  · simp only [hz, ↓reduceIte] at hic
    obtain ⟨i, _, hic⟩ := Library.bind_ok_inv hic
    obtain ⟨i1, _, hic⟩ := Library.bind_ok_inv hic
    obtain ⟨i2, hi2, hic⟩ := Library.bind_ok_inv hic
    cases Library.ok_inj hic
    have hsub := Library.sub_val hi2
    have h1v : (1#usize).val = 1 := rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun h0 => (hz h0).elim, ?_, ?_⟩
    · intro _; dsimp only; omega
    · intro h1; dsimp only; apply UScalar.eq_of_val_eq
      have hlen1 : ip.host.icmp.len.val = 1 := by rw [h1]; rfl
      have h0v : (0#usize).val = 0 := rfl
      omega

/-- Any `some unit` offer from `(ipLayer R MB).prepare` requires a nonempty
ICMP queue (`0 < ip.host.icmp.len.val`). -/
theorem ip_prepare_some_implies_len_pos {ip0 ip : StackDriven.IpState R MB} {tick : U64}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    (hprep : (ipLayer R MB).prepare ip0 tick = ok (some unit, ip)) :
    0 < ip.host.icmp.len.val := by
  have front := ip_prepare_some_front hprep
  unfold icmp.Icmp.front at front
  by_contra none_
  have empty : ip.host.icmp.len = 0#usize := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_)
  rw [ite_eq_left empty] at front
  cases Library.ok_inj front

private abbrev StackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize)
    (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB) (Array PathMtu4 61#usize)
    (Array Pmtu6 61#usize)

private theorem host_tick_now_le {h h' : StackHost R MB} {now res : U64}
    (ht : Host.tick (ipMem R MB) h now = ok (res, h')) :
    h' = { h with now := h'.now } ∧ h'.now.val ≤ max (Machines.callNow now).val h.now.val := by
  unfold Host.tick at ht
  rw [Machines.call_time_eq, Std.bind_ok] at ht
  split at ht
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨rfl, by dsimp only; exact Nat.le_max_left _ _⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨rfl, Nat.le_max_right _ _⟩

private theorem callNow_idem (tick : U64) :
    Machines.callNow (Machines.callNow tick) = Machines.callNow tick := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val, min_assoc, min_self]

/-- Unconditional no-offer theorem for an empty ICMP queue with future
reassembly: regardless of `want_wake`, static routes, PMTU, or
clock ceiling, `(ipLayer R MB).prepare ip tick` can never offer `some next`. -/
theorem ip_prepare_none_of_empty_icmp_and_reasm_future
    {ip ipReady : StackDriven.IpState R MB} {tick : U64}
    {next : layer.Header (fictionet_interface_packets.Frame U32)}
    (empty : ip.host.icmp.len = 0#usize)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest) :
    (ipLayer R MB).prepare ip tick ≠ ok (some next, ipReady) := by
  intro hprep
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) ip tick = ok (some next, ipReady) at hprep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hprep
  rw [Machines.call_time_eq, Std.bind_ok] at hprep
  set now1 := Machines.callNow tick with hnow1
  obtain ⟨iw, _, hprep⟩ := Library.bind_ok_inv hprep
  simp only [lift, bind_ok] at hprep
  obtain ⟨hr, hhr, hprep⟩ := Library.bind_ok_inv hprep
  have hhrParts : hr.icmp = ip.host.icmp ∧ hr.now.val ≤ max now1.val ip.host.now.val := by
    split at hhr
    · unfold Host.set_now at hhr
      rw [Machines.call_time_eq, hnow1, callNow_idem, ← hnow1, Std.bind_ok] at hhr
      obtain ⟨clock, pick, hhr⟩ := Library.bind_ok_inv hhr
      have hClock := IpLayerHost.later_clock_val pick
      dsimp only at hClock
      obtain ⟨⟨_, _⟩, _, hhr⟩ := Library.bind_ok_inv hhr
      simp only [uncurry_apply_pair] at hhr
      split at hhr <;> (cases Library.ok_inj hhr; exact ⟨rfl, by dsimp only; omega⟩)
    · cases Library.ok_inj hhr; exact ⟨rfl, Nat.le_max_right _ _⟩
  obtain ⟨h1, hh1, hprep⟩ := Library.bind_ok_inv hprep
  have hh1Parts : h1.icmp = ip.host.icmp ∧ h1.now.val ≤ max now1.val ip.host.now.val := by
    unfold Host.path_mtu_clock at hh1
    split at hh1
    · obtain ⟨⟨_, hx⟩, ht, hh1⟩ := Library.bind_ok_inv hh1
      cases Library.ok_inj hh1
      obtain ⟨heq, hle⟩ := host_tick_now_le ht
      rw [hnow1, callNow_idem, ← hnow1] at hle
      have hle1 : h1.now.val ≤ max now1.val hr.now.val := hle
      exact ⟨by rw [heq]; exact hhrParts.1,
        Nat.le_trans hle1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, hhrParts.2⟩)⟩
    · cases Library.ok_inj hh1; exact hhrParts
  obtain ⟨h2, hh2, hprep⟩ := Library.bind_ok_inv hprep
  have hh2Eq : h2 = h1 := by
    have h0 : h1.icmp.len = 0#usize := by rw [hh1Parts.1, empty]
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh2
    exact hh2.symm
  rw [hh2Eq] at hprep
  obtain ⟨self1, hself1, hprep⟩ := Library.bind_ok_inv hprep
  have hself1Icmp : self1.host.icmp.len = 0#usize := by
    rcases reasmFut with hmax | hfut
    · simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hself1
      subst hself1; dsimp only; rw [hh1Parts.1, empty]
    · split at hself1
      · obtain ⟨eff, heff, hself1⟩ := Library.bind_ok_inv hself1
        obtain ⟨i20, hi20, hself1⟩ := Library.bind_ok_inv hself1
        have heffLe : eff.val ≤ max now1.val ip.host.now.val := by
          split at heff <;> (cases Library.ok_inj heff; omega)
        unfold reasm.Reassembly.wake at hi20
        cases Library.ok_inj hi20
        have hNotLe : ¬ (ip.reasm.earliest ≤ eff) := by
          have hfutV : (core.cmp.impls.OrdU64.max now1 ip.host.now).val < ip.reasm.earliest.val := hfut
          rw [core.cmp.impls.OrdU64.max_val] at hfutV
          intro hle; have : ip.reasm.earliest.val ≤ eff.val := hle; omega
        simp only [hNotLe, ↓reduceIte, ok.injEq] at hself1
        subst hself1; dsimp only; rw [hh1Parts.1, empty]
      · cases Library.ok_inj hself1; dsimp only; rw [hh1Parts.1, empty]
  obtain ⟨o, ho, hprep⟩ := Library.bind_ok_inv hprep
  have hoNone : o = none := by
    unfold icmp.Icmp.front at ho
    simp only [hself1Icmp, ↓reduceIte, ok.injEq] at ho
    exact ho.symm
  subst hoNone
  cases (Library.ok_pair_inj hprep).1

/-- After `Ip.unsent` pops a single-entry ICMP queue (`ip.host.icmp.len = 1`)
with future reassembly, `(ipLayer R MB).prepare ipNext tick` can never offer a
successor at the same tick. -/
theorem ip_prepare_after_unsent_single_entry_no_offer
    {ip ipNext ipReady : StackDriven.IpState R MB} {tick : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    {next : layer.Header (fictionet_interface_packets.Frame U32)}
    (discarded : (ipLayer R MB).unsent ip tick why = ok ipNext)
    (single : ip.host.icmp.len = 1#usize)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest) :
    (ipLayer R MB).prepare ipNext tick ≠ ok (some next, ipReady) := by
  have hPop := ip_unsent_pop_frame discarded
  have hZero : ipNext.host.icmp.len = 0#usize := hPop.2.2.2.2.2.2.2 single
  have hReasm' : ipNext.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ipNext.host.now < ipNext.reasm.earliest := by
    rw [hPop.1]; exact reasmFut
  exact ip_prepare_none_of_empty_icmp_and_reasm_future hZero hReasm'

/-- Necessary queue-depth lower bound for a ready successor after `Ip.unsent`:
under settled reassembly, any surviving offer `some next` forces
`2 ≤ ip.host.icmp.len.val`. -/
theorem ip_unsent_ready_successor_requires_two_entries
    {ip0 ip ipNext ipReady : StackDriven.IpState R MB} {tick : U64}
    {unit next : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (prepared : (ipLayer R MB).prepare ip0 tick = ok (some unit, ip))
    (discarded : (ipLayer R MB).unsent ip tick why = ok ipNext)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest)
    (nextOffer : (ipLayer R MB).prepare ipNext tick = ok (some next, ipReady)) :
    2 ≤ ip.host.icmp.len.val := by
  have hPos := ip_prepare_some_implies_len_pos prepared
  by_contra hLt2
  have hOne : ip.host.icmp.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    have h1v : (1#usize).val = 1 := rfl
    omega
  exact ip_prepare_after_unsent_single_entry_no_offer discarded hOne reasmFut nextOffer

#print axioms bareIp_mtu_coherent_of_stack_new
#print axioms ip_unsent_pop_frame
#print axioms ip_prepare_some_implies_len_pos
#print axioms ip_prepare_none_of_empty_icmp_and_reasm_future
#print axioms ip_prepare_after_unsent_single_entry_no_offer
#print axioms ip_unsent_ready_successor_requires_two_entries

end StackGlue.Poll
