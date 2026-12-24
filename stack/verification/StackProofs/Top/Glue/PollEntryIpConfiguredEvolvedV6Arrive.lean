import Ipv6InterfaceLocal
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Icmp
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Param
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import StackProofs.Top.Glue.PollEntryIpTakenAccept

/-! Which IPv6 destinations are the host's, as `v6.Host.for_us6` decides. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6A (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6ArriveEvolved

variable {R MB : Usize}

private theorem natBytes_allNodes1_ev :
    natBytes 16 338958331222012082418099330867817086977 = allNodes1 := by decide

private theorem natBytes_allNodes2_ev :
    natBytes 16 338963523518870617245727861364146307073 = allNodes2 := by decide

private theorem for_us6_loop_ev
    (mem : memory.Memory (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (host : IpHostV6A R MB) (hany : host.config.any_ip = false)
    (hg6_le : host.groups6_len.val ≤ 8)
    (d : U128) (s : Slice Cidr6) (hle : host.v6_len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), host.v6_len.val - k.val ≤ n →
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        host.config.any_ip host.config.loopback host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
        host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4
        host.address_limits host.route_limits d s k ⦃ b =>
        b = (((s.val.take host.v6_len.val).drop k.val).any
              (fun c => (natBytes 16 d.val == natBytes 16 c.address.val) ||
                (natBytes 16 d.val == solicitedOf c.address)) ||
             (decide (d.val / 2 ^ 120 = 255) &&
              (host.groups6.val.take host.groups6_len.val).any (fun g => decide (g = d)))) ⦄ := by
  have hbase : ∀ (k : Usize), host.v6_len.val ≤ k.val →
      v6.Host.for_us6_loop mem host.config.gateway4 host.config.gateway6 host.config.hop_limit
        host.config.mtu host.config.path_mtu_expiry_ms host.config.reassembly_timeout_ms
        host.config.any_ip host.config.loopback host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
        host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4
        host.address_limits host.route_limits d s k ⦃ b =>
        b = (((s.val.take host.v6_len.val).drop k.val).any
              (fun c => (natBytes 16 d.val == natBytes 16 c.address.val) ||
                (natBytes 16 d.val == solicitedOf c.address)) ||
             (decide (d.val / 2 ^ 120 = 255) &&
              (host.groups6.val.take host.groups6_len.val).any (fun g => decide (g = d)))) ⦄ := by
    intro k hge_v
    rw [v6.Host.for_us6_loop]
    have hge : ¬ k < host.v6_len := by scalar_tac
    simp only [hge, ↓reduceIte]
    have hnil : (s.val.take host.v6_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    step as ⟨sh, hsh, _⟩
    have hshv : sh.val = d.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases h255 : sh = 255#u128
    · simp only [h255, ↓reduceIte]
      have hd255 : d.val / 2 ^ 120 = 255 := by rw [← hshv, h255]; rfl
      obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem host d hg6_le)
      change (do let b2 ← Host.has_group6 mem host d; if b2 then ok true else if host.config.any_ip then v6.Host.any_ip_ours6 mem host d else ok false) ⦃ _ ⦄
      rw [hb2_ok, bind_ok]
      by_cases hb2t : b2 = true
      · simp only [hb2t, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2, hb2t]
      · simp only [hb2t, Bool.false_eq_true, hany, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2]; exact (Bool.eq_false_iff.mpr hb2t).symm
    · simp only [h255, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or]
      have hne255 : d.val / 2 ^ 120 ≠ 255 := fun e => h255 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
      simp only [hne255, decide_false, Bool.false_and]
  intro n; induction n with
  | zero => intro k hk; exact hbase k (by omega)
  | succ n ih =>
    intro k hk
    by_cases hlt : k < host.v6_len
    · rw [v6.Host.for_us6_loop]; simp only [hlt, ↓reduceIte]
      have hkv : k.val < host.v6_len.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨c, hc⟩
      step with solicited_node_spec c.address as ⟨sol, _, hsolb⟩
      have hdrop : (s.val.take host.v6_len.val).drop k.val =
          c :: (s.val.take host.v6_len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [List.length_take]; simp only [Slice.length] at hle; omega)]
        congr 1; rw [List.getElem_take, hc]
      have hmatch : ((c.address = d) || (sol = d)) =
          ((natBytes 16 d.val == natBytes 16 c.address.val) || (natBytes 16 d.val == solicitedOf c.address)) := by
        rw [← hsolb, Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h1 | h2)
          · exact Or.inl (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h1).symm)
          · exact Or.inr (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h2).symm)
      by_cases hhit : ((c.address = d) || (sol = d)) = true
      · simp only [hhit, ↓reduceIte, WP.spec_ok, hdrop, List.any_cons]; rw [← hmatch, hhit]; rfl
      · simp only [hhit]
        have hf : ((c.address = d) || (sol = d)) = false := Bool.eq_false_iff.mpr hhit
        obtain ⟨k1, hk1_ok, hk1⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1' : k1.val = k.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hk1
        rw [hk1_ok, bind_ok]
        refine WP.spec_mono (ih k1 (by omega)) fun b hb => ?_
        rw [hb, hdrop, List.any_cons, ← hmatch, hf, Bool.false_or, hk1']
    · exact hbase k (by scalar_tac)

/-- Exact native IPv6 classification from the address and group contents it
reads, including the fixed all-nodes destinations. -/
theorem for_us6_native_addr_groups
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    (addresses : ∃ addrs,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok addrs ∧
      s.host.v6_len.val ≤ addrs.length ∧ addrs.val.take s.host.v6_len.val = e6)
    (off : s.host.config.any_ip = false) (loopback : s.host.config.loopback = c.loopback)
    (groupsLen : s.host.groups6_len.val ≤ 8)
    (groupsTake : s.host.groups6.val.take s.host.groups6_len.val = g6)
    (multicast : ∀ g ∈ g6, g.val / 2 ^ 120 = 255) (d : U128) :
    v6.Host.for_us6 (StackEffect.Tx.ipMem R MB) s.host d ⦃ b =>
      b = ((!interfaceLocal6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).loopback) &&
        ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) ||
          (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val))) ⦄ := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := addresses
  unfold v6.Host.for_us6
  obtain ⟨top, shifted, test⟩ := IpAddress.interfaceLocal6_test d
  rw [shifted]
  simp only [bind_ok, lift]
  have here : (!interfaceLocal6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).loopback) =
      !(decide (top &&& 65295#u128 = 65281#u128) && decide (¬ s.host.config.loopback = true)) := by
    rw [test, loopback]; show (_ || c.loopback) = _
    cases interfaceLocal6 (natBytes 16 d.val) <;> cases c.loopback <;> rfl
  rw [here]
  cases decide (top &&& 65295#u128 = 65281#u128) && decide (¬ s.host.config.loopback = true) with
  | true => simp
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  have hall1 : (d = v6.ALL_NODES_1) ↔ natBytes 16 d.val = allNodes1 := by
    rw [← natBytes_allNodes1_ev]
    have hc1 : v6.ALL_NODES_1.val = 338958331222012082418099330867817086977 := by unfold v6.ALL_NODES_1; rfl
    exact ⟨fun e => by rw [e, hc1], fun e => UScalar.eq_of_val_eq (by
      rw [hc1]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  have hall2 : (d = v6.ALL_NODES_2) ↔ natBytes 16 d.val = allNodes2 := by
    rw [← natBytes_allNodes2_ev]
    have hc2 : v6.ALL_NODES_2.val = 338963523518870617245727861364146307073 := by unfold v6.ALL_NODES_2; rfl
    exact ⟨fun e => by rw [e, hc2], fun e => UScalar.eq_of_val_eq (by
      rw [hc2]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  by_cases ha : ((d = v6.ALL_NODES_1) || (d = v6.ALL_NODES_2)) = true
  · simp only [ha, ↓reduceIte, WP.spec_ok, hostOf_own6, hostOf_groups6]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2] at ha
    rcases ha with h1 | h2
    · simp [h1]
    · simp [h2]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    change (do
      let addresses ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6
      v6.Host.for_us6_loop mem s.host.config.gateway4 s.host.config.gateway6 s.host.config.hop_limit
        s.host.config.mtu s.host.config.path_mtu_expiry_ms s.host.config.reassembly_timeout_ms
        s.host.config.any_ip s.host.config.loopback s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
        s.host.last4 s.host.last6 s.host.limit s.host.limit4 s.host.icmp s.host.payload_max
        s.host.routes4_len s.host.routes6_len s.host.now s.host.last4_until s.host.last6_until
        s.host.routes4 s.host.routes6 s.host.want_wake s.host.redirect4_src s.host.redirect4_dst
        s.host.redirect4_tos s.host.redirect4_set s.host.redirect4_gw s.host.groups4_len s.host.groups6_len
        s.host.groups4 s.host.groups6 s.host.pmtu6 s.host.path_mtu_entries s.host.has_pmtu4 s.host.has_pmtu6
        s.host.ident4 s.host.ident4_wake s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
        s.host.address_limits s.host.route_limits d addresses 0#usize) ⦃ _ ⦄
    rw [hs6, bind_ok]
    have hna : natBytes 16 d.val ≠ allNodes1 ∧ natBytes 16 d.val ≠ allNodes2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2, not_or] at ha; exact ha
    refine WP.spec_mono (for_us6_loop_ev mem s.host off
      groupsLen d s6 hs6le s.host.v6_len.val 0#usize (by simp)) ?_
    intro b hb
    rw [hb, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs6eq, groupsTake,
      hostOf_own6, hostOf_groups6, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, hna.1, hna.2, false_or]
    constructor
    · rintro (⟨x, hx, h1 | h2⟩ | ⟨_, g, hg, rfl⟩)
      · exact Or.inl ⟨x, hx, h1⟩
      · exact Or.inr (Or.inl ⟨x, hx, h2⟩)
      · exact Or.inr (Or.inr ⟨g, hg, rfl⟩)
    · rintro (⟨x, hx, h1⟩ | (⟨x, hx, h2⟩ | ⟨g, hg, hgd⟩))
      · exact Or.inl ⟨x, hx, Or.inl h1⟩
      · exact Or.inl ⟨x, hx, Or.inr h2⟩
      · have hgd' : g = d := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hgd).symm
        subst hgd'; exact Or.inr ⟨multicast g hg, g, hg, rfl⟩

end V6ArriveEvolved

end StackGlue.Poll
