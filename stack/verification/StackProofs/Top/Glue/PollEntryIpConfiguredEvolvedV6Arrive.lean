import IpLayer.Top.Fragment.Refused
import StackProofs.Top.Glue.PollAnyIpNoneTaken6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Deliver
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6GatherSwept
import IpLayer.Lemmas.V6.Arrive.V6ArriveCarried
import Ipv6InterfaceLocal

/-! Evolved IPv6 arrival (`v6.arrive`) directly on `IpEvolvedInv` with arbitrary
live static routes `r4`/`r6`, combining malformed/parameter-problem handling,
whole-packet delivery (`v6_deliver_evolved`), and fragment gathering
(`v6_gather_evolved_swept`), plus the explicit `Host.set_now` clock-regression witness
when `r6 ≠ [] ∧ (callNow now).val < s.host.now.val`. -/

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

/-- The same at either setting of `any_ip`, for a destination that is not taken in. -/
theorem for_us6_native_not_taken
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    (addresses : ∃ addrs,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok addrs ∧
      s.host.v6_len.val ≤ addrs.length ∧ addrs.val.take s.host.v6_len.val = e6)
    (addresses4 : ∃ addrs,
      (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok addrs ∧
      s.host.v4_len.val ≤ addrs.length ∧ addrs.val.take s.host.v4_len.val = e4)
    (groupsLen : s.host.groups6_len.val ≤ 8)
    (groupsTake : s.host.groups6.val.take s.host.groups6_len.val = g6)
    (multicast : ∀ g ∈ g6, g.val / 2 ^ 120 = 255) (d : U128)
    (none : (ipAdmissionView s.host).takes6 d = false)
    (loopback : s.host.config.loopback = c.loopback) :
    v6.Host.for_us6 (StackEffect.Tx.ipMem R MB) s.host d ⦃ b =>
      b = ((!interfaceLocal6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).loopback) &&
        ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) ||
          (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val))) ⦄ := by
  obtain ⟨answer, run, value⟩ := ok_of_spec (for_us6_native_addr_groups (c := c) (e4 := e4)
    (g4 := g4) (s := { s with host := anyIpOff s.host }) addresses rfl loopback groupsLen groupsTake multicast d)
  obtain ⟨addrs4, read4, fits4, _⟩ := addresses4
  obtain ⟨addrs6, read6, fits6, _⟩ := addresses
  have whole4 : addrs4 = s.host.v4.to_slice := (Library.ok_inj read4).symm
  have whole6 : addrs6 = s.host.v6.to_slice := (Library.ok_inj read6).symm
  subst whole4 whole6
  rw [for_us6_none_taken (by simpa using fits4) (by simpa using fits6) none run]
  simpa using value

/-- `v6.Host.for_us6` directly on `IpEvolvedInv`, with `any_ip` off or without an IPv6 route. -/
theorem for_us6_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (plain6 : c.any_ip = false ∨ r6 = []) (d : U128) :
    v6.Host.for_us6 (StackEffect.Tx.ipMem R MB) s.host d ⦃ b =>
      b = ((!interfaceLocal6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).loopback) &&
        ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) ||
          (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val))) ⦄ :=
  for_us6_native_not_taken hinv.addr6 hinv.addr4 hinv.groups6Len hinv.groups6Take
    (fun g member => (hinv.cfgOk.groups6_ok g member).1) d
    (plain6.elim (fun off => IpAdmissionView.takes6_off (by rw [← hinv.cfgEq] at off; exact off) d)
      fun noRoute => IpAdmissionView.takes6_no_route (hinv.routes6Take.trans noRoute) d)
    (by rw [hinv.cfgEq])

/-- Combined evolved postcondition of `v6.arrive` on `IpEvolvedInv`. -/
def ArriveBody6Evolved
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop :=
  (match (generalizing := false) a with | .Refused _ => False | _ => True) ∧
  ((a = .Done ∧ s' = s ∧ LeftOwed (StackEffect.Tx.ipMem R MB) s.host now ∧
      ((∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
       (∃ err, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err))) ∨
   (∃ s1 q0 pre,
      ((∃ at_f : Nat × Nat, walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6)
              40 6 true = .fragment at_f.1 at_f.2 ∧
          EvolvedFragmentEnds (IpEvolvedStep c₀) c₀
            (DroppedFirst6 (hostOf c e4 e6 g4 g6) st.q (wire p.val) at_f.1 ∧ a = .Done ∧ s' = s)
            (datagramKey6 (wire p.val) at_f.1) t s st s1 q0 pre) ∨
       (NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) ∧ ∃ preW, pre = preW.map IpEvolvedEv.normal ∧
          SettlePreEvolved c e4 e6 r4 r6 g4 g6 t s s1 st.q q0 preW)) ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧
      ∃ ev sg6 q',
        ¬ ev.Reconfig ∧
        (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 t (some gw.bv)) ∧
        (sg6 ≠ none → (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t) ∧
        Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q0 ev q' ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
        (((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ s'.host.now = s1.host.now) ∨
         ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ s'.host.now.val = t)) ∧
        ((a = .Done ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
            ((IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm) ∨
             (∃ ag qa ev2 sg6_2 q2, s'.host.now.val = t ∧ AgedRun6 c e4 e6 g4 g6 t q' ag qa ev2 ∧
               SilentStep6Evolved c e4 e6 r4 r6 g4 g6 t s' q0 qa ev2 sg6_2 q2))) ∨
         (∃ u u', a = .Up u ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧
            ReadUp6 u u' ∧
            (∀ pr dg, u = .Upward (.Transport pr dg) →
              40 ≤ dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 6 ∧
              (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire dg.packet.val) pr.val pos) ∧
              limit6 (wire dg.packet.val) ≤ U32.max) ∧
            IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm) ∨
         (a = .Held ∧ s'.host.now.val = t ∧ (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
            Nonempty (V6HeldEvolved c e4 e6 r4 r6 g4 g6 s' q')))))

/-- Full native `v6.arrive` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`, preserving retained legacy IPv4 owed frames and reassemblies. -/
theorem v6_arrive_evolved
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (htie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (hcnt_pos : 0 < s.host.icmp.count.val) (plain6 : c.any_ip = false ∨ r6 = [])
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s', v6.arrive (StackEffect.Tx.ipMem R MB) s now link p = ok (a, s') ∧
      ArriveBody6Evolved c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := by
  let mem := StackEffect.Tx.ipMem R MB
  have htc : t = max (min now.val (U64.max - 1)) s.host.now.val := by omega
  have hquiet_done : NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) st.q →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ArriveBody6Evolved c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := fun none_ hstep harr =>
    ⟨.Done, s, harr, trivial, Or.inr ⟨s, st.q, [], Or.inr ⟨none_, [], rfl, settlePreEvolved_nil hinv⟩, hinv, hinv6,
      .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, none, st.q, (by intro hr; cases hr),
      (fun _ h => by cases h), (fun h => absurd rfl h), hstep, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hinv, hinv6⟩⟩⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err refusal =>
    have hraw : match (generalizing := false) refusal with
        | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
        | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err | none => False := by
      cases refusal <;> exact hdec_spec
    have hnone : NoFragment6 (hostOf c e4 e6 g4 g6) (wire p.val) := .of_refusal hraw
    have hnot_acc : ∀ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos → pr = 50 ∨ pr = 51 :=
      reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire p.val) refusal hraw
    have hstep_quiet (whole : WellFormed6 (wire p.val) → Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) →
        ∀ position field, walkFrom (hostOf c e4 e6 g4 g6) (wire p.val)
        (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true ≠ .fragment position field) :
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q (.recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none) st.q :=
      recv6_silent hnot_acc fun position ⟨well, ours, ⟨field, walk⟩, _⟩ => (whole well ours position field walk).elim
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact v6_step_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none => exact hquiet_done hnone (hstep_quiet fun well _ => hfix_spec.elim (fun e => absurd well.1 (Nat.not_le.mpr e.1)) fun e => absurd well.2.1 e.2.2) (by unfold v6.arrive; exact v6_step_bind hdec_ok (v6_step_bind hends_eq rfl))
    | some fixed =>
      have hfx := Ipv6FixedFields.of hfix_spec
      have h40p : 40 ≤ p.length := by simpa [wire_length] using hfx.len_ge_40
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      have haddr_reads := addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val)
      rw [source6_eq (wire p.val) hfx.len_ge_40, destination6_eq (wire p.val) hfx.len_ge_40,
        show v6Src (wire p.val) = fixed.source.val from hfx.source_eq.symm,
        show v6Dst (wire p.val) = fixed.destination.val from hfx.destination_eq.symm] at haddr_reads
      by_cases hsok : bsok = true
      · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_evolved hinv plain6 fixed.destination)
        by_cases hus : b_us = true
        · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) :=
            haddr_reads.mpr ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
          obtain ⟨op, hop_eq, hop_ok, hop_spec⟩ : ∃ op, IpEffect.problemOf refusal = op ∧ v6.problem_of refusal = ok op ∧
              match op with
              | none => ∀ err, Ipv6Walk.spec6 refusal = some err → err = .truncated ∨ err = .badVersion ∨
                  (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent
              | some prob =>
                ∃ err, Ipv6Walk.spec6 refusal = some err ∧
                  prob.code.val ≤ 3 ∧
                  err.report = .parameterProblem prob.code.val prob.pointer.val ∧
                  (prob.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :=
            ⟨_, rfl, IpEffect.problem_of_eq refusal, problemOf_report refusal⟩
          cases op with
          | none =>
            exact hquiet_done hnone
              (hstep_quiet fun well _ => no_fragment_of_silent_refusal c e4 e6 g4 g6 (wire p.val) refusal hraw hop_eq well) (by
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]; exact v6_step_bind hop_ok rfl)
          | some prob =>
            obtain ⟨err, hspec_eq, hcle, hrep_eq, hgrp_iff⟩ := hop_spec
            have herr_c : Ipv6HasError Ipv6Walk.C (wire p.val) err := by
              cases refusal with
              | OptionLimit _ => simp [Ipv6Walk.spec6] at hspec_eq
              | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
              | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
              | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
              | IpsecMalformed _ | JumboMalformed _ =>
                simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec_eq
                subst hspec_eq; exact hdec_spec
            have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err :=
              (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) err).mpr herr_c
            have hpar_from : ∀ (hx : IpHostV6A R MB) (qx : Whole.State),
                IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
                hx.icmp.len.val < hx.icmp.count.val → s.host.now.val ≤ hx.now.val → hx.now.val ≤ t →
                ∃ h' ev sg6 q', (do
                    let (now1, h1) ← Host.tick mem hx now
                    let h2 ← v6.parameter mem h1 now1 link p prob
                    ok ((fictionet_core.layer.Arrival.Done : fictionet_core.layer.Arrival
                      (fictionet_interface_datagrams.Up
                        (fictionet_interface_datagrams.Datagram (Slice U8))
                        (fictionet_interface_datagrams.Errored (Slice U8)))
                      fictionet_interface_packets.Taken), ({ s with host := h2, reasm := s.reasm } : StackDriven.IpState R MB))) =
                    ok (fictionet_core.layer.Arrival.Done, { s with host := h' }) ∧
                  ¬ ev.Reconfig ∧
                  (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 t (some gw.bv)) ∧
                  Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qx ev q' ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv6 (wire p.val) (IpLayerV4.castOf link != .unicast))] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [] ∧
                  (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = t ∧
                  IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
                  q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
              intro hx qx hinvx hroomx hge hle
              let eff : U64 := if now > hx.now then now else hx.now
              have htick : Host.tick mem hx now = ok (eff, { hx with now := eff }) := by
                unfold Host.tick; rw [call_time_eq, bind_ok, callNow_of_lt (by omega)]; dsimp only [eff]; split_ifs <;> rfl
              have heff_val : eff.val = t := by
                have hle' : hx.now.val ≤ max now.val s.host.now.val := ht ▸ hle
                rw [ht]; dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · have : ¬ (hx.now.val < now.val) := hg; omega
              have heff_ge : hx.now.val ≤ eff.val := by
                dsimp only [eff]; split_ifs with hg
                · have : hx.now.val < now.val := hg; omega
                · exact le_refl _
              have hinv_eff := hinvx.with_now heff_ge (by rw [heff_val]; exact ht_lt)
              obtain ⟨h', hpar_ok, hcore', _, _, _, hpar_res⟩ :=
                v6_parameter_evolved { s with host := { hx with now := eff } } qx eff link p prob
                  err hinv_eff rfl h40p hfx.version_6 haddr herr_host hcle hrep_eq hgrp_iff
              rcases hpar_res with ⟨owe, sg6, q', hroute_p, hstep_p, hinv', _⟩ | ⟨_, hlen_eq⟩
              · have hnow' : h'.now.val = t := by rw [hcore'.now_eq]; exact heff_val
                have hq_fields : q'.reasm = qx.reasm ∧ q'.sent4 = qx.sent4 := by
                  obtain ⟨_, hq'⟩ := hstep_p; rw [hq']; exact ⟨rfl, rfl⟩
                refine ⟨h', _, sg6, q', v6_step_bind htick (v6_step_bind hpar_ok rfl),
                  (by intro hr; cases hr), (fun gw hgw => by rw [← heff_val]; exact hroute_p gw hgw),
                  hstep_p, rfl, rfl, rfl, rfl, by show some eff.val = some t; rw [heff_val], hnow',
                  hinv', hq_fields.1, hq_fields.2⟩
              · exfalso; change hx.icmp.len.val = hx.icmp.count.val at hlen_eq; omega
            have harr_pre : ∀ (k : Result (fictionet_core.layer.Arrival
                  (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
                    (fictionet_interface_datagrams.Errored (Slice U8)))
                  fictionet_interface_packets.Taken × StackDriven.IpState R MB)),
                (if s.host.icmp.len >= s.host.icmp.count then do
                   let h ← Host.settle_owed mem s.host now
                   if h.icmp.len >= h.icmp.count then ok (fictionet_core.layer.Arrival.Done, { s with host := h, reasm := s.reasm })
                   else do
                     let (now1, h1) ← Host.tick mem h now
                     let h2 ← v6.parameter mem h1 now1 link p prob
                     ok (fictionet_core.layer.Arrival.Done, { s with host := h2, reasm := s.reasm })
                 else do
                   let (now1, h1) ← Host.tick mem s.host now
                   let h2 ← v6.parameter mem h1 now1 link p prob
                   ok (fictionet_core.layer.Arrival.Done, ({ s with host := h2, reasm := s.reasm } : StackDriven.IpState R MB))) = k →
                v6.arrive mem s now link p = k := by
              intro k hk; rw [← hk]
              unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
              dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
              refine v6_step_bind hus_ok ?_; rw [v6_if_t hus]
              refine v6_step_bind hop_ok ?_; rfl
            by_cases hfull : s.host.icmp.len >= s.host.icmp.count
            · obtain ⟨settled⟩ := settle_owed_evolved hinv now t
              have hcnt_eq : settled.ring.count = s.host.icmp.count := by
                have h1 := settled.inv.ringFrozen; have h2 := hinv.ringFrozen
                rw [settled.stateEq] at h1; exact UScalar.eq_of_val_eq (by dsimp only at h1; omega)
              by_cases hfull1 : settled.ring.len >= settled.ring.count
              · have hds : settled.drops = [] := by
                  have h1 : settled.state.owed.length = settled.ring.len.val := settled.inv.owed.frames_len
                  have h2 : st.q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
                  have h3 := congrArg List.length settled.owedEq; rw [List.length_append] at h3
                  have h4 : settled.ring.count.val ≤ settled.ring.len.val := hfull1
                  have hle_cnt : s.host.icmp.len.val ≤ s.host.icmp.count.val := hinv.owed.len_le
                  rw [hcnt_eq] at h4
                  cases hd : settled.drops with
                  | nil => rfl
                  | cons _ _ => simp only [hd, List.length_cons] at h3; omega
                obtain ⟨hn', hi'⟩ := settled.none_dropped hds
                have harr_bail : v6.arrive mem s now link p = ok (.Done, s) := by
                  have h0 : v6.arrive mem s now link p =
                      ok (.Done, { s with host := { s.host with icmp := settled.ring, now := settled.clock } }) := by
                    apply harr_pre; simp only [hfull, ↓reduceIte]
                    have hsr : Host.settle_owed mem s.host now = ok { s.host with icmp := settled.ring, now := settled.clock } := settled.run
                    rw [hsr, bind_ok]
                    show (if settled.ring.len >= settled.ring.count then _ else _) = _; simp only [hfull1, ↓reduceIte]
                  rw [h0, hi', hn']
                refine ⟨.Done, s, harr_bail, trivial, Or.inl ⟨rfl, rfl, ?_, Or.inr ⟨err, herr_host⟩⟩⟩
                obtain ⟨entries, active, o, hre, hac, hff⟩ := settled.ring_eq
                have hpos : 0 < s.host.icmp.len.val := by
                  have h2 : s.host.icmp.count.val ≤ s.host.icmp.len.val := hfull; omega
                exact ⟨entries, active, o, settled.ring, hre, hac, hff, by rw [hi']; exact hpos⟩
              · have hroom1 : settled.ring.len.val < settled.ring.count.val := by
                  have : ¬ (settled.ring.count.val ≤ settled.ring.len.val) := fun hc => hfull1 hc; omega
                have hn_ge : s.host.now.val ≤ settled.clock.val := by
                  by_cases hd : settled.drops = []
                  · rw [(settled.none_dropped hd).1]
                  · rw [settled.now_eq hd]; exact Nat.le_max_right _ _
                have hn_le : settled.clock.val ≤ t := by
                  calc settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
                        by_cases hd : settled.drops = []
                        · rw [(settled.none_dropped hd).1]; exact Nat.le_max_right _ _
                        · exact (settled.now_eq hd).le
                    _ = t := htc.symm
                have hq0 := settled.stateEq
                obtain ⟨h', ev, sg6, q', hk, hnr, hrt, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', _⟩ :=
                  hpar_from { s.host with icmp := settled.ring, now := settled.clock } settled.state settled.inv hroom1 hn_ge hn_le
                have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                  apply harr_pre; simp only [hfull, ↓reduceIte]
                  have hsr : Host.settle_owed mem s.host now = ok { s.host with icmp := settled.ring, now := settled.clock } := settled.run
                  rw [hsr, bind_ok]
                  show (if settled.ring.len >= settled.ring.count then _ else _) = _; simp only [hfull1, ↓reduceIte]; exact hk
                have hsp : SettlePreEvolved c e4 e6 r4 r6 g4 g6 t s
                    { s with host := { s.host with icmp := settled.ring, now := settled.clock } } st.q settled.state
                    (settled.drops.map (Whole.Ev.outTooBig t)) :=
                  { runs := settled.runs
                    no_reconfig := fun ev' hev' => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev'; intro hr; cases hr
                    below_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
                    above_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
                    up_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
                    down_nil := by simp [Whole.whole, Machines.Rfc.ofSteps]
                    at_t := fun ev' hev' tx htx => by
                      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev'
                      change some t = some tx at htx; injection htx with h; exact h.symm
                    inv := settled.inv
                    reasm_eq := by rw [hq0]
                    clock_move := by
                      by_cases hd : settled.drops = []
                      · exact Or.inl ⟨by simp [hd], (settled.none_dropped hd).1⟩
                      · exact Or.inr ⟨by simp [hd], (settled.now_eq hd).trans htc.symm⟩ }
                exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                  Or.inr ⟨{ s with host := { s.host with icmp := settled.ring, now := settled.clock } }, settled.state,
                    (settled.drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal,
                    Or.inr ⟨hnone, _, rfl, hsp⟩, settled.inv, by rw [hq0]; exact hinv6, ev, sg6, q', hnr, hrt,
                    (fun _ => htm), hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
                    Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr', hq0]; exact hinv6⟩⟩⟩⟩
            · have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by
                have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := fun hc => hfull hc; omega
              obtain ⟨h', ev, sg6, q', hk, hnr, hrt, hstep_p, hbel, habv, hdwn, hup, htm, hnow', hinv', hqr', _⟩ :=
                hpar_from s.host st.q hinv hroom (le_refl _) (by rw [ht]; exact Nat.le_max_right _ _)
              have harr_par : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                apply harr_pre; simp only [hfull, ↓reduceIte]; exact hk
              exact ⟨.Done, { s with host := h' }, harr_par, trivial,
                Or.inr ⟨s, st.q, [], Or.inr ⟨hnone, [], rfl, settlePreEvolved_nil hinv⟩, hinv, hinv6, ev, sg6, q', hnr, hrt,
                  (fun _ => htm), hstep_p, hbel, habv, hdwn, Or.inr ⟨htm, hnow'⟩,
                  Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6⟩⟩⟩⟩
        · exact hquiet_done hnone
            (hstep_quiet fun _ ours => absurd (hus_val.trans (haddr_reads.mp ours).2) hus) (by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
      · exact hquiet_done hnone
          (hstep_quiet fun _ ours => absurd (hsrc_ok_iff.mpr (haddr_reads.mp ours).1) hsok) (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_eq ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq, _⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean; by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hend_w : h.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
    have hsrc_w : h.source.val = v6Src (wire p.val) := hsrc_eq
    have hdst_w : h.destination.val = v6Dst (wire p.val) := hdst_eq
    have hend_le : h.end.val ≤ p.length := by rw [hend_w]; simpa [wire_length] using hcond.2.1
    have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        v6ValidJumboField (wire p.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean; rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
      · rw [v6_if_t h42] at hmean; cases hmean
      · rw [v6_if_f h42] at hmean
        by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
            48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
        · rw [v6_if_t h48] at hmean; cases hmean
        · rw [v6_if_f h48] at hmean; dsimp only at hmean
          cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
              true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
              (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
            (rw [hws] at hmean; cases hmean)
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t0 =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean; have ht0 : m.tail = t0 := by rw [← hmean]
        rw [← ht0, hmtail]; rfl
    have hends_ok : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_evolved hinv plain6 h.destination)
      by_cases hus : b_us = true
      · have haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val),
            source6_eq _ hcond.1, destination6_eq _ hcond.1, ← hsrc_w, ← hdst_w]
          exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
        cases htl : h.tail with
        | Fragment at_f =>
          obtain ⟨a, s', hgc⟩ := v6_gather_evolved_swept hHost hR4Eq hR6Eq hinv hinv6 hunf hns htie plain4
            now t ht ht_lt link p h at_f hdec_ok htl h40p hcond.2.2 haddr hsrc_w hdst_w
          obtain ⟨eff, s1, q0, pre, heff_val, hpre, hinv1, hinv6_1, hbody⟩ := hgc.after_pre
          have hwalk := (decode_fragment_props c e4 e6 g4 g6 p h at_f hdec_ok htl).walk_eq
          have harr_ok : v6.arrive mem s now link p = ok (a, s') := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact hgc.run
          rcases hbody with ⟨rfl, hs_eq, _, hst⟩ | ⟨rfl, _, hnow', hi, hst⟩ | ⟨rfl, hnow', _, _, _, _, q1, hst1, _, hrest⟩ |
              ⟨rfl, hnow', _, _, _, _, q1, hst1, _, hhd_d, _⟩
          · exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1,
                .recv6 (wire p.val) (IpLayerV4.castOf link != .unicast) .none, none, q0, (by intro hr; cases hr),
                (fun _ h => by cases h), (fun h => absurd rfl h), hst, rfl, rfl, rfl,
                Or.inl ⟨rfl, by rw [hs_eq]⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨by rw [hs_eq]; exact hinv1, hinv6_1⟩⟩⟩⟩
          · exact ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, none, q0, (by intro hr; cases hr),
                (fun _ h => by cases h), (fun h => absurd rfl h), hst, rfl, rfl, rfl,
                Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, Or.inl ⟨hi, hinv6_1⟩⟩⟩⟩
          · refine ⟨.Done, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, none, q1, (by intro hr; cases hr),
                (fun _ h => by cases h), (fun h => absurd rfl h), hst1, rfl, rfl, rfl,
                Or.inr ⟨rfl, hnow'⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩⟩
            rcases hrest with ⟨hi, hi6, _⟩ | ⟨ag, qa, ev2, sg6_2, q2, hag, hsilent⟩
            · exact Or.inl ⟨hi, hi6⟩
            · exact Or.inr ⟨ag, qa, ev2, sg6_2, q2, hnow', hag, hsilent⟩
          · exact ⟨.Held, s', harr_ok, trivial,
              Or.inr ⟨s1, q0, pre, Or.inl ⟨(at_f.val, h.field.val), hwalk, hpre⟩, hinv1, hinv6_1, _, none, q1, (by intro hr; cases hr),
                (fun _ h => by cases h), (fun h => absurd rfl h), hst1, rfl, rfl, rfl,
                Or.inr ⟨rfl, hnow'⟩, Or.inr (Or.inr ⟨rfl, hnow', rfl, hhd_d⟩)⟩⟩
        | Upper _ _ | Ipsec _ _ | NoNext _ =>
          obtain ⟨a, h', hdel⟩ :=
            v6_deliver_evolved s st.q hinv hcnt_pos now t htc link p h hdec_ok h40p hcond.2.2
              hend_le hend_w hsrc_w hdst_w hno_mj hcw_ok haddr (by simp [htl])
          have harr_ok : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
            unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
            dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
            refine v6_step_bind hus_ok ?_; rw [v6_if_t hus, htl]; exact v6_step_bind hdel.deliver_ok rfl
          rcases hdel.outcome with ⟨rfl, hh_eq, hrest, hacc58⟩ |
              ⟨s1, q0, preW, hsp, hpre_now, ev, sg6, q', hnr, hrt, htm_rt, hst, hbel, habv, hdwn, htm, hup, hinv', hqr', _⟩
          · have hs_eq : { s with host := h' } = s := by cases s; cases hh_eq; rfl
            rw [hs_eq] at harr_ok
            exact ⟨.Done, s, harr_ok, trivial, Or.inl ⟨rfl, rfl, hrest, Or.inl hacc58⟩⟩
          · have hnow_t_of_sg6 : ∀ gw, sg6 = some gw → h'.now.val = t := fun gw hgw => by
              have hts := htm_rt (by rw [hgw]; simp)
              rcases htm with ⟨htn, _⟩ | ⟨_, hnw, _⟩
              · rw [htn] at hts; cases hts
              · exact hnw
            refine ⟨a, { s with host := h' }, harr_ok, by have hnh := hdel.not_held; cases a <;> simp at hnh ⊢,
              Or.inr ⟨s1, q0, preW.map IpEvolvedEv.normal, Or.inr ⟨.inr (.inr (.inl (no_fragment_for_host _ _ _ _ _ fun _ no => by rw [hcw_ok, htl] at no; simp at no))), preW, rfl, hsp⟩, hsp.inv, by rw [hsp.reasm_eq]; exact hinv6,
                ev, sg6, q', hnr, (fun gw hgw => by rw [← hnow_t_of_sg6 gw hgw]; exact hrt gw hgw),
                htm_rt, hst, hbel, habv, hdwn, ?_, ?_⟩⟩
            · rcases htm with ⟨htn, hnw, _⟩ | ⟨hts, hnw, _⟩
              · refine Or.inl ⟨htn, ?_⟩
                rcases hsp.clock_move with ⟨_, hs1_eq⟩ | ⟨hne, hcm⟩
                · exact hnw.trans hs1_eq.symm
                · exact UScalar.eq_of_val_eq ((hpre_now hne).trans hcm.symm)
              · exact Or.inr ⟨hts, hnw⟩
            cases a with
            | Done => exact Or.inl ⟨rfl, hup, Or.inl ⟨hinv', by rw [hqr']; exact hinv6⟩⟩
            | Up u =>
              obtain ⟨u', hup_eq, hru, htr⟩ := hup
              exact Or.inr (Or.inl ⟨u, u', rfl, hup_eq, hru, htr, hinv', by rw [hqr']; exact hinv6⟩)
            | Held | Refused _ => exact False.elim hdel.not_held
      · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
          intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val), destination6_eq _ hcond.1, ← hdst_w] at ha
          have := ha.2; rw [← hus_val, Bool.eq_false_iff.mpr hus] at this; cases this
        exact hquiet_done (.inr (.inl hna)) (recv6_not_ours hna) (by
          unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
          dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_t hsok]
          refine v6_step_bind hus_ok ?_; rw [v6_if_f hus])
    · have hna : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) := by
        intro ha; rw [addressed6_iff c e4 e6 g4 g6 hinv.cfgOk (wire p.val), source6_eq _ hcond.1, ← hsrc_w] at ha
        exact hsok (hsrc_ok_iff.mpr ha.1)
      exact hquiet_done (.inr (.inl hna)) (recv6_not_ours hna) (by
        unfold v6.arrive; refine v6_step_bind hdec_ok (v6_step_bind hends_ok ?_)
        dsimp only; refine v6_step_bind hsrc_ok_eq ?_; rw [v6_if_f hsok])

end V6ArriveEvolved

#print axioms for_us6_evolved
#print axioms v6_arrive_evolved

end StackGlue.Poll
