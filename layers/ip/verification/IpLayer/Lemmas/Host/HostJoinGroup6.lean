import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Host.Add6

/-! # The IP layer's host configuration and routing, in `rfc/ip`'s terms

This file: `addrs_valid_loop0_spec`, `addrs_valid_loop1_spec`, `addrs_valid_spec`, `host_add4_spec`, `HostAdd6Frame`, `host_add6_readback_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
export Machines (callNow call_time_eq callNow_val callNow_of_lt)

/-- Storage and lookup state preserved by address and group updates. -/
def pathMtuState (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    P4 × P6 × (Usize × Usize) × Bool × Bool :=
  (h.pmtu4, h.pmtu6, h.path_mtu_entries, h.has_pmtu4, h.has_pmtu6)

private theorem addrs_valid_loop0_spec (addrs4 : Slice Cidr4) :
    ∀ (n : Nat) (ok1 : Bool) (i : Usize), addrs4.length - i.val ≤ n →
      Ip.addrs_valid_loop0 addrs4 ok1 i ⦃ b =>
        b = true → ok1 = true ∧
          ∀ e ∈ addrs4.val.drop i.val, Addr4Ok addrs4.val e ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 i hi
    rw [Ip.addrs_valid_loop0]
    have hge : ¬ i < Slice.len addrs4 := by scalar_tac
    have hnil : addrs4.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hi; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 i hi
    rw [Ip.addrs_valid_loop0]
    by_cases hcond : i < Slice.len addrs4 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hilt : i.val < addrs4.length := by scalar_tac
      have hdrop : addrs4.val.drop i.val = addrs4.val[i.val] :: addrs4.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hilt)
      step with Slice.index_usize_spec addrs4 i hilt as ⟨e, he⟩
      step as ⟨first, hfirst⟩
      have hfv : first.val = e.address.val / 16777216 := by
        rw [hfirst, Nat.shiftRight_eq_div_pow]
      set ok2 : Bool :=
        if (decide (e.«prefix» > 32#u8) || decide (first = 0#u32) || decide (first = 127#u32) ||
            decide (first >= 224#u32)) = true
        then false else true
      have hok2_eq :
          (if (decide (e.«prefix» > 32#u8) || decide (first = 0#u32) || decide (first = 127#u32) ||
              decide (first >= 224#u32)) = true
           then ok false else ok true) = ok ok2 := by
        dsimp only [ok2]; split_ifs <;> rfl
      rw [hok2_eq, bind_ok]
      have hok3_step :
          (if ok2 = true then
             if e.«prefix» < 31#u8 then do
               let m ← mask4 e.«prefix»
               let i2 ← lift (e.address &&& m)
               let i3 ← lift (~~~ m)
               let bcast ← lift (i2 ||| i3)
               if bcast = core.num.U32.MAX then ok false else ok ok2
             else ok ok2
           else ok ok2) ⦃ ok3 =>
            ok3 = true → ok2 = true ∧ (e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295) ⦄ := by
        by_cases h2 : ok2 = true
        · simp only [h2, ↓reduceIte]
          by_cases hp : e.«prefix» < 31#u8
          · simp only [hp, ↓reduceIte]
            step with mask4_spec e.«prefix» as ⟨m, hm⟩
            simp only [lift, bind_ok]
            have hbv : ((e.address &&& m) ||| ~~~m).bv = directed e := by
              unfold directed RfcFormIpReading.ipDirected; unfold maskOf at hm; rw [← hm]; rfl
            by_cases hmax : ((e.address &&& m) ||| ~~~m) = core.num.U32.MAX
            · simp [hmax, WP.spec_ok]
            · simp only [hmax, ↓reduceIte, WP.spec_ok]
              intro _ _ hbad
              apply hmax
              apply UScalar.eq_of_val_eq
              show ((e.address &&& m) ||| ~~~m).bv.toNat = 4294967295
              rw [hbv]; exact hbad
          · simp only [hp, ↓reduceIte, WP.spec_ok]
            intro _; exact ⟨trivial, fun h => by scalar_tac⟩
        · simp [h2, WP.spec_ok]
      step with hok3_step as ⟨ok3, hok3⟩
      step with addrs_valid_loop0_loop0_spec addrs4 e.address addrs4.length ok3 0#usize (by simp) as ⟨ok4, hok4⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ih ok4 i2 (by omega))
      intro b hb hbt
      obtain ⟨hok4t, hrest⟩ := hb hbt
      obtain ⟨hok3t, hndir⟩ := hok4 hok4t
      obtain ⟨hok2t, hnbcast⟩ := hok3 hok3t
      rw [hdrop]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← he]
        simp only [Bool.or_eq_true, decide_eq_true_eq, ite_eq_right_iff, Bool.false_eq_true,
          imp_false, not_or] at hok2t
        obtain ⟨⟨⟨hp32, hne0⟩, hne127⟩, hlt224⟩ := hok2t
        exact { prefix_le := by scalar_tac,
                net_ne_zero := fun h0 => hne0 (UScalar.eq_of_val_eq (by rw [hfv, h0]; rfl)),
                net_ne_loopback := fun h127 => hne127 (UScalar.eq_of_val_eq (by rw [hfv, h127]; rfl)),
                net_below_multicast := by
                  have : ¬ (224 ≤ first.val) := fun h => hlt224 (by scalar_tac); omega,
                directed_ne_max := hnbcast, not_directed := by simpa using hndir }
      · rw [← hi2] at hxm
        exact hrest x hxm
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ i < Slice.len addrs4 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs4.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

private theorem addrs_valid_loop1_spec (addrs6 : Slice Cidr6) :
    ∀ (n : Nat) (ok1 : Bool) (k : Usize), addrs6.length - k.val ≤ n →
      Ip.addrs_valid_loop1 addrs6 ok1 k ⦃ b =>
        b = true → ok1 = true ∧
          ∀ e ∈ addrs6.val.drop k.val, e.«prefix».val ≤ 128 ∧
            e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 k hk
    rw [Ip.addrs_valid_loop1]
    have hge : ¬ k < Slice.len addrs6 := by scalar_tac
    have hnil : addrs6.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hk; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 k hk
    rw [Ip.addrs_valid_loop1]
    by_cases hcond : k < Slice.len addrs6 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < addrs6.length := by scalar_tac
      have hdrop : addrs6.val.drop k.val = addrs6.val[k.val] :: addrs6.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hklt)
      step with Slice.index_usize_spec addrs6 k hklt as ⟨e, he⟩
      step as ⟨top, htop⟩
      have htv : top.val = e.address.val / 2 ^ 120 := by rw [htop, Nat.shiftRight_eq_div_pow]
      set ok2 : Bool :=
        if (decide (e.«prefix» > 128#u8) || decide (top = 255#u128) || decide (e.address = 0#u128) ||
            decide (e.address = 1#u128)) = true
        then false else true
      have hok2_eq :
          (if (decide (e.«prefix» > 128#u8) || decide (top = 255#u128) || decide (e.address = 0#u128) ||
              decide (e.address = 1#u128)) = true
           then ok false else ok true) = ok ok2 := by
        dsimp only [ok2]; split_ifs <;> rfl
      rw [hok2_eq, bind_ok]
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (ih ok2 k1 (by omega))
      intro b hb hbt
      obtain ⟨hok2t, hrest⟩ := hb hbt
      rw [hdrop]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← he]
        simp only [ok2, Bool.or_eq_true, decide_eq_true_eq, ite_eq_right_iff, Bool.false_eq_true,
          imp_false, not_or] at hok2t
        obtain ⟨⟨⟨hp128, hne255⟩, hne0⟩, hne1⟩ := hok2t
        exact ⟨by scalar_tac,
          fun h255 => hne255 (UScalar.eq_of_val_eq (by rw [htv, h255]; rfl)),
          fun h0 => hne0 (UScalar.eq_of_val_eq (by rw [h0]; rfl)),
          fun h1 => hne1 (UScalar.eq_of_val_eq (by rw [h1]; rfl))⟩
      · rw [← hk1] at hxm
        exact hrest x hxm
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ k < Slice.len addrs6 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs6.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

theorem addrs_valid_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) :
    Ip.addrs_valid mem addrs4 addrs6 ⦃ b =>
      b = true →
        (∀ e ∈ addrs4.val, Addr4Ok addrs4.val e) ∧
        (∀ e ∈ addrs6.val, e.«prefix».val ≤ 128 ∧
          e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) ⦄ := by
  unfold Ip.addrs_valid
  step with addrs_valid_loop0_spec addrs4 addrs4.length true 0#usize (by simp) as ⟨ok1, hok1⟩
  step with addrs_valid_loop1_spec addrs6 addrs6.length ok1 0#usize (by simp) as ⟨b, hb⟩
  obtain ⟨hok1t, hv6⟩ := hb ‹b = true›
  have hv4 := hok1 hok1t
  exact ⟨by simpa using hv4, by simpa using hv6⟩

/-! ## `Host.add4`, `Host.add6`, `Host.join_group4`, `Host.join_group6` -/

/-- What `Host.add4` answers: whether `cidr` was added (`b`) and the host `h'` after. -/
structure HostAdd4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e4 : List Cidr4) (cidr : Cidr4)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.add4 mem h cidr = ok (b, h')
  /-- The configuration and the link MTU are kept. -/
  config_mtu : h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6
  v6_eq : h'.v6 = h.v6
  v6_len_eq : h'.v6_len = h.v6_len
  last4_eq : h'.last4 = h.last4
  last6_eq : h'.last6 = h.last6
  limit_eq : h'.limit = h.limit
  limit4_eq : h'.limit4 = h.limit4
  icmp_eq : h'.icmp = h.icmp
  payload_max_eq : h'.payload_max = h.payload_max
  routes4_len_eq : h'.routes4_len = h.routes4_len
  routes6_len_eq : h'.routes6_len = h.routes6_len
  now_eq : h'.now = h.now
  want_wake_eq : h'.want_wake = h.want_wake
  path_mtu_eq : pathMtuState h' = pathMtuState h
  redirect4_set_eq : h'.redirect4_set = h.redirect4_set
  redirect4_gw_eq : h'.redirect4_gw = h.redirect4_gw
  groups4_len_eq : h'.groups4_len = h.groups4_len
  groups6_len_eq : h'.groups6_len = h.groups6_len
  groups4_eq : h'.groups4 = h.groups4
  groups6_eq : h'.groups6 = h.groups6
  ident4_eq : h'.ident4 = h.ident4
  ident4_wake_eq : h'.ident4_wake = h.ident4_wake
  acquiring4_eq : h'.acquiring4 = h.acquiring4
  /-- When the address was added, the address arena reads back with it appended. -/
  added : b = true → ∃ s4', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h'.v4 = ok s4' ∧
    h'.v4_len.val ≤ s4'.length ∧ s4'.val.take h'.v4_len.val = e4 ++ [cidr]

theorem host_add4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e4 : List Cidr4) (cidr : Cidr4)
    (haddr : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4 ∧
      h.v4_len.val ≤ s4.length ∧ s4.val.take h.v4_len.val = e4) :
    ∃ b h', HostAdd4Post mem h e4 cidr b h' := by
  obtain ⟨s4, hs4, hle, heq⟩ := haddr
  obtain ⟨back, hmut, hback⟩ := hlaws.mut4 h.v4 s4 hs4
  by_cases full : (decide (h.v4_len >= Slice.len s4) ||
      decide (h.v4_len >= h.address_limits.fst)) = true
  · refine ⟨false, { h with v4 := back s4 },
      { run := ?_, config_mtu := ⟨rfl, rfl⟩, v6_eq := rfl, v6_len_eq := rfl, last4_eq := rfl,
        last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, payload_max_eq := rfl,
        routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
        path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl, groups4_len_eq := rfl,
        groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl, ident4_eq := rfl, ident4_wake_eq := rfl, acquiring4_eq := rfl,
        added := fun hc => Bool.noConfusion hc }⟩
    rw [IpEffect.add4_eq, hmut, bind_ok]
    change (if (decide (h.v4_len >= Slice.len s4) ||
        decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _
    simp only [full, ↓reduceIte]
  · have arenaRoom : ¬ (h.v4_len >= Slice.len s4) := by
      intro noRoom
      exact full (by simp [noRoom])
    have hlt : h.v4_len.val < s4.length := by scalar_tac
    obtain ⟨kept, hkept, _⟩ := ok_of_spec (Slice.index_usize_spec s4 h.v4_len hlt)
    obtain ⟨s4', hupd, hs4'_eq⟩ := ok_of_spec (Slice.update_spec s4 h.v4_len cidr hlt)
    have hlen' : s4'.length = s4.length := by rw [hs4'_eq]; simp [Slice.set, Slice.length]
    have hval' : s4'.val = s4.val.set h.v4_len.val cidr := by
      simp only [hs4'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
    have hadd_spec : h.v4_len + 1#usize ⦃ i1 => i1.val = h.v4_len.val + 1 ⦄ := by
      step as ⟨i1, hi1⟩; omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
    obtain ⟨held, hheld, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 } s4'
        (by show i1.val ≤ s4'.length; omega))
    have hheld' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)
        s4' { «end» := i1 } = ok held := hheld
    obtain ⟨valid, hvalid, _⟩ :=
      ok_of_spec (addrs_valid_spec mem held (Array.to_slice (Std.Array.empty Cidr6)))
    have hlt' : h.v4_len.val < s4'.length := by omega
    obtain ⟨s4'', hupd', _⟩ := ok_of_spec (Slice.update_spec s4' h.v4_len kept hlt')
    have hrun : Host.add4 mem h cidr = (if valid then ok (true, { h with v4 := back s4', v4_len := i1 })
        else ok (false, { h with v4 := back s4'' })) := by
      rw [IpEffect.add4_eq, hmut, bind_ok]
      change (if (decide (h.v4_len >= Slice.len s4) ||
          decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _
      simp only [full, Bool.false_eq_true, ↓reduceIte, hkept, hupd, hi1, hheld', hvalid, hupd',
        bind_ok]
    cases valid with
    | false =>
      exact ⟨false, { h with v4 := back s4'' },
        { run := by rw [hrun]; rfl, config_mtu := ⟨rfl, rfl⟩, v6_eq := rfl, v6_len_eq := rfl,
          last4_eq := rfl, last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
          payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl,
          want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl,
          groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
          ident4_eq := rfl, ident4_wake_eq := rfl, acquiring4_eq := rfl, added := fun hc => Bool.noConfusion hc }⟩
    | true =>
      refine ⟨true, { h with v4 := back s4', v4_len := i1 },
          { run := by rw [hrun]; rfl, config_mtu := ⟨rfl, rfl⟩, v6_eq := rfl, v6_len_eq := rfl, last4_eq := rfl,
            last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, payload_max_eq := rfl,
            routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
            path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl, groups4_len_eq := rfl,
            groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl, ident4_eq := rfl, ident4_wake_eq := rfl, acquiring4_eq := rfl,
            added := fun _ => ⟨s4', hback s4' hlen', by show i1.val ≤ s4'.length; omega, ?_⟩ }⟩
      rw [hi1v, hval']
      have htake : (s4.val.set h.v4_len.val cidr).take (h.v4_len.val + 1) =
          s4.val.take h.v4_len.val ++ [cidr] := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
          have : s4.val.length = s4.length := rfl
          omega
        · intro k hk1 hk2
          simp only [List.length_take, List.length_set] at hk1
          have hklt : k < h.v4_len.val + 1 := by omega
          rw [List.getElem_take, List.getElem_set]
          by_cases hkeq : k = h.v4_len.val
          · subst hkeq
            simp only [↓reduceIte]
            rw [List.getElem_append_right (by simp only [List.length_take]; have : s4.val.length = s4.length := rfl; omega)]
            simp [show h.v4_len.val - min h.v4_len.val s4.val.length = 0 by
              have : s4.val.length = s4.length := rfl; omega]
          · have hklt' : k < h.v4_len.val := by omega
            have hne : h.v4_len.val ≠ k := Ne.symm hkeq
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_left (by simp only [List.length_take]; have : s4.val.length = s4.length := rfl; omega),
                List.getElem_take]
      rw [htake, heq]

/-- What `Host.add6` keeps and changes: every field but the IPv6 address arena and count is kept;
the address `cidr` is appended exactly when `b`. -/
structure HostAdd6Frame
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  /-- The configuration and the link MTU are kept. -/
  config_mtu : h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6
  v4_eq : h'.v4 = h.v4
  v4_len_eq : h'.v4_len = h.v4_len
  last4_eq : h'.last4 = h.last4
  last6_eq : h'.last6 = h.last6
  limit_eq : h'.limit = h.limit
  limit4_eq : h'.limit4 = h.limit4
  icmp_eq : h'.icmp = h.icmp
  payload_max_eq : h'.payload_max = h.payload_max
  routes4_len_eq : h'.routes4_len = h.routes4_len
  routes6_len_eq : h'.routes6_len = h.routes6_len
  now_eq : h'.now = h.now
  want_wake_eq : h'.want_wake = h.want_wake
  path_mtu_eq : pathMtuState h' = pathMtuState h
  redirect4_set_eq : h'.redirect4_set = h.redirect4_set
  redirect4_gw_eq : h'.redirect4_gw = h.redirect4_gw
  groups4_len_eq : h'.groups4_len = h.groups4_len
  groups6_len_eq : h'.groups6_len = h.groups6_len
  groups4_eq : h'.groups4 = h.groups4
  groups6_eq : h'.groups6 = h.groups6
  /-- The redirect state is kept. -/
  redir_eq : redirOf h' = redirOf h
  /-- When the address was not added, the address count is kept. -/
  refused_len : b = false → h'.v6_len = h.v6_len
  /-- When the address was added, the address arena reads back with it appended. -/
  added : b = true → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
    h'.v6_len.val ≤ s6'.length ∧ s6'.val.take h'.v6_len.val = e6 ++ [cidr]

/-- What `Host.add6` answers, with what it keeps when the address is not added. -/
structure HostAdd6ReadbackPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.add6 mem h cidr = ok (b, h')
  frame : HostAdd6Frame mem h e6 cidr b h'
  /-- Only the IPv6 address arena and count can change. -/
  shape : h' = { h with v6 := h'.v6, v6_len := h'.v6_len }
  /-- When the address was not added, the arena still reads back as before. -/
  readback : b = false → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
    s6'.val.take h'.v6_len.val = e6

/-- The existing address update changes no host field outside its IPv6
address arena and count, including when the arena is full. -/
theorem host_add6_readback_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', HostAdd6ReadbackPost mem h e6 cidr b h' := by
  obtain ⟨s6, hs6, hle, heq⟩ := haddr
  obtain ⟨back, hmut, hback⟩ := hlaws.mut6 h.v6 s6 hs6
  obtain ⟨valid, hvalid, _⟩ := ok_of_spec (addrs_valid_spec mem (Array.to_slice (Std.Array.empty Cidr4))
    (Array.to_slice (Array.make 1#usize [cidr])))
  cases valid with
  | false =>
    refine ⟨false, h,
      { run := ?_,
        frame :=
          { config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, last4_eq := rfl,
            last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
            payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl,
            want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl,
            groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
            redir_eq := rfl, refused_len := (fun _ => rfl), added := fun hc => Bool.noConfusion hc },
        shape := rfl, readback := fun _ => ⟨s6, hs6, heq⟩ }⟩
    rw [IpEffect.add6_eq, hvalid, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    by_cases full : (decide (h.v6_len >= Slice.len s6) ||
        decide (h.v6_len >= h.address_limits.snd)) = true
    · refine ⟨false, { h with v6 := back s6 },
        { run := ?_,
          frame :=
            { config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, last4_eq := rfl,
              last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
              payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl,
              want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl,
              groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
              redir_eq := rfl, refused_len := (fun _ => rfl), added := fun hc => Bool.noConfusion hc },
          shape := rfl, readback := fun _ => ⟨s6, hback s6 rfl, heq⟩ }⟩
      rw [IpEffect.add6_eq, hvalid, bind_ok]
      simp only [↓reduceIte]
      rw [hmut, bind_ok]
      change (if (decide (h.v6_len >= Slice.len s6) ||
          decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
      simp only [full, ↓reduceIte]
    · have arenaRoom : ¬ (h.v6_len >= Slice.len s6) := by
        intro noRoom
        exact full (by simp [noRoom])
      have hlt : h.v6_len.val < s6.length := by scalar_tac
      obtain ⟨s6', hupd, hs6'_eq⟩ := ok_of_spec (Slice.update_spec s6 h.v6_len cidr hlt)
      have hlen' : s6'.length = s6.length := by rw [hs6'_eq]; simp [Slice.set, Slice.length]
      have hval' : s6'.val = s6.val.set h.v6_len.val cidr := by
        simp only [hs6'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
      have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
        step as ⟨i1, hi1⟩; omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
      refine ⟨true, { h with v6 := back s6', v6_len := i1 },
          { run := ?_,
            frame :=
              { config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, last4_eq := rfl,
                last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
                payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl,
                want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl, redirect4_gw_eq := rfl,
                groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
                redir_eq := rfl, refused_len := (fun hb => Bool.noConfusion hb),
                added := fun _ => ⟨s6', hback s6' hlen', by show i1.val ≤ s6'.length; omega, ?_⟩ },
            shape := rfl, readback := fun hb => Bool.noConfusion hb }⟩
      · rw [IpEffect.add6_eq, hvalid, bind_ok]
        simp only [↓reduceIte]
        rw [hmut, bind_ok]
        change (if (decide (h.v6_len >= Slice.len s6) ||
            decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
        simp only [full, Bool.false_eq_true, ↓reduceIte, hupd, hi1, bind_ok]
      rw [hi1v, hval']
      have htake : (s6.val.set h.v6_len.val cidr).take (h.v6_len.val + 1) =
          s6.val.take h.v6_len.val ++ [cidr] := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
          have : s6.val.length = s6.length := rfl
          omega
        · intro k hk1 hk2
          simp only [List.length_take, List.length_set] at hk1
          have hklt : k < h.v6_len.val + 1 := by omega
          rw [List.getElem_take, List.getElem_set]
          by_cases hkeq : k = h.v6_len.val
          · subst hkeq
            simp only [↓reduceIte]
            rw [List.getElem_append_right (by simp only [List.length_take]; have : s6.val.length = s6.length := rfl; omega)]
            simp [show h.v6_len.val - min h.v6_len.val s6.val.length = 0 by
              have : s6.val.length = s6.length := rfl; omega]
          · have hklt' : k < h.v6_len.val := by omega
            have hne : h.v6_len.val ≠ k := Ne.symm hkeq
            simp only [hne, ↓reduceIte]
            rw [List.getElem_append_left (by simp only [List.length_take]; have : s6.val.length = s6.length := rfl; omega),
                List.getElem_take]
      rw [htake, heq]

/-- What `Host.add6` answers: `HostAdd6Frame` and the shape of the host after. -/
structure HostAdd6StateFramePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.add6 mem h cidr = ok (b, h')
  frame : HostAdd6Frame mem h e6 cidr b h'
  /-- Only the IPv6 address arena and count can change. -/
  shape : h' = { h with v6 := h'.v6, v6_len := h'.v6_len }

theorem host_add6_state_frame_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', HostAdd6StateFramePost mem h e6 cidr b h' := by
  obtain ⟨b, h', hreadPost⟩ := host_add6_readback_spec mem hlaws h e6 cidr haddr
  have run := hreadPost.run; have frame := hreadPost.frame; have shape := hreadPost.shape
  exact ⟨b, h', { run := run, frame := frame, shape := shape }⟩

theorem host_add6_with_false_frame_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', Host.add6 mem h cidr = ok (b, h') ∧ HostAdd6Frame mem h e6 cidr b h' := by
  obtain ⟨b, h', hstatePost⟩ := host_add6_state_frame_spec mem hlaws h e6 cidr haddr
  have run := hstatePost.run; have frame := hstatePost.frame
  exact ⟨b, h', run, frame⟩


/-- What `Host.add6` answers: whether `cidr` was added (`b`) and the host `h'` after. -/
structure HostAdd6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.add6 mem h cidr = ok (b, h')
  /-- The configuration and the link MTU are kept. -/
  config_mtu : h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6
  v4_eq : h'.v4 = h.v4
  v4_len_eq : h'.v4_len = h.v4_len
  last4_eq : h'.last4 = h.last4
  last6_eq : h'.last6 = h.last6
  limit_eq : h'.limit = h.limit
  limit4_eq : h'.limit4 = h.limit4
  icmp_eq : h'.icmp = h.icmp
  payload_max_eq : h'.payload_max = h.payload_max
  routes4_len_eq : h'.routes4_len = h.routes4_len
  routes6_len_eq : h'.routes6_len = h.routes6_len
  now_eq : h'.now = h.now
  want_wake_eq : h'.want_wake = h.want_wake
  path_mtu_eq : pathMtuState h' = pathMtuState h
  redirect4_set_eq : h'.redirect4_set = h.redirect4_set
  redirect4_gw_eq : h'.redirect4_gw = h.redirect4_gw
  groups4_len_eq : h'.groups4_len = h.groups4_len
  groups6_len_eq : h'.groups6_len = h.groups6_len
  groups4_eq : h'.groups4 = h.groups4
  groups6_eq : h'.groups6 = h.groups6
  ident4_eq : h'.ident4 = h.ident4
  ident4_wake_eq : h'.ident4_wake = h.ident4_wake
  acquiring4_eq : h'.acquiring4 = h.acquiring4
  /-- When the address was added, the address arena reads back with it appended. -/
  added : b = true → ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h'.v6 = ok s6' ∧
    h'.v6_len.val ≤ s6'.length ∧ s6'.val.take h'.v6_len.val = e6 ++ [cidr]

theorem host_add6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (cidr : Cidr6)
    (haddr : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 ∧
      h.v6_len.val ≤ s6.length ∧ s6.val.take h.v6_len.val = e6) :
    ∃ b h', HostAdd6Post mem h e6 cidr b h' := by
  obtain ⟨b, h', hstatePost⟩ := host_add6_state_frame_spec mem hlaws h e6 cidr haddr
  have hframe := hstatePost.frame
  exact ⟨b, h',
    { run := hstatePost.run, config_mtu := hframe.config_mtu, v4_eq := hframe.v4_eq,
      v4_len_eq := hframe.v4_len_eq, last4_eq := hframe.last4_eq, last6_eq := hframe.last6_eq,
      limit_eq := hframe.limit_eq, limit4_eq := hframe.limit4_eq, icmp_eq := hframe.icmp_eq,
      payload_max_eq := hframe.payload_max_eq, routes4_len_eq := hframe.routes4_len_eq,
      routes6_len_eq := hframe.routes6_len_eq, now_eq := hframe.now_eq,
      want_wake_eq := hframe.want_wake_eq, path_mtu_eq := hframe.path_mtu_eq,
      redirect4_set_eq := hframe.redirect4_set_eq, redirect4_gw_eq := hframe.redirect4_gw_eq,
      groups4_len_eq := hframe.groups4_len_eq, groups6_len_eq := hframe.groups6_len_eq,
      groups4_eq := hframe.groups4_eq, groups6_eq := hframe.groups6_eq,
      ident4_eq := by simpa only using congrArg Host.ident4 hstatePost.shape, ident4_wake_eq := by simpa only using congrArg Host.ident4_wake hstatePost.shape, acquiring4_eq := by simpa only using congrArg Host.acquiring4 hstatePost.shape,
      added := hframe.added }⟩


/-- What `multicast.join_group4` gives (`joined`), by name. -/
private structure JoinGroup4Run (joined : Result (Bool × Slice U32 × Usize)) (group : U32)
    (g4 : List U32) (b : Bool) (s1 : Slice U32) (i1 : Usize) : Prop where
  run : joined = ok (b, s1, i1)
  slice_length : s1.length = 8
  len_le : i1.val ≤ 8
  joined : (b = true → group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ∧
        ∀ x, (s1.val.take i1.val).any (fun g => decide (g = x)) =
          (g4 ++ [group]).any (fun g => decide (g = x)))

/-- What `Host.join_group4` answers: whether `group` was joined (`b`) and the host `h'` after. -/
structure HostJoinGroup4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g4 : List U32) (group : U32)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.join_group4 mem h group = ok (b, h')
  /-- The configuration and the link MTU are kept. -/
  config_mtu : h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6
  v4_eq : h'.v4 = h.v4
  v4_len_eq : h'.v4_len = h.v4_len
  v6_eq : h'.v6 = h.v6
  v6_len_eq : h'.v6_len = h.v6_len
  last4_eq : h'.last4 = h.last4
  last6_eq : h'.last6 = h.last6
  limit_eq : h'.limit = h.limit
  limit4_eq : h'.limit4 = h.limit4
  icmp_eq : h'.icmp = h.icmp
  payload_max_eq : h'.payload_max = h.payload_max
  routes4_len_eq : h'.routes4_len = h.routes4_len
  routes6_len_eq : h'.routes6_len = h.routes6_len
  now_eq : h'.now = h.now
  want_wake_eq : h'.want_wake = h.want_wake
  path_mtu_eq : pathMtuState h' = pathMtuState h
  redirect4_set_eq : h'.redirect4_set = h.redirect4_set
  redirect4_gw_eq : h'.redirect4_gw = h.redirect4_gw
  groups6_len_eq : h'.groups6_len = h.groups6_len
  groups6_eq : h'.groups6 = h.groups6
  /-- At most 8 IPv4 groups are joined. -/
  groups4_len_le : h'.groups4_len.val ≤ 8
  ident4_eq : h'.ident4 = h.ident4
  ident4_wake_eq : h'.ident4_wake = h.ident4_wake
  acquiring4_eq : h'.acquiring4 = h.acquiring4
  /-- When the group was joined, it is a reportable group and the group list reads back with it
    appended. -/
  joined : b = true →
    group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ∧
    ∀ x, (h'.groups4.val.take h'.groups4_len.val).any (fun g => decide (g = x)) =
      (g4 ++ [group]).any (fun g => decide (g = x))

theorem host_join_group4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g4 : List U32) (group : U32)
    (hle : h.groups4_len.val ≤ 8)
    (hmem : ∀ x, (h.groups4.val.take h.groups4_len.val).any (fun g => decide (g = x)) =
      g4.any (fun g => decide (g = x))) :
    ∃ b h', HostJoinGroup4Post mem h g4 group b h' := by
  have hrep : multicast.is_reportable_group4 group ⦃ r =>
      r = true ↔ group.val / 2 ^ 28 = 14 ∧ group ≠ 0xe0000001#u32 ⦄ := by
    unfold multicast.is_reportable_group4
    step as ⟨sh, hsh, _⟩
    have hshv : sh.val = group.val / 2 ^ 28 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    have hall : igmp.ALL_HOSTS = 0xe0000001#u32 := by unfold igmp.ALL_HOSTS; rfl
    simp only [hall, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← hshv, h1]; rfl, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨UScalar.eq_of_val_eq (by rw [hshv, h1]; rfl), h2⟩
  obtain ⟨brep, hbrep, hbrep_iff⟩ := ok_of_spec hrep
  have hslice_len : (Array.to_slice h.groups4).length = 8 := by
    simp [Array.to_slice, Slice.length, h.groups4.property]
  have hhas_spec : multicast.has_group4 (Array.to_slice h.groups4) h.groups4_len group ⦃ b1 =>
      b1 = (h.groups4.val.take h.groups4_len.val).any (fun g => decide (g = group)) ⦄ := by
    unfold multicast.has_group4
    have hspec := has_group4_loop_spec (Array.to_slice h.groups4) h.groups4_len group
      (by rw [hslice_len]; exact hle) h.groups4_len.val 0#usize false (by simp)
    simpa [Array.to_slice] using hspec
  obtain ⟨bhas, hbhas, hbhas_eq⟩ := ok_of_spec hhas_spec
  have hmjoin : ∃ b s1 i1, JoinGroup4Run
      (multicast.join_group4 (Array.to_slice h.groups4) h.groups4_len group) group g4 b s1 i1 := by
    unfold multicast.join_group4
    rw [hbrep, bind_ok]
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                            joined := fun hc => Bool.noConfusion hc }⟩
    | true =>
      obtain ⟨hd, hne_all⟩ := hbrep_iff.mp rfl
      simp only [↓reduceIte]
      rw [hbhas, bind_ok]
      cases bhas with
      | true =>
        simp only [↓reduceIte]
        refine ⟨true, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                              joined := fun _ => ⟨hd, hne_all, fun x => ?_⟩ }⟩
        simp only [Array.to_slice, Slice.from_val]
        rw [hmem x, List.any_append]
        by_cases hxg : group = x
        · subst hxg
          have h1 : g4.any (fun g => decide (g = group)) = true := by rw [← hmem, ← hbhas_eq]
          simp [h1]
        · simp [hxg]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hge : h.groups4_len >= Slice.len (Array.to_slice h.groups4)
        · simp only [hge, ↓reduceIte]
          exact ⟨false, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                                joined := fun hc => Bool.noConfusion hc }⟩
        · have hlt : h.groups4_len.val < (Array.to_slice h.groups4).length := by scalar_tac
          obtain ⟨s1, hupd, hs1_eq⟩ := ok_of_spec (Slice.update_spec (Array.to_slice h.groups4) h.groups4_len group hlt)
          have hlen1 : s1.length = (Array.to_slice h.groups4).length := by rw [hs1_eq]; simp [Slice.set, Slice.length]
          have hval1 : s1.val = h.groups4.val.set h.groups4_len.val group := by
            simp only [hs1_eq, Slice.set, Slice.setAtNat, Array.to_slice, Slice.from_val]
          have hadd_s : h.groups4_len + 1#usize ⦃ i1 => i1.val = h.groups4_len.val + 1 ⦄ := by
            step as ⟨i1, hi1⟩; omega
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_s
          simp only [hge, ↓reduceIte]
          rw [hupd, bind_ok, hi1, bind_ok]
          refine ⟨true, s1, i1, { run := rfl, slice_length := by omega,
                                  len_le := by rw [hslice_len] at hlt; omega, joined := fun _ => ⟨hd, hne_all, fun x => ?_⟩ }⟩
          rw [hi1v, hval1]
          have h8 : h.groups4.val.length = 8 := by simp
          have htake : (h.groups4.val.set h.groups4_len.val group).take (h.groups4_len.val + 1) =
              h.groups4.val.take h.groups4_len.val ++ [group] := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton, h8]
              omega
            · intro k hk1 hk2
              simp only [List.length_take, List.length_set] at hk1
              rw [List.getElem_take, List.getElem_set]
              by_cases hkeq : k = h.groups4_len.val
              · subst hkeq
                simp only [↓reduceIte]
                rw [List.getElem_append_right (by simp [h8])]
                simp
              · have hne : h.groups4_len.val ≠ k := Ne.symm hkeq
                simp only [hne, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_take]
          rw [htake, List.any_append, List.any_append, hmem x]
  obtain ⟨b, s1, i1, hjoin⟩ := hmjoin
  have hmjoin_eq := hjoin.run; have hsl1 := hjoin.slice_length; have hi1_le := hjoin.len_le
  have hm_post := hjoin.joined
  refine ⟨b, { h with groups4_len := i1, groups4 := Array.from_slice h.groups4 s1 },
      { run := ?_, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl,
        v6_len_eq := rfl, last4_eq := rfl, last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl,
        icmp_eq := rfl, payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl,
        now_eq := rfl, want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl,
        redirect4_gw_eq := rfl, groups6_len_eq := rfl, groups6_eq := rfl, groups4_len_le := hi1_le,
        ident4_eq := rfl, ident4_wake_eq := rfl, acquiring4_eq := rfl, joined := fun hb => ?_ }⟩
  · unfold Host.join_group4
    simp only [lift, Array.to_slice_mut, bind_ok]
    show (Std.bind (multicast.join_group4 h.groups4.to_slice h.groups4_len group) _) = _
    rw [hmjoin_eq, bind_ok]
    rfl
  obtain ⟨hd, hne_all, hall⟩ := hm_post hb
  have hfrom : (Array.from_slice h.groups4 s1).val = s1.val :=
    Array.from_slice_val h.groups4 s1 (by rw [show s1.val.length = s1.length from rfl, hsl1]; rfl)
  exact ⟨hd, hne_all, fun x => by rw [hfrom]; exact hall x⟩

/-- What `multicast.join_group6` gives (`joined`), by name. -/
private structure JoinGroup6Run (joined : Result (Bool × Slice U128 × Usize)) (group : U128)
    (g6 : List U128) (b : Bool) (s1 : Slice U128) (i1 : Usize) : Prop where
  run : joined = ok (b, s1, i1)
  slice_length : s1.length = 8
  len_le : i1.val ≤ 8
  joined : (b = true → group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ∧
        ∀ x, (s1.val.take i1.val).any (fun g => decide (g = x)) =
          (g6 ++ [group]).any (fun g => decide (g = x)))

/-- What `Host.join_group6` answers: whether `group` was joined (`b`) and the host `h'` after. -/
structure HostJoinGroup6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g6 : List U128) (group : U128)
    (b : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : Host.join_group6 mem h group = ok (b, h')
  /-- The configuration and the link MTU are kept. -/
  config_mtu : h'.config = h.config ∧ h'.link_mtu6 = h.link_mtu6
  v4_eq : h'.v4 = h.v4
  v4_len_eq : h'.v4_len = h.v4_len
  v6_eq : h'.v6 = h.v6
  v6_len_eq : h'.v6_len = h.v6_len
  last4_eq : h'.last4 = h.last4
  last6_eq : h'.last6 = h.last6
  limit_eq : h'.limit = h.limit
  limit4_eq : h'.limit4 = h.limit4
  icmp_eq : h'.icmp = h.icmp
  payload_max_eq : h'.payload_max = h.payload_max
  routes4_len_eq : h'.routes4_len = h.routes4_len
  routes6_len_eq : h'.routes6_len = h.routes6_len
  now_eq : h'.now = h.now
  want_wake_eq : h'.want_wake = h.want_wake
  path_mtu_eq : pathMtuState h' = pathMtuState h
  redirect4_set_eq : h'.redirect4_set = h.redirect4_set
  redirect4_gw_eq : h'.redirect4_gw = h.redirect4_gw
  groups4_len_eq : h'.groups4_len = h.groups4_len
  groups4_eq : h'.groups4 = h.groups4
  /-- At most 8 IPv6 groups are joined. -/
  groups6_len_le : h'.groups6_len.val ≤ 8
  ident4_eq : h'.ident4 = h.ident4
  ident4_wake_eq : h'.ident4_wake = h.ident4_wake
  acquiring4_eq : h'.acquiring4 = h.acquiring4
  /-- When the group was joined, it is a reportable group and the group list reads back with it
    appended. -/
  joined : b = true →
    group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ∧
    ∀ x, (h'.groups6.val.take h'.groups6_len.val).any (fun g => decide (g = x)) =
      (g6 ++ [group]).any (fun g => decide (g = x))

theorem host_join_group6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g6 : List U128) (group : U128)
    (hle : h.groups6_len.val ≤ 8)
    (hmem : ∀ x, (h.groups6.val.take h.groups6_len.val).any (fun g => decide (g = x)) =
      g6.any (fun g => decide (g = x))) :
    ∃ b h', HostJoinGroup6Post mem h g6 group b h' := by
  have hrep : multicast.is_reportable_group6 group ⦃ r =>
      r = true ↔ group.val / 2 ^ 120 = 255 ∧ 2 ≤ (group.val / 2 ^ 112) % 16 ∧ group ≠ mld.ALL_NODES ⦄ := by
    unfold multicast.is_reportable_group6
    step as ⟨sh120, hsh120, _⟩
    step as ⟨sh112, hsh112, _⟩
    have h120 : sh120.val = group.val / 2 ^ 120 := by rw [hsh120, Nat.shiftRight_eq_div_pow]
    have h112 : sh112.val = group.val / 2 ^ 112 := by rw [hsh112, Nat.shiftRight_eq_div_pow]
    have hsc : (UScalar.cast .U8 sh112 &&& 15#u8).val = (group.val / 2 ^ 112) % 16 := by
      rw [UScalar.val_and, UScalar.cast_val_eq, h112]
      have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      change (group.val / 2 ^ 112 % 256) % 16 = _; omega
    simp only [lift, bind_ok, WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by rw [← h120, h1]; rfl, by rw [← hsc]; scalar_tac, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨UScalar.eq_of_val_eq (by rw [h120, h1]; rfl), by scalar_tac⟩, h3⟩
  obtain ⟨brep, hbrep, hbrep_iff⟩ := ok_of_spec hrep
  have hslice_len : (Array.to_slice h.groups6).length = 8 := by
    simp [Array.to_slice, Slice.length, h.groups6.property]
  have hhas_spec : multicast.has_group6 (Array.to_slice h.groups6) h.groups6_len group ⦃ b1 =>
      b1 = (h.groups6.val.take h.groups6_len.val).any (fun g => decide (g = group)) ⦄ := by
    unfold multicast.has_group6
    have hspec := has_group6_loop_spec (Array.to_slice h.groups6) h.groups6_len group
      (by rw [hslice_len]; exact hle) h.groups6_len.val 0#usize false (by simp)
    simpa [Array.to_slice] using hspec
  obtain ⟨bhas, hbhas, hbhas_eq⟩ := ok_of_spec hhas_spec
  have hmjoin : ∃ b s1 i1, JoinGroup6Run
      (multicast.join_group6 (Array.to_slice h.groups6) h.groups6_len group) group g6 b s1 i1 := by
    unfold multicast.join_group6
    rw [hbrep, bind_ok]
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                            joined := fun hc => Bool.noConfusion hc }⟩
    | true =>
      obtain ⟨hff, hsc2, hne_all⟩ := hbrep_iff.mp rfl
      simp only [↓reduceIte]
      rw [hbhas, bind_ok]
      cases bhas with
      | true =>
        simp only [↓reduceIte]
        refine ⟨true, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                              joined := fun _ => ⟨hff, hsc2, hne_all, fun x => ?_⟩ }⟩
        simp only [Array.to_slice, Slice.from_val]
        rw [hmem x, List.any_append]
        by_cases hxg : group = x
        · subst hxg
          have h1 : g6.any (fun g => decide (g = group)) = true := by rw [← hmem, ← hbhas_eq]
          simp [h1]
        · simp [hxg]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hge : h.groups6_len >= Slice.len (Array.to_slice h.groups6)
        · simp only [hge, ↓reduceIte]
          exact ⟨false, _, _, { run := rfl, slice_length := hslice_len, len_le := hle,
                                joined := fun hc => Bool.noConfusion hc }⟩
        · have hlt : h.groups6_len.val < (Array.to_slice h.groups6).length := by scalar_tac
          obtain ⟨s1, hupd, hs1_eq⟩ := ok_of_spec (Slice.update_spec (Array.to_slice h.groups6) h.groups6_len group hlt)
          have hlen1 : s1.length = (Array.to_slice h.groups6).length := by rw [hs1_eq]; simp [Slice.set, Slice.length]
          have hval1 : s1.val = h.groups6.val.set h.groups6_len.val group := by
            simp only [hs1_eq, Slice.set, Slice.setAtNat, Array.to_slice, Slice.from_val]
          have hadd_s : h.groups6_len + 1#usize ⦃ i1 => i1.val = h.groups6_len.val + 1 ⦄ := by
            step as ⟨i1, hi1⟩; omega
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_s
          simp only [hge, ↓reduceIte]
          rw [hupd, bind_ok, hi1, bind_ok]
          refine ⟨true, s1, i1, { run := rfl, slice_length := by omega,
                                  len_le := by rw [hslice_len] at hlt; omega, joined := fun _ => ⟨hff, hsc2, hne_all, fun x => ?_⟩ }⟩
          rw [hi1v, hval1]
          have h8 : h.groups6.val.length = 8 := by simp
          have htake : (h.groups6.val.set h.groups6_len.val group).take (h.groups6_len.val + 1) =
              h.groups6.val.take h.groups6_len.val ++ [group] := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton, h8]
              omega
            · intro k hk1 hk2
              simp only [List.length_take, List.length_set] at hk1
              rw [List.getElem_take, List.getElem_set]
              by_cases hkeq : k = h.groups6_len.val
              · subst hkeq
                simp only [↓reduceIte]
                rw [List.getElem_append_right (by simp [h8])]
                simp
              · have hne : h.groups6_len.val ≠ k := Ne.symm hkeq
                simp only [hne, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h8]; omega), List.getElem_take]
          rw [htake, List.any_append, List.any_append, hmem x]
  obtain ⟨b, s1, i1, hjoin⟩ := hmjoin
  have hmjoin_eq := hjoin.run; have hsl1 := hjoin.slice_length; have hi1_le := hjoin.len_le
  have hm_post := hjoin.joined
  refine ⟨b, { h with groups6_len := i1, groups6 := Array.from_slice h.groups6 s1 },
      { run := ?_, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl,
        v6_len_eq := rfl, last4_eq := rfl, last6_eq := rfl, limit_eq := rfl, limit4_eq := rfl,
        icmp_eq := rfl, payload_max_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl,
        now_eq := rfl, want_wake_eq := rfl, path_mtu_eq := rfl, redirect4_set_eq := rfl,
        redirect4_gw_eq := rfl, groups4_len_eq := rfl, groups4_eq := rfl, groups6_len_le := hi1_le,
        ident4_eq := rfl, ident4_wake_eq := rfl, acquiring4_eq := rfl, joined := fun hb => ?_ }⟩
  · unfold Host.join_group6
    simp only [lift, Array.to_slice_mut, bind_ok]
    show (Std.bind (multicast.join_group6 h.groups6.to_slice h.groups6_len group) _) = _
    rw [hmjoin_eq, bind_ok]
    rfl
  obtain ⟨hff, hsc2, hne_all, hall⟩ := hm_post hb
  have hfrom : (Array.from_slice h.groups6 s1).val = s1.val :=
    Array.from_slice_val h.groups6 s1 (by rw [show s1.val.length = s1.length from rfl, hsl1]; rfl)
  exact ⟨hff, hsc2, hne_all, fun x => by rw [hfrom]; exact hall x⟩

end IpLayerHost
