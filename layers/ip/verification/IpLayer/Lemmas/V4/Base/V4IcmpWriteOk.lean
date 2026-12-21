import IcmpWrite
import IpLayer.Lemmas.V4.Base.Taken

/-! # IP layer proofs: V4 Base

This file: `addressed4_loop_spec`, `foldl_classify4_keep`, `foldl_classify4_not`, `addressed4_spec`, `broadcast4_hostOf_iff`, `local4_hostOf_iff`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem addressed4_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g4 : List U32)
    (none4 : ∀ a, v4.Host.any_ip_ours4 mem host a = ok false)
    (hg4le : host.groups4_len.val ≤ 8)
    (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (s d : U32) (link : fictionet_interface_packets.LinkCast)
    (a : Slice Cidr4) (hle : host.v4_len.val ≤ a.length) :
    ∀ (n : Nat) (at' : Usize) (cast : v4.Cast4), host.v4_len.val - at'.val ≤ n →
      v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits s d link cast a at' ⦃ r =>
        r =
          if ∃ e ∈ (a.val.take host.v4_len.val).drop at'.val, PrefixRejects4 host.config.loopback s e then .Not
          else final4F g4 d (((a.val.take host.v4_len.val).drop at'.val).foldl (fun c e => classify4F c e d) cast) link ⦄ := by
  have hbase : ∀ (cast : v4.Cast4),
      (do
        let b2 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false
        if b2 then
          let b3 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
          if b3 then ok v4.Cast4.Not else ok v4.Cast4.Ours
        else
          let b3 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
          if b3 then
            let i15 ← d >>> 28#i32
            if i15 = 14#u32 then
              let b4 ← Host.has_group4 mem host d
              if b4 then ok v4.Cast4.Multicast
              else
                let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
                if b5 then
                  if host.config.any_ip then
                    let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                    if b6 then ok cast
                    else do
                      let b7 ← v4.Host.any_ip_ours4 mem host d
                      if b7 then ok v4.Cast4.Ours else ok cast
                  else ok cast
                else ok cast
            else
              let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
              if b5 then
                if host.config.any_ip then
                  let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                  if b6 then ok cast
                  else do
                    let b7 ← v4.Host.any_ip_ours4 mem host d
                    if b7 then ok v4.Cast4.Ours else ok cast
                else ok cast
              else ok cast
          else
            let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
            if b5 then
              if host.config.any_ip then
                let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                if b6 then ok cast
                else do
                  let b7 ← v4.Host.any_ip_ours4 mem host d
                  if b7 then ok v4.Cast4.Ours else ok cast
              else ok cast
            else ok cast) ⦃ r => r = final4F g4 d cast link ⦄ := by
    intro cast
    cases cast with
    | Ours => cases link <;> simp [final4F, WP.spec_ok]
    | Broadcast => simp [final4F, WP.spec_ok]
    | Multicast => simp [final4F, WP.spec_ok]
    | Acquiring => simp [final4F, WP.spec_ok]
    | Not =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i15, hi15, _⟩
      have hi15v : i15.val = d.val / 268435456 := by rw [hi15, Nat.shiftRight_eq_div_pow]
      by_cases h14 : i15 = 14#u32
      · have hd14 : d.val / 268435456 = 14 := by rw [← hi15v, h14]; rfl
        simp only [h14, ↓reduceIte]
        step with host_has_group4_spec mem host d hg4le as ⟨b4, hb4⟩
        rw [hg4eq] at hb4
        have hb4_iff : b4 = true ↔ d ∈ g4 := by
          rw [hb4, List.any_eq_true]; simp [eq_comm]
        by_cases hmem : d ∈ g4
        · have hb4t : b4 = true := hb4_iff.mpr hmem
          simp [hb4t, final4F, hd14, hmem, WP.spec_ok]
        · have hb4f : b4 = false := Bool.eq_false_iff.mpr (mt hb4_iff.mp hmem)
          cases link <;> simp [hb4f, none4 d, final4F, hd14, hmem, WP.spec_ok]
      · have hnd14 : d.val / 268435456 ≠ 14 := fun h => h14 (UScalar.eq_of_val_eq (by rw [hi15v, h]; rfl))
        cases link <;> simp [h14, none4 d, final4F, hnd14, WP.spec_ok]
  have hhost_eta : Host.mk host.config host.v4 host.v4_len host.v6 host.v6_len host.last4 host.last6
      host.limit host.limit4 host.icmp host.payload_max host.routes4_len
      host.routes6_len host.now host.last4_until host.last6_until host.routes4 host.routes6
      host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set
      host.redirect4_gw host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits = host := by
    cases host; rfl
  intro n
  induction n with
  | zero =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    have hge : ¬ at' < host.v4_len := by scalar_tac
    have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp only [hge, ↓reduceIte, hnil, List.not_mem_nil, false_and, exists_false, List.foldl_nil, hhost_eta]
    exact hbase cast
  | succ n ih =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    by_cases hlt : at' < host.v4_len
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at'.val < host.v4_len.val := by scalar_tac
      have hdrop : (a.val.take host.v4_len.val).drop at'.val =
          a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) ::
          (a.val.take host.v4_len.val).drop (at'.val + 1) := by
        have hlt_t : at'.val < (a.val.take host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; omega
        rw [List.drop_eq_getElem_cons hlt_t, List.getElem_take]
      step as ⟨e, he⟩
      have he_eq : e = a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) := by
        simpa [getElem!_pos, Slice.length] using he
      obtain ⟨allowed, runAllowed, resultAllowed⟩ :=
        ok_of_spec (source_allowed_by_prefix4_spec e s host.config.loopback)
      rw [runAllowed, bind_ok, resultAllowed]
      by_cases rejected : PrefixRejects4 host.config.loopback s e
      · simp only [rejected, ↓reduceIte, Bool.false_eq_true, WP.spec_ok]
        rw [hdrop, ← he_eq]
        simp [rejected]
      · simp only [rejected, ↓reduceIte]
        obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
        rw [hc1, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 c1 (by scalar_tac))
        intro r hr
        rw [hr, hat1, hc1v, hdrop, ← he_eq]
        simp [rejected]
    · simp only [hlt, ↓reduceIte]
      have hge : host.v4_len.val ≤ at'.val := by scalar_tac
      have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      simp only [hnil, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.foldl_nil, hhost_eta]
      exact hbase cast

private theorem foldl_classify4_keep (l : List Cidr4) (d : U32) (c : v4.Cast4) (hne : c ≠ .Not) :
    l.foldl (fun acc e => classify4F acc e d) c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have : classify4F c x d = c := by cases c <;> simp_all [classify4F]
    rw [this]; exact ih c hne

private theorem foldl_classify4_not (l : List Cidr4) (d : U32)
    (H : ∀ e ∈ l, ∀ f ∈ l, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) :
    l.foldl (fun acc e => classify4F acc e d) .Not =
      if ∃ e ∈ l, e.address.val = d.val then .Ours
      else if ∃ e ∈ l, e.«prefix».val < 31 ∧ (directed e).toNat = d.val then .Broadcast
      else .Not := by
  induction l with
  | nil => simp
  | cons e t ih =>
    have Ht : ∀ x ∈ t, ∀ y ∈ t, y.«prefix».val < 31 → x.address.val ≠ (directed y).toNat :=
      fun x hx y hy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    by_cases ha : e.address = d
    · have hstep : classify4F .Not e d = .Ours := by simp [classify4F, ha]
      rw [hstep, foldl_classify4_keep t d .Ours (by simp)]
      have hex : ∃ x ∈ e :: t, x.address.val = d.val := ⟨e, List.mem_cons_self, by rw [ha]⟩
      simp only [hex, ↓reduceIte]
    · have hav : e.address.val ≠ d.val := fun h => ha (UScalar.eq_of_val_eq h)
      by_cases hb : e.«prefix».val < 31 ∧ directed e = d.bv
      · have hstep : classify4F .Not e d = .Broadcast := by simp [classify4F, ha, hb]
        rw [hstep, foldl_classify4_keep t d .Broadcast (by simp)]
        have hbv : (directed e).toNat = d.val := by rw [hb.2]; rfl
        have hno : ¬ ∃ x ∈ e :: t, x.address.val = d.val := by
          rintro ⟨x, hx, hxv⟩
          exact H x hx e List.mem_cons_self hb.1 (by rw [hxv, hbv])
        have hyes : ∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val :=
          ⟨e, List.mem_cons_self, hb.1, hbv⟩
        simp only [hno, hyes, ↓reduceIte]
      · have hstep : classify4F .Not e d = .Not := by simp [classify4F, ha, hb]
        rw [hstep, ih Ht]
        have hbv : ¬ (e.«prefix».val < 31 ∧ (directed e).toNat = d.val) := by
          rintro ⟨h1, h2⟩
          exact hb ⟨h1, BitVec.eq_of_toNat_eq (by rw [h2]; rfl)⟩
        have h1 : (∃ x ∈ e :: t, x.address.val = d.val) ↔ ∃ x ∈ t, x.address.val = d.val := by simp [hav]
        have h2 : (∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val) ↔
            ∃ x ∈ t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val := by simp [hbv]
        simp only [h1, h2]

/-- Functional specification of `v4.Host.addressed4` under universal-MTU `ConfigOk`. -/
theorem addressed4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hg4le : host.groups4_len.val ≤ 8) (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (none4 : ∀ a, v4.Host.any_ip_ours4 mem host a = ok false) (hloop : host.config.loopback = c.loopback)
    (s d : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host s d link ⦃ r =>
      r =
        if SrcBad4 e4 c.loopback s d then .Not
        else if IsLocal4 e4 d then final4F g4 d .Ours link
        else if IsBcast4 e4 d then .Broadcast
        else if IsGroup4 g4 d then .Multicast
        else .Not ⦄ := by
  unfold v4.Host.addressed4
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have eiv : i.val = s.val / 268435456 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have ei1v : i1.val = s.val / 16777216 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have ei2v : i2.val = d.val / 16777216 := by rw [hi2, Nat.shiftRight_eq_div_pow]
  by_cases hbad : (((i = 14#u32) || (s = core.num.U32.MAX)) || (i1 = 127#u32)) || (i2 = 127#u32)
  · simp only [hbad, ↓reduceIte, WP.spec_ok]
    have hsb : SrcBad4 e4 c.loopback s d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with ((h | h) | h) | h
      · left; left; rw [← eiv, h]; rfl
      · left; right; rw [h]; rfl
      · right; left; rw [← ei1v, h]; rfl
      · right; right; left; rw [← ei2v, h]; rfl
    simp [hsb]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hnb : ¬ ((s.val / 268435456 = 14 ∨ s.val = 4294967295) ∨ s.val / 16777216 = 127 ∨
        d.val / 16777216 = 127) := by
      rintro ((h | h) | h | h)
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; left; exact UScalar.eq_of_val_eq (by rw [eiv, h]; rfl))
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; right; exact UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact UScalar.eq_of_val_eq (by rw [ei1v, h]; rfl))
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact UScalar.eq_of_val_eq (by rw [ei2v, h]; rfl))
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    have hown_facts : ∀ e ∈ e4, e.address.val ≠ 4294967295 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 3758096385 := by
      intro e he
      have h0 := (hok.addrs4_ok e he).net_ne_zero
      have h224 := (hok.addrs4_ok e he).net_below_multicast
      omega
    have hdir_ne : ∀ e ∈ e4, ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat :=
      fun e he f hf hp => (hok.addrs4_ok e he).not_directed f hf hp
    have hg4_14 : ∀ g ∈ g4, g.val / 268435456 = 14 := fun g hg => (hok.groups4_ok g hg).1
    have hrun : ∀ (c0 : v4.Cast4),
        (do
          let addresses ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
          v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
            host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
            host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
            host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
            host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
            host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits s d link c0 addresses 0#usize) ⦃ r =>
          r =
            if ∃ e ∈ e4, PrefixRejects4 c.loopback s e then .Not
            else final4F g4 d (e4.foldl (fun acc e => classify4F acc e d) c0) link ⦄ := by
      intro c0
      rw [hs4, bind_ok]
      apply WP.spec_mono (addressed4_loop_spec mem host g4 none4 hg4le hg4eq s d link s4 hs4le host.v4_len.val 0#usize c0 (by simp))
      intro r hr
      rw [hr]
      have hdrop0 : (s4.val.take host.v4_len.val).drop (0#usize : Usize).val = e4 := by
        simp [hs4eq]
      rw [hdrop0, hloop]
    by_cases hbc0 : (d = core.num.U32.MAX) || (d = 0#u32)
    · simp only [hbc0, ↓reduceIte, bind_ok]
      apply WP.spec_mono (hrun .Broadcast)
      intro r hr
      have hd0m : d.val = 4294967295 ∨ d.val = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbc0
        rcases hbc0 with h | h <;> [left; right] <;> rw [h]
        · exact hmax
        · rfl
      have hnot_loc : ¬ IsLocal4 e4 d := by
        rintro ⟨e, he, h⟩
        rcases hd0m with e1 | e1
        · exact (hown_facts e he).1 (h.trans e1)
        · exact (hown_facts e he).2.1 (h.trans e1)
      have hbcast : IsBcast4 e4 d := by
        rcases hd0m with e1 | e1 <;> [exact Or.inl e1; exact Or.inr (Or.inl e1)]
      rw [hr, foldl_classify4_keep e4 d .Broadcast (by simp)]
      by_cases hsb' : ∃ e ∈ e4, PrefixRejects4 c.loopback s e
      · have hsb : SrcBad4 e4 c.loopback s d := Or.inr (Or.inr (Or.inr hsb'))
        simp [hsb', hsb]
      · have hnsb : ¬ SrcBad4 e4 c.loopback s d := by
          unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
        simp [hsb', hnsb, hnot_loc, hbcast, final4F]
    · simp only [hbc0, Bool.false_eq_true, ↓reduceIte]
      have hnd0m : d.val ≠ 4294967295 ∧ d.val ≠ 0 := by
        constructor <;> intro h <;> apply hbc0 <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
        · left; exact UScalar.eq_of_val_eq (by rw [h, hmax])
        · right; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
      by_cases hmc : d = 3758096385#u32
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmc h), bind_ok]
        apply WP.spec_mono (hrun .Multicast)
        intro r hr
        have hdv : d.val = 3758096385 := by rw [hmc]; rfl
        have hnot_loc : ¬ IsLocal4 e4 d := by
          rintro ⟨e, he, h⟩; exact (hown_facts e he).2.2 (h.trans hdv)
        have hnot_bc : ¬ IsBcast4 e4 d := by
          rintro (h | h | ⟨e, he, hp, h⟩)
          · omega
          · omega
          · exact directed_not_mcast e (hok.addrs4_ok e he).net_below_multicast hp (by omega)
        have hgrp : IsGroup4 g4 d := Or.inl hdv
        rw [hr, foldl_classify4_keep e4 d .Multicast (by simp)]
        by_cases hsb' : ∃ e ∈ e4, PrefixRejects4 c.loopback s e
        · have hsb : SrcBad4 e4 c.loopback s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 c.loopback s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, hnot_loc, hnot_bc, hgrp, ↓reduceIte, final4F]
      · simp only [hmc, ↓reduceIte, bind_ok]
        apply WP.spec_mono (hrun .Not)
        intro r hr
        have hnmc : d.val ≠ 3758096385 := fun h => hmc (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [hr, foldl_classify4_not e4 d hdir_ne]
        by_cases hsb' : ∃ e ∈ e4, PrefixRejects4 c.loopback s e
        · have hsb : SrcBad4 e4 c.loopback s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 c.loopback s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, ↓reduceIte]
          by_cases hloc : IsLocal4 e4 d
          · have hloc' : ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
          · have hloc' : ¬ ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
            have hbc_iff : IsBcast4 e4 d ↔ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val := by
              unfold IsBcast4; simp [hnd0m.1, hnd0m.2]
            by_cases hbc : IsBcast4 e4 d
            · simp only [hbc, hbc_iff.mp hbc, ↓reduceIte, final4F]
            · simp only [hbc, mt hbc_iff.mpr hbc, ↓reduceIte, final4F]
              by_cases hmem : d ∈ g4
              · have hd14 : d.val / 268435456 = 14 := hg4_14 d hmem
                have hgrp : IsGroup4 g4 d := Or.inr hmem
                simp [hd14, hmem, hgrp]
              · have hngrp : ¬ IsGroup4 g4 d := by unfold IsGroup4; simp [hnmc, hmem]
                simp [hmem, hngrp]

theorem broadcast4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 x.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val := by
  rw [hostOf_broadcast4]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hp, hbytes⟩
    exact ⟨e, he, hp, (natBytes4_inj x.val (directed e).toNat (u32_lt x) (directed e).isLt hbytes).symm⟩
  · rintro ⟨e, he, hp, hv⟩
    exact ⟨e, he, hp, by rw [hv]⟩

theorem local4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).local4 (natBytes 4 x.val) = true ↔ IsLocal4 e4 x := by
  rw [hostOf_local4]
  simp only [IsLocal4, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hbytes⟩
    exact ⟨e, he, (natBytes4_inj x.val e.address.val (u32_lt x) (u32_lt e.address) hbytes).symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by rw [hv]⟩

theorem groups4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).groups4 (natBytes 4 x.val) = true ↔ IsGroup4 g4 x := by
  have hall : ([224, 0, 0, 1] : List UInt8) = natBytes 4 3758096385 := by decide
  rw [hostOf_groups4]
  simp only [IsGroup4, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hall]
  constructor
  · rintro (h | ⟨g, hg, hbytes⟩)
    · exact Or.inl (natBytes4_inj x.val 3758096385 (u32_lt x) (by omega) h)
    · have hv := natBytes4_inj x.val g.val (u32_lt x) (u32_lt g) hbytes
      exact Or.inr (UScalar.eq_of_val_eq hv ▸ hg)
  · rintro (h | hx)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x, hx, rfl⟩

theorem zero4_natBytes (x : U32) : zero4 (natBytes 4 x.val) = true ↔ x.val = 0 := by
  have h0 : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
  simp only [zero4, beq_iff_eq, h0]
  exact ⟨fun h => natBytes4_inj x.val 0 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

theorem limited4_natBytes (x : U32) : limited4 (natBytes 4 x.val) = true ↔ x.val = 4294967295 := by
  have hm : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
  simp only [limited4, beq_iff_eq, hm]
  exact ⟨fun h => natBytes4_inj x.val 4294967295 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

theorem loopback4_natBytes (x : U32) : loopback4 (natBytes 4 x.val) = true ↔ x.val / 16777216 = 127 := by
  unfold loopback4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp

theorem multicast4_natBytes (x : U32) : multicast4 (natBytes 4 x.val) = true ↔ x.val / 268435456 = 14 := by
  unfold multicast4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

theorem classE4_natBytes (x : U32) : classE4 (natBytes 4 x.val) = true ↔ 15 ≤ x.val / 268435456 := by
  unfold classE4
  have hlt := u32_lt x
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

theorem broadcastTo4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (d : U32) :
    broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔ IsBcast4 e4 d := by
  unfold broadcastTo4 IsBcast4
  simp only [Bool.or_eq_true, limited4_natBytes, zero4_natBytes, broadcast4_hostOf_iff]
  tauto

theorem validSource4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (s : U32) :
    validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 s.val) = true ↔
      ¬ ((s.val / 268435456 = 14 ∨ s.val = 4294967295) ∨ s.val / 16777216 = 127 ∨
        ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) := by
  unfold validSource4
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    limited4_natBytes, broadcast4_hostOf_iff, multicast4_natBytes, loopback4_natBytes]
  constructor
  · rintro ⟨⟨⟨hnlim, hnbc⟩, hnmc⟩, hnlb⟩
    rintro ((hmc | hlim) | h127 | hdir)
    · exact hnmc hmc
    · exact hnlim hlim
    · exact hnlb h127
    · exact hnbc hdir
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro hlim; exact h (Or.inl (Or.inr hlim))
    · intro hdir; exact h (Or.inr (Or.inr hdir))
    · intro hmc; exact h (Or.inl (Or.inl hmc))
    · intro hlb; exact h (Or.inr (Or.inl hlb))

theorem validReceivedSource4_hostOf_iff (c : Config) (e4 : List Cidr4)
    (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s : U32) :
    validSource4InProfile (hostOf c e4 e6 g4 g6) (natBytes 4 s.val)
        (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ↔
      ¬ ((s.val / 268435456 = 14 ∨ s.val = 4294967295) ∨ s.val / 16777216 = 127 ∨
        ∃ e ∈ e4, PrefixRejects4 c.loopback s e) := by
  have rejects : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = !c.loopback := rfl
  rw [rejects]
  simp only [validSource4InProfile, Bool.and_eq_true, Bool.not_eq_true',
    validSource4_hostOf_iff, PrefixRejects4]
  constructor
  · rintro ⟨valid, own⟩ (high | loopAddr | ⟨entry, member, broadcast | ⟨ordinary, equal⟩⟩)
    · exact valid (Or.inl high)
    · exact valid (Or.inr (Or.inl loopAddr))
    · exact valid (Or.inr (Or.inr ⟨entry, member, broadcast⟩))
    · have assigned := (local4_hostOf_iff c e4 e6 g4 g6 s).mpr ⟨entry, member, equal⟩
      rw [ordinary, assigned] at own
      cases own
  · intro valid
    refine ⟨?_, ?_⟩
    · rintro (high | loopAddr | ⟨entry, member, broadcast⟩)
      · exact valid (Or.inl high)
      · exact valid (Or.inr (Or.inl loopAddr))
      · exact valid (Or.inr (Or.inr ⟨entry, member, Or.inl broadcast⟩))
    · apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨ordinary, address⟩ := Bool.and_eq_true_iff.mp bad
      obtain ⟨entry, member, equal⟩ := (local4_hostOf_iff c e4 e6 g4 g6 s).mp address
      exact valid (Or.inr (Or.inr ⟨entry, member, Or.inr ⟨by simpa only [Bool.not_eq_true'] using ordinary, equal⟩⟩))

theorem destined4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6) (d : U32) :
    destined4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔
      d.val / 16777216 ≠ 127 ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) := by
  unfold destined4
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    loopback4_natBytes, local4_hostOf_iff, broadcastTo4_hostOf_iff, groups4_hostOf_iff, multicast4_natBytes]
  constructor
  · rintro ⟨h127, (hl | hb) | ⟨_, hg⟩⟩
    · exact ⟨h127, Or.inl hl⟩
    · exact ⟨h127, Or.inr (Or.inl hb)⟩
    · exact ⟨h127, Or.inr (Or.inr hg)⟩
  · rintro ⟨h127, hl | hb | hg⟩
    · exact ⟨h127, Or.inl (Or.inl hl)⟩
    · exact ⟨h127, Or.inl (Or.inr hb)⟩
    · refine ⟨h127, Or.inr ⟨?_, hg⟩⟩
      rcases hg with h | hm
      · omega
      · exact (hok.groups4_ok d hm).1

theorem local4_facts (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (d : U32) (hl : IsLocal4 e4 d) :
    ¬ IsBcast4 e4 d ∧ d.val / 268435456 < 14 ∧ d.val / 16777216 ≠ 0 ∧ d.val / 16777216 ≠ 127 := by
  obtain ⟨e, he, hv⟩ := hl
  have he4 := hok.addrs4_ok e he
  have h0 := he4.net_ne_zero; have h127 := he4.net_ne_loopback
  have h224 := he4.net_below_multicast; have hnd := he4.not_directed
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (h1 | h2 | ⟨f, hf, hp, hd⟩)
  · omega
  · omega
  · exact hnd f hf hp (by omega)

/-- `addressed4` returns non-`Not` iff `Addressed4 (hostOf c e4 e6 g4 g6)` holds. -/
theorem addressed4_iff_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (w : List UInt8) (hw : 20 ≤ w.length)
    (s d : U32) (hs : s.val = v4Src w) (hd : d.val = v4Dst w)
    (link : fictionet_interface_packets.LinkCast) :
    let cast :=
      if SrcBad4 e4 c.loopback s d then v4.Cast4.Not
      else if IsLocal4 e4 d then final4F g4 d .Ours link
      else if IsBcast4 e4 d then .Broadcast
      else if IsGroup4 g4 d then .Multicast
      else .Not
    (cast ≠ .Not ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link)) ∧
    (cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 d ∧ link ≠ .Broadcast) ∧
    (cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 d ∧ ¬ IsLocal4 e4 d) ∧
    (cast = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsGroup4 g4 d ∧ ¬ IsLocal4 e4 d ∧ ¬ IsBcast4 e4 d) := by
  have hsrc_eq : source4 w = natBytes 4 s.val := by
    have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
    have h := natBytes_addr4 (source4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 w) 0 4 = s.val := by
      rw [hs]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt s)]
  have hdst_eq : destination4 w = natBytes 4 d.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have h := natBytes_addr4 (destination4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = d.val := by
      rw [hd]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt d)]
  have hgrp_14 : IsGroup4 g4 d → d.val / 268435456 = 14 := by
    rintro (h | hm)
    · omega
    · exact (hok.groups4_ok d hm).1
  have haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ↔
      ¬ SrcBad4 e4 c.loopback s d ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) ∧
      (link = .Broadcast → IsBcast4 e4 d ∨ d.val / 268435456 = 14) := by
    unfold Addressed4 SrcBad4
    rw [hsrc_eq, hdst_eq, destined4_hostOf_iff c e4 e6 g4 g6 hok, validReceivedSource4_hostOf_iff,
      Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
    have hlink : castOf link = .broadcast ↔ link = .Broadcast := by cases link <;> simp [castOf]
    rw [hlink]
    constructor
    · rintro ⟨⟨hd127, hdest⟩, hvs, hbc⟩
      refine ⟨?_, hdest, hbc⟩
      rintro (h14 | hs127 | hd | hdir)
      · exact hvs (Or.inl h14)
      · exact hvs (Or.inr (Or.inl hs127))
      · exact hd127 hd
      · exact hvs (Or.inr (Or.inr hdir))
    · rintro ⟨hnsb, hdest, hbc⟩
      refine ⟨⟨fun h => hnsb (Or.inr (Or.inr (Or.inl h))), hdest⟩, ?_, hbc⟩
      rintro (h14 | hs127 | hdir)
      · exact hnsb (Or.inl h14)
      · exact hnsb (Or.inr (Or.inl hs127))
      · exact hnsb (Or.inr (Or.inr (Or.inr hdir)))
  dsimp only
  by_cases hsb : SrcBad4 e4 c.loopback s d
  · simp [hsb, haddr]
  · by_cases hloc : IsLocal4 e4 d
    · obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok d hloc
      cases link <;> simp [hsb, hloc, final4F, haddr, hnb, show ¬ d.val / 268435456 = 14 by omega]
    · by_cases hbc : IsBcast4 e4 d
      · simp [hsb, hloc, hbc, haddr]
      · by_cases hmc : IsGroup4 g4 d
        · simp [hsb, hloc, hbc, hmc, haddr, hgrp_14 hmc]
        · simp [hsb, hloc, hbc, hmc, haddr]

/-! ## `v4.send` specification -/

theorem drop_setSlice_same {α : Type} (l s : List α) (n : Nat) (h : n + s.length ≤ l.length) :
    (l.setSlice! n s).drop n = s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have h1 : (l.take n).length = n := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  simp [Nat.min_eq_left (by omega : s.length ≤ l.length - n)]

theorem v4_icmp_write_ok (msg : fictionet_proto_ip.icmp.Message) (s2 : Slice U8)
    (hlen8 : 8 ≤ s2.length)
    (hmsg : match msg with
      | .V4EchoReply _ => True
      | .V4DestinationUnreachable code .Unused => code.val = 2 ∨ code.val = 3
      | .V4TimeExceeded code => code.val = 1
      | _ => False) :
    ∃ o', fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2 =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), o') := by
  have hbr : ∀ {α ε} (x : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α ε) =
        ok (.Continue x) := fun _ => rfl
  have hge8 : ¬ Slice.len s2 < 8#usize := by scalar_tac
  cases msg with
  | V4EchoReply e =>
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4EchoReply e) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 0#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4EchoReply e) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4EchoReply e) = ok (.V4, 0#u8, 0#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4EchoReply e)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 0#u8
              let out2 ← Slice.update out1 1#usize 0#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4EchoReply e) out3
              ok (core.result.Result.Ok val, out4)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)
      | .Break res => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
        ok (r3, s2)) = ok (.Ok 8#usize, o4)
    rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
    exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
      rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | V4DestinationUnreachable code mtu =>
    cases mtu with
    | Mtu _ => exact False.elim hmsg
    | Unused =>
      have hcode_le : code.val ≤ 15 := by rcases hmsg with h | h <;> omega
      obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 3#u8 ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho])
      obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize code ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
      obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
      obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4DestinationUnreachable code .Unused) o3 (by
        simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_cons, List.length_nil]
        have : o3.val.length = o3.length := rfl; omega))
      refine ⟨o4, ?_⟩
      unfold fictionet_proto_ip.icmp.write
      have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code = ok (.Ok ()) := by
        unfold fictionet_proto_ip.icmp.check_sent_code
        exact ite_eq_left_iff.mpr (fun h => absurd (show code ≤ 15#u8 by exact hcode_le) h)
      have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused) = ok (.Ok ()) := by
        rcases hmsg with h | h
        · rw [show code = 2#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
        · rw [show code = 3#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
      have hsl : fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused) = ok (.Ok 8#usize) := rfl
      rw [show fictionet_proto_ip.icmp.kind_and_code (.V4DestinationUnreachable code .Unused) = ok (.V4, 3#u8, code) from rfl, bind_ok]
      change (do
        let r ← fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => do
          let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => do
            let r2 ← fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val =>
              if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
              else do
                let out1 ← Slice.update s2 0#usize 3#u8
                let out2 ← Slice.update out1 1#usize code
                let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
                let out4 ← fictionet_proto_ip.icmp.put_fields (.V4DestinationUnreachable code .Unused) out3
                ok (core.result.Result.Ok val, out4)
            | .Break res => do
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
                (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
              ok (r3, s2)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)) = ok (.Ok 8#usize, o4)
      rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
      exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
        rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | V4TimeExceeded code =>
    have hcode1 : code = 1#u8 := UScalar.eq_of_val_eq (by rw [hmsg]; rfl)
    subst hcode1
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 11#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 1#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4TimeExceeded 1#u8) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 1#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4TimeExceeded 1#u8) = ok (.V4, 11#u8, 1#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 11#u8
              let out2 ← Slice.update out1 1#usize 1#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4TimeExceeded 1#u8) out3
              ok (core.result.Result.Ok val, out4)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)
      | .Break res => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
        ok (r3, s2)) = ok (.Ok 8#usize, o4)
    rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
    exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
      rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | _ => exact False.elim hmsg

end IpLayerV4
