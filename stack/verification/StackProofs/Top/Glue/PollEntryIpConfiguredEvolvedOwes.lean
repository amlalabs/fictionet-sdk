import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4ExpireKey
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Expire
import IpLayer.Top.LaterClock

/-! Evolved `Ip.expire` and `OwesPrepare ∨ HeldBack` proof (`ip_owes_of_fits_evolved`)
directly on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`, retained
legacy IPv4 reassemblies, and retained legacy IPv4 owed frames. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerExpire IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedOwes

variable {R MB : Usize}

private abbrev IpTakesOw (R MB : Usize) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (StackEffect.Tx.ipMem R MB)

private def ipTupleOw (s : StackDriven.IpState R MB) :=
  (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max, s.reasm.holding, s.reasm.earliest,
    s.deferred_at, s.retry, s.failed_v6)

private theorem ip_expire_loop_evolved
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (hmtu0 : c.mtu = c₀.mtu)
    (htie : Routes4NoBcastTie e4 r4) (eff : U64)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∀ (fuel : Nat) (s : StackDriven.IpState R MB) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel →
      atIdx.val ≤ s.reasm.count.val →
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
      s.host.now.val ≤ eff.val → eff.val < U64.max →
      ∃ s1 q1,
        Ip.expire_loop (StackEffect.Tx.ipMem R MB) s eff atIdx = ok (ipTupleOw s1) ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q1 ∧
        s.host.icmp.len.val ≤ s1.host.icmp.len.val ∧
        s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
        s1.host.now.val ≤ eff.val
  | 0, s, q, atIdx, hfuel, hat_le, hinv, _, _, _, heff_ge, _ => by
    have hcond_f : ¬ (atIdx < s.reasm.count) := by scalar_tac
    exact ⟨s, q, by rw [Ip.expire_loop]; simp only [hcond_f, ↓reduceIte]; rfl,
      hinv, le_refl _, rfl, rfl, heff_ge⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, hinv6, hunf, hns, heff_ge, heff_lt => by
    let mem := StackEffect.Tx.ipMem R MB
    by_cases hcond : atIdx < s.reasm.count
    · have hlt : atIdx.val < s.reasm.count.val := by scalar_tac
      obtain ⟨rCfg, hto, hreasm⟩ := hinv.reasm
      obtain ⟨ss, bs, b, hexp_at⟩ := reasm_expired_at mem rCfg s.reasm q.reasm atIdx eff hreasm hlt
      have hvl := hexp_at.idx_lt; have hexp_post := hexp_at.post
      obtain ⟨nxt, hnxt_op, hnxt_val⟩ := ok_of_spec (UScalar.add_spec (x := atIdx) (y := 1#usize) (by
        have := hinv.slotsFrozen; have : atIdx.val < s.reasm.count.val := hlt; scalar_tac))
      have hnxt_v : nxt.val = atIdx.val + 1 := hnxt_val
      have ow_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
          x = ok a → f a = r → (do let y ← x; f y) = r := fun hx hf => by rw [hx, bind_ok, hf]
      cases b with
      | false =>
        obtain ⟨s1, q1, hloop1, hinv1, hicmp1, hdef1, hret1, hnow1⟩ :=
          ip_expire_loop_evolved (plain4 := plain4) hmtu0 htie eff fuel s q nxt
            (by omega) (by omega) hinv hinv6 hunf hns heff_ge heff_lt
        refine ⟨s1, q1, ?_, hinv1, hicmp1, hdef1, hret1, hnow1⟩
        rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]
        exact ow_bind hexp_post.ok_eq (by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; exact ow_bind hnxt_op hloop1)
      | true =>
        obtain ⟨hsl_act, _⟩ := hexp_post.expired_iff.mp rfl
        obtain ⟨r_ent, hentry⟩ := hexp_post.on_expired rfl
        have hexp_r : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val := by
          rw [← hto]; exact hentry.past_timeout
        have hstep_slot : ∃ s_m q_m,
            Ip.end_slot mem s atIdx eff = ok s_m ∧
            IpEvolvedInv c e4 e6 r4 r6 g4 g6 s_m q_m ∧
            ReasmV6Inv (hostOf c e4 e6 g4 g6) q_m.reasm ∧
            (∀ e ∈ q_m.reasm, ¬ ∃ n z, Finished e.2 n z) ∧
            (r4 = [] ∨ NoStaleRoute4 (redirOf s_m.host) q_m.paths) ∧
            s_m.reasm.count = s.reasm.count ∧
            s.host.icmp.len.val ≤ s_m.host.icmp.len.val ∧
            s_m.deferred_at = s.deferred_at ∧ s_m.retry = s.retry ∧
            s_m.host.now.val ≤ eff.val := by
          cases hver : (ss.val[atIdx.val]'hvl).key.version with
          | V4 =>
            obtain ⟨h1, r1, owe, _, hend⟩ := end_slot4_evolved (plain4 := plain4) hinv hmtu0 hns htie hto hreasm atIdx eff
              heff_ge heff_lt hlt ss bs hexp_post.slots_ref hexp_post.memory_ref hvl hsl_act hver r_ent
              hentry.mem (hunf _ hentry.mem) hexp_r hentry.slot_matches
            have hicmp_le : s.host.icmp.len.val ≤ h1.icmp.len.val := by
              have h1l := hend.inv.owed.frames_len; have h0l := hinv.owed.frames_len
              simp only [List.length_append] at h1l; omega
            exact ⟨{ s with host := h1, reasm := r1 }, _, hend.run, hend.inv,
              fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0,
              fun e he => hunf e (List.mem_filter.mp he).1,
              by rw [hend.redir_eq]; exact hns, hend.count, hicmp_le, rfl, rfl, by rw [hend.now_eq]⟩
          | V6 =>
            obtain ⟨h1, r1, owe, _, hend⟩ := end_slot6_evolved s q hinv (reasmV6Inv_stored hinv6) atIdx eff
              heff_ge heff_lt hlt ss bs hexp_post.slots_ref hexp_post.memory_ref hvl hsl_act hver r_ent
              hentry.mem ⟨fun k _ _ => hto k, fun _ _ _ => rfl⟩ hreasm hentry.slot_matches (hunf _ hentry.mem) hexp_r
            have hicmp_le : s.host.icmp.len.val ≤ h1.icmp.len.val := by
              have h1l := hend.inv.owed.frames_len; have h0l := hinv.owed.frames_len
              cases owe <;> simp [Whole.State.owe] at h1l <;> omega
            have hred_eq : redirOf h1 = redirOf s.host := by
              unfold redirOf
              rw [hend.core.redirect4_set, hend.core.redirect4_src, hend.core.redirect4_dst,
                  hend.core.redirect4_tos, hend.core.redirect4_gw]
            exact ⟨{ s with host := h1, reasm := r1 }, _, hend.end_slot_ok, hend.inv,
              fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0,
              fun e he => hunf e (List.mem_filter.mp he).1,
              by rw [hred_eq]; exact hns, hend.count, hicmp_le, rfl, rfl, by rw [hend.core.now_eq]⟩
        obtain ⟨s_m, q_m, hend_ok, hinv_m, hinv6_m, hunf_m, hns_m, hcnt_m, hicmp_m, hdef_m, hret_m, hnow_m⟩ := hstep_slot
        obtain ⟨s1, q1, hloop1, hinv1, hicmp1, hdef1, hret1, hnow1⟩ :=
          ip_expire_loop_evolved (plain4 := plain4) hmtu0 htie eff fuel s_m q_m nxt
            (by rw [hcnt_m]; omega) (by rw [hcnt_m]; omega)
            hinv_m hinv6_m hunf_m hns_m hnow_m heff_lt
        refine ⟨s1, q1, ?_, hinv1, le_trans hicmp_m hicmp1, hdef1.trans hdef_m, hret1.trans hret_m, hnow1⟩
        rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]
        exact ow_bind hexp_post.ok_eq (by simp only [↓reduceIte]; exact ow_bind hend_ok (ow_bind hnxt_op hloop1))
    · exact ⟨s, q, by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]; rfl,
        hinv, le_refl _, rfl, rfl, heff_ge⟩

private theorem ip_prepare_from_leftOwed_evolved
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    (now : U64)
    (hfits : LeftOwed (StackEffect.Tx.ipMem R MB) s.host (callNow now))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ o s1,
      (IpTakesOw R MB).LayerInst.prepare s now = ok (o, s1) ∧
      (s.deferred_at = core.num.U64.MAX → s.retry = none → o.isSome = true) := by
  let mem := StackEffect.Tx.ipMem R MB
  let now1 : U64 := callNow now
  have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
  have hnow1_lt : now1.val < U64.max := by dsimp only [now1]; rw [callNow_val]; omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  -- Step 1: `want_wake` arithmetic
  obtain ⟨ww, hww⟩ : ∃ ww : U64,
      (if s.host.want_wake != core.num.U64.MAX then do
        let eff ← if now1 > s.host.now then ok now1 else ok s.host.now
        if s.host.want_wake = 0#u64 then do
          let i1 ← core.num.U64.MAX - 1#u64
          if eff < i1 then eff + 1#u64 else ok i1
        else if s.host.want_wake <= eff then ok core.num.U64.MAX else ok s.host.want_wake
      else ok s.host.want_wake) = ok ww := by
    by_cases hne : (s.host.want_wake != core.num.U64.MAX) = true
    · simp only [hne, ↓reduceIte]
      let eff : U64 := if now1 > s.host.now then now1 else s.host.now
      have heff_ok : (if now1 > s.host.now then ok now1 else ok s.host.now) = ok eff := by dsimp only [eff]; split_ifs <;> rfl
      rw [heff_ok, bind_ok]
      by_cases hw0 : s.host.want_wake = 0#u64
      · simp only [hw0, ↓reduceIte]
        obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
          show (1#u64 : U64).val ≤ core.num.U64.MAX.val; rw [hmax64]; simp [U64.max, U64.numBits]))
        rw [hi1, bind_ok]
        by_cases hlt : eff < i1
        · obtain ⟨e1, he1, _⟩ := ok_of_spec (UScalar.add_spec (x := eff) (y := 1#u64) (by
            have h1 : eff.val < i1.val := by scalar_tac
            have h2 : i1.val = core.num.U64.MAX.val - 1 := by simpa [show (1#u64 : U64).val = 1 from rfl] using hi1v
            have h3 : core.num.U64.MAX.val = U64.max := hmax64
            scalar_tac))
          exact ⟨e1, by simp only [hlt, ↓reduceIte, he1]⟩
        · exact ⟨i1, by simp only [hlt, ↓reduceIte]⟩
      · simp only [hw0, ↓reduceIte]; split_ifs <;> exact ⟨_, rfl⟩
    · exact ⟨s.host.want_wake, by simp [hne]⟩
  -- Step 2: `set_now` if routes4_len ||| routes6_len ≠ 0
  let h0 : Host _ _ _ _ _ _ _ _ _ _ _ := { s.host with want_wake := ww }
  have hinv0 : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h0 } q :=
    { hinv with pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩ }
  obtain ⟨h_sn, hsn_ok, hinv_sn, hsn_icmp, hsn_pmtu, hsn_red, hsn_now_le, hsn_now_ge⟩ :
      ∃ h_sn, (if (s.host.routes4_len ||| s.host.routes6_len) != 0#usize then Host.set_now mem h0 now1 else ok h0) = ok h_sn ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_sn } q ∧
        h_sn.icmp = s.host.icmp ∧
        (h_sn.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_sn = IpLayerPmtu.owedCount s.host ∧
         h_sn.payload_max = s.host.payload_max ∧ h_sn.config = s.host.config) ∧
        redirOf h_sn = redirOf s.host ∧
        h_sn.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_sn.now.val := by
    by_cases hrz : ((s.host.routes4_len ||| s.host.routes6_len) != 0#usize) = true
    · have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
      obtain ⟨h_sn, hset, hnow_sn, _, _, hinv_sn⟩ := hinv0.with_set_now_later now1
      have hfields : h_sn.icmp = h0.icmp ∧ h_sn.pmtu6 = h0.pmtu6 ∧ IpLayerPmtu.owedCount h_sn = IpLayerPmtu.owedCount h0 ∧
          h_sn.payload_max = h0.payload_max ∧ h_sn.config = h0.config ∧ redirOf h_sn = redirOf h0 := by
        unfold Host.set_now at hset; rw [call_time_eq, bind_ok] at hset
        split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine ⟨h_sn, by simp only [hrz, ↓reduceIte]; exact hset, hinv_sn, hfields.1,
        ⟨hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1⟩, hfields.2.2.2.2.2,
        by rw [hnow_sn, hct], by rw [hnow_sn, hct]; exact le_max_right _ _⟩
    · exact ⟨h0, by simp only [hrz, Bool.false_eq_true, ↓reduceIte], hinv0, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, le_max_right _ _, le_refl _⟩
  -- Step 3: `ident4_wake` + `path_mtu_clock`
  have htick_step : ∀ (hx : Host _ _ _ _ _ _ _ _ _ _ _),
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } q →
      hx.now.val ≤ max now1.val s.host.now.val →
      ∃ hy, Host.tick mem hx now1 = ok (hy.now, hy) ∧
        hy = { hx with now := hy.now } ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hy } q ∧
        hx.now.val ≤ hy.now.val ∧ hy.now.val ≤ max now1.val s.host.now.val := by
    intro hx hinvx hle
    obtain ⟨eff, hy, htp⟩ := host_tick_val mem hx now1
    have hnb : hx.now.val < U64.max := hinvx.nowBelowMax
    have heff_val : eff.val = max now1.val hx.now.val := by rw [htp.eff_val, show min now1.val (U64.max - 1) = now1.val by omega, Nat.max_comm]
    have hge : hx.now.val ≤ eff.val := by omega
    have hlt : eff.val < U64.max := by omega
    have hinv_eff : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { hx with now := eff } } q := hinvx.with_now hge hlt
    have hhy := htp.host_eq; subst hhy
    exact ⟨{ hx with now := eff }, htp.run, rfl, hinv_eff, hge, by change eff.val ≤ max now1.val s.host.now.val; omega⟩
  obtain ⟨h_mid, hmid_ok, hinv_mid, hmid_icmp, hmid_pmtu, hmid_red, hmid_now_le, hmid_now_ge⟩ :
      ∃ h_mid : Host _ _ _ _ _ _ _ _ _ _ _,
        (if h_sn.ident4_wake != 0#u64 then
          if h_sn.ident4_wake <= now1 then do
            let (_, h1) ← Host.tick mem h_sn now1
            ok (h1.config, h1.v4, h1.v4_len, h1.v6, h1.v6_len, h1.last4, h1.last6, h1.limit, h1.limit4, h1.icmp,
              h1.payload_max, h1.routes4_len, h1.routes6_len, h1.now, h1.last4_until, h1.last6_until, h1.routes4,
              h1.routes6, h1.want_wake, h1.redirect4_src, h1.redirect4_dst, h1.redirect4_tos, h1.redirect4_set,
              h1.redirect4_gw, h1.groups4_len, h1.groups6_len, h1.groups4, h1.groups6, h1.pmtu6, h1.path_mtu_entries,
              h1.has_pmtu4, h1.has_pmtu6, h1.ident4, 0#u64, h1.link_mtu6, h1.six, h1.acquiring4, h1.pmtu4,
              h1.address_limits, h1.route_limits)
          else if h_sn.ident4_wake <= h_sn.now then do
            let (_, h1) ← Host.tick mem h_sn now1
            ok (h1.config, h1.v4, h1.v4_len, h1.v6, h1.v6_len, h1.last4, h1.last6, h1.limit, h1.limit4, h1.icmp,
              h1.payload_max, h1.routes4_len, h1.routes6_len, h1.now, h1.last4_until, h1.last6_until, h1.routes4,
              h1.routes6, h1.want_wake, h1.redirect4_src, h1.redirect4_dst, h1.redirect4_tos, h1.redirect4_set,
              h1.redirect4_gw, h1.groups4_len, h1.groups6_len, h1.groups4, h1.groups6, h1.pmtu6, h1.path_mtu_entries,
              h1.has_pmtu4, h1.has_pmtu6, h1.ident4, 0#u64, h1.link_mtu6, h1.six, h1.acquiring4, h1.pmtu4,
              h1.address_limits, h1.route_limits)
          else
            ok (h_sn.config, h_sn.v4, h_sn.v4_len, h_sn.v6, h_sn.v6_len, h_sn.last4, h_sn.last6, h_sn.limit,
              h_sn.limit4, h_sn.icmp, h_sn.payload_max, h_sn.routes4_len, h_sn.routes6_len, h_sn.now,
              h_sn.last4_until, h_sn.last6_until, h_sn.routes4, h_sn.routes6, h_sn.want_wake, h_sn.redirect4_src,
              h_sn.redirect4_dst, h_sn.redirect4_tos, h_sn.redirect4_set, h_sn.redirect4_gw, h_sn.groups4_len,
              h_sn.groups6_len, h_sn.groups4, h_sn.groups6, h_sn.pmtu6, h_sn.path_mtu_entries, h_sn.has_pmtu4,
              h_sn.has_pmtu6, h_sn.ident4, h_sn.ident4_wake, h_sn.link_mtu6, h_sn.six, h_sn.acquiring4,
              h_sn.pmtu4, h_sn.address_limits, h_sn.route_limits)
        else
          ok (h_sn.config, h_sn.v4, h_sn.v4_len, h_sn.v6, h_sn.v6_len, h_sn.last4, h_sn.last6, h_sn.limit,
            h_sn.limit4, h_sn.icmp, h_sn.payload_max, h_sn.routes4_len, h_sn.routes6_len, h_sn.now,
            h_sn.last4_until, h_sn.last6_until, h_sn.routes4, h_sn.routes6, h_sn.want_wake, h_sn.redirect4_src,
            h_sn.redirect4_dst, h_sn.redirect4_tos, h_sn.redirect4_set, h_sn.redirect4_gw, h_sn.groups4_len,
            h_sn.groups6_len, h_sn.groups4, h_sn.groups6, h_sn.pmtu6, h_sn.path_mtu_entries, h_sn.has_pmtu4,
            h_sn.has_pmtu6, h_sn.ident4, h_sn.ident4_wake, h_sn.link_mtu6, h_sn.six, h_sn.acquiring4,
            h_sn.pmtu4, h_sn.address_limits, h_sn.route_limits)) =
        ok (h_mid.config, h_mid.v4, h_mid.v4_len, h_mid.v6, h_mid.v6_len, h_mid.last4, h_mid.last6, h_mid.limit,
            h_mid.limit4, h_mid.icmp, h_mid.payload_max, h_mid.routes4_len, h_mid.routes6_len, h_mid.now,
            h_mid.last4_until, h_mid.last6_until, h_mid.routes4, h_mid.routes6, h_mid.want_wake, h_mid.redirect4_src,
            h_mid.redirect4_dst, h_mid.redirect4_tos, h_mid.redirect4_set, h_mid.redirect4_gw, h_mid.groups4_len,
            h_mid.groups6_len, h_mid.groups4, h_mid.groups6, h_mid.pmtu6, h_mid.path_mtu_entries, h_mid.has_pmtu4,
            h_mid.has_pmtu6, h_mid.ident4, h_mid.ident4_wake, h_mid.link_mtu6, h_mid.six, h_mid.acquiring4,
            h_mid.pmtu4, h_mid.address_limits, h_mid.route_limits) ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_mid } q ∧
        h_mid.icmp = s.host.icmp ∧
        (h_mid.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_mid = IpLayerPmtu.owedCount s.host ∧
         h_mid.payload_max = s.host.payload_max ∧ h_mid.config = s.host.config) ∧
        redirOf h_mid = redirOf s.host ∧
        h_mid.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_mid.now.val := by
    by_cases hw : (h_sn.ident4_wake != 0#u64) = true
    · simp only [hw, ↓reduceIte]
      by_cases h1 : h_sn.ident4_wake <= now1
      · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_sn hinv_sn hsn_now_le
        let hz := { hy with ident4_wake := 0#u64 }
        have hinvz : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hz } q :=
          { hinvy with pmax := hinvy.pmax.frame rfl rfl rfl
                       routeCache := ⟨hinvy.routeCache.last4_empty, hinvy.routeCache.last6_valid⟩
                       ident4Deadline := Nat.zero_le _ }
        exact ⟨hz, by simp only [h1, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvz,
          by change hy.icmp = _; rw [hyeq]; exact hsn_icmp,
          by change hy.pmtu6 = _ ∧ IpLayerPmtu.owedCount hy = _ ∧ hy.payload_max = _ ∧ hy.config = _; rw [hyeq]; exact hsn_pmtu,
          by change redirOf hy = _; rw [hyeq]; exact hsn_red, hle', le_trans hsn_now_ge hge'⟩
      · by_cases h2 : h_sn.ident4_wake <= h_sn.now
        · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_sn hinv_sn hsn_now_le
          let hz := { hy with ident4_wake := 0#u64 }
          have hinvz : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hz } q :=
            { hinvy with pmax := hinvy.pmax.frame rfl rfl rfl
                         routeCache := ⟨hinvy.routeCache.last4_empty, hinvy.routeCache.last6_valid⟩
                         ident4Deadline := Nat.zero_le _ }
          exact ⟨hz, by simp only [h1, h2, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvz,
            by change hy.icmp = _; rw [hyeq]; exact hsn_icmp,
            by change hy.pmtu6 = _ ∧ IpLayerPmtu.owedCount hy = _ ∧ hy.payload_max = _ ∧ hy.config = _; rw [hyeq]; exact hsn_pmtu,
            by change redirOf hy = _; rw [hyeq]; exact hsn_red, hle', le_trans hsn_now_ge hge'⟩
        · exact ⟨h_sn, by simp only [h1, h2, ↓reduceIte], hinv_sn, hsn_icmp, hsn_pmtu, hsn_red, hsn_now_le, hsn_now_ge⟩
    · exact ⟨h_sn, by simp only [hw, Bool.false_eq_true, ↓reduceIte], hinv_sn, hsn_icmp, hsn_pmtu, hsn_red, hsn_now_le, hsn_now_ge⟩
  obtain ⟨h_id, hid_ok, hinv_id, hid_icmp, hid_pmtu, hid_red, hid_now_le, hid_now_ge⟩ :
      ∃ h_id, Host.path_mtu_clock mem h_mid now1 = ok h_id ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_id } q ∧
        h_id.icmp = s.host.icmp ∧
        (h_id.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_id = IpLayerPmtu.owedCount s.host ∧
         h_id.payload_max = s.host.payload_max ∧ h_id.config = s.host.config) ∧
        redirOf h_id = redirOf s.host ∧
        h_id.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_id.now.val := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    by_cases hp : (h_mid.has_pmtu4 || h_mid.has_pmtu6) = true
    · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_mid hinv_mid hmid_now_le
      exact ⟨hy, by simp only [hp, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvy, by rw [hyeq]; exact hmid_icmp,
        by rw [hyeq]; exact hmid_pmtu, by rw [hyeq]; exact hmid_red, hle', le_trans hmid_now_ge hge'⟩
    · exact ⟨h_mid, by simp only [hp, Bool.false_eq_true, ↓reduceIte], hinv_mid, hmid_icmp, hmid_pmtu, hmid_red, hmid_now_le, hmid_now_ge⟩
  -- Step 4: `Host.settle_owed` leaves `0 < h2.icmp.len.val` because `LeftOwed mem s.host now1`!
  have hmax_eq : max now1.val h_id.now.val = max now1.val s.host.now.val := by omega
  have hfits_id : LeftOwed mem h_id now1 := by
    obtain ⟨entries, active, o, i, he, ha, hff, hpos⟩ := hfits
    refine ⟨entries, active, o, i, by rw [hid_pmtu.1]; exact he, by rw [hid_pmtu.2.1]; exact ha, ?_, hpos⟩
    have hmax_u : core.cmp.impls.OrdU64.max now1 h_id.now = core.cmp.impls.OrdU64.max now1 s.host.now :=
      UScalar.eq_of_val_eq (by unfold core.cmp.impls.OrdU64.max; split_ifs <;> scalar_tac)
    rw [hid_icmp, hid_pmtu.2.2.1, hid_pmtu.2.2.2, hmax_u]; exact hff
  have hicmp_ne0 : (h_id.icmp.len != 0#usize) = true := by
    obtain ⟨entries, active, o, i, he, ha, hff, hpos⟩ := hfits_id
    by_contra h0
    have hl0 : h_id.icmp.len = 0#usize := by by_contra hne; exact h0 (bne_iff_ne.mpr hne)
    have hq0 : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hinv_id.owed.frames_len, hl0]; rfl)
    obtain ⟨st⟩ := settle_owed_evolved hinv_id now1 (max now1.val h_id.now.val)
    obtain ⟨e', a', o', he', ha', hff'⟩ := st.ring_eq
    have heq1 := Result.ok_injective (he'.symm.trans he); subst heq1
    have heq2 := Result.ok_injective (ha'.symm.trans ha); subst heq2
    have hreq : st.ring = i := congrArg Prod.snd (Result.ok_injective (hff'.symm.trans hff))
    have hdrops_nil : st.drops = [] := by
      have h1 := st.owedEq; rw [hq0] at h1; exact (List.append_eq_nil_iff.mp h1.symm).1
    have hnd := (st.none_dropped hdrops_nil).2
    rw [hreq] at hnd; rw [hnd, hl0] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨st⟩ := settle_owed_evolved hinv_id now1 (max now1.val h_id.now.val)
  let h2 := { h_id with icmp := st.ring, now := st.clock }
  have h2_pos : 0 < h2.icmp.len.val := by
    obtain ⟨entries, active, o, i, he, ha, hff, hpos⟩ := hfits_id
    obtain ⟨e', a', o', he', ha', hff'⟩ := st.ring_eq
    have heq1 := Result.ok_injective (he'.symm.trans he); subst heq1
    have heq2 := Result.ok_injective (ha'.symm.trans ha); subst heq2
    have hreq : st.ring = i := congrArg Prod.snd (Result.ok_injective (hff'.symm.trans hff))
    change 0 < st.ring.len.val; rw [hreq]; exact hpos
  have h2_now_le : h2.now.val ≤ max now1.val s.host.now.val := by
    change st.clock.val ≤ _
    by_cases hd : st.drops = []
    · rw [(st.none_dropped hd).1]; exact hid_now_le
    · have hsn := st.now_eq hd
      change st.clock.val = max (min now1.val (U64.max - 1)) h_id.now.val at hsn
      rw [hsn, show min now1.val (U64.max - 1) = now1.val by omega]; omega
  -- Step 5: `Ip.expire` (if `s.reasm.earliest != U64.MAX` and due) preserves `0 < self1.host.icmp.len.val`!
  obtain ⟨self1, q_e, hexp_ok, hinv_e, he_pos, he_def, he_ret, he_now_le⟩ :
      ∃ self1 q_e,
        (if s.reasm.earliest != core.num.U64.MAX then do
          let eff ← if now1 > h2.now then ok now1 else ok h2.now
          let i20 ← reasm.Reassembly.wake mem s.reasm
          if i20 <= eff then Ip.expire mem { s with host := h2 } eff else ok { s with host := h2 }
        else ok { s with host := h2 }) = ok self1 ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 self1 q_e ∧
        0 < self1.host.icmp.len.val ∧
        self1.deferred_at = s.deferred_at ∧ self1.retry = s.retry ∧
        self1.host.now.val ≤ max now1.val s.host.now.val := by
    by_cases hearl : (s.reasm.earliest != core.num.U64.MAX) = true
    · simp only [hearl, ↓reduceIte]
      let eff : U64 := if now1 > h2.now then now1 else h2.now
      have heff_ok : (if now1 > h2.now then ok now1 else ok h2.now) = ok eff := by dsimp only [eff]; split_ifs <;> rfl
      have heff_ge : h2.now.val ≤ eff.val := by dsimp only [eff]; split_ifs with hgt <;> scalar_tac
      have heff_le : eff.val ≤ max now1.val s.host.now.val := by dsimp only [eff]; split_ifs <;> omega
      have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
      have hwake_ok : reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest := by unfold reasm.Reassembly.wake; rfl
      rw [heff_ok, bind_ok, hwake_ok, bind_ok]
      by_cases hdue : s.reasm.earliest <= eff
      · simp only [hdue, ↓reduceIte]
        have hns2 : r4 = [] ∨ NoStaleRoute4 (redirOf h2) st.state.paths := by rw [st.stateEq]; change r4 = [] ∨ NoStaleRoute4 (redirOf h_id) q.paths; rw [hid_red]; exact hns
        have hinv6_2 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.state.reasm := by rw [st.stateEq]; exact hinv6
        have hunf_2 : ∀ e ∈ st.state.reasm, ¬ ∃ n z, Finished e.2 n z := by rw [st.stateEq]; exact hunf
        obtain ⟨self1, q_e, hloop, hinv_e, hicmp_e, hdef_e, hret_e, hnow_e⟩ :=
          ip_expire_loop_evolved (plain4 := plain4) hmtu0 htie eff s.reasm.count.val { s with host := h2 } st.state 0#usize
            (by simp) (Nat.zero_le _) st.inv hinv6_2 hunf_2 hns2 heff_ge heff_lt
        refine ⟨self1, q_e, ?_, hinv_e, lt_of_lt_of_le h2_pos hicmp_e, hdef_e, hret_e, le_trans hnow_e heff_le⟩
        unfold Ip.expire; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, hloop, bind_ok]; rfl
      · exact ⟨{ s with host := h2 }, st.state, by simp only [hdue, ↓reduceIte], st.inv, h2_pos, rfl, rfl, h2_now_le⟩
    · exact ⟨{ s with host := h2 }, st.state, by simp only [hearl, Bool.false_eq_true, ↓reduceIte], st.inv, h2_pos, rfl, rfl, h2_now_le⟩
  -- Step 6: `icmp.Icmp.front` returns `some unit`!
  obtain ⟨o_fr, hfr_ok, _, hfr_cons⟩ := front_spec mem self1.host.icmp q_e.owed hinv_e.owed
  have hqe_ne : q_e.owed ≠ [] := fun hn => by
    have := hinv_e.owed.frames_len; rw [hn, List.length_nil] at this; omega
  obtain ⟨f0, frest, hqe_eq⟩ := List.exists_cons_of_ne_nil hqe_ne
  obtain ⟨unit, hofr_eq, _, _, _, _, _, _⟩ := hfr_cons f0 frest hqe_eq
  have hfront_ok : icmp.Icmp.front mem self1.host.icmp = ok (some unit) := by rw [hfr_ok, hofr_eq]
  have hprep_tail :
      (IpTakesOw R MB).LayerInst.prepare s now =
      (match self1.retry with
       | none =>
         if self1.deferred_at = core.cmp.impls.OrdU64.max now1 self1.host.now then ok (none, self1)
         else ok (some unit, self1)
       | some p5 => do
         let b3 ← icmp.same_hop p5.1 unit.requested.next_hop
         if b3 then
           match p5.2 with
           | .At at_ =>
             if core.cmp.impls.OrdU64.max now1 self1.host.now >= at_ then do
               let self2 ← (IpTakesOw R MB).LayerInst.unblocked self1; ok (some unit, self2)
             else ok (none, self1)
           | .OnLowerProgress => ok (none, self1)
         else do
           let self2 ← (IpTakesOw R MB).LayerInst.unblocked self1; ok (some unit, self2)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok]
    have hbind_ok : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
        x = ok a → f a = r → (do let y ← x; f y) = r := fun hx hf => by rw [hx, bind_ok, hf]
    refine hbind_ok hww ?_
    simp only [lift, bind_ok]
    refine hbind_ok hsn_ok ?_
    refine hbind_ok hmid_ok ?_
    refine hbind_ok hid_ok ?_
    have hst_run : (if (h_id.icmp.len != 0#usize) = true then Host.settle_owed mem h_id now1 else ok h_id) = ok h2 := by
      simp only [hicmp_ne0, ↓reduceIte]; exact st.run
    refine hbind_ok hst_run ?_
    refine hbind_ok hexp_ok ?_
    refine hbind_ok hfront_ok ?_
    rfl
  cases hr : self1.retry with
  | none =>
    by_cases hd : self1.deferred_at = core.cmp.impls.OrdU64.max now1 self1.host.now
    · refine ⟨none, self1, by rw [hprep_tail, hr]; simp [hd], fun hmax _ => ?_⟩
      exfalso; rw [he_def, hmax] at hd
      have hval := congrArg UScalar.val hd
      simp only [hmax64, core.cmp.impls.OrdU64.max] at hval
      have := hinv.nowBelowMax; split_ifs at hval <;> omega
    · exact ⟨some unit, self1, by rw [hprep_tail, hr]; simp [hd], fun _ _ => rfl⟩
  | some p5 =>
    obtain ⟨b3, hb3⟩ : ∃ b3, icmp.same_hop p5.1 unit.requested.next_hop = ok b3 := by
      cases p5.1 <;> cases unit.requested.next_hop <;> simp [icmp.same_hop, lift, bind_ok]
    cases b3 with
    | false =>
      exact ⟨some unit, { self1 with deferred_at := core.num.U64.MAX, retry := none },
        by rw [hprep_tail, hr]; dsimp only; rw [hb3, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, IpEffect.ip_unblocked_effect, bind_ok],
        fun _ hnone => by rw [he_ret, hnone] at hr; cases hr⟩
    | true =>
      cases hp2 : p5.2 with
      | OnLowerProgress =>
        exact ⟨none, self1, by rw [hprep_tail, hr]; dsimp only; rw [hb3, bind_ok, hp2]; simp only [↓reduceIte],
          fun _ hnone => by rw [he_ret, hnone] at hr; cases hr⟩
      | At at_ =>
        by_cases hge : core.cmp.impls.OrdU64.max now1 self1.host.now >= at_
        · exact ⟨some unit, { self1 with deferred_at := core.num.U64.MAX, retry := none },
            by rw [hprep_tail, hr]; dsimp only; rw [hb3, bind_ok, hp2]; simp only [↓reduceIte, hge, IpEffect.ip_unblocked_effect, bind_ok],
            fun _ hnone => by rw [he_ret, hnone] at hr; cases hr⟩
        · exact ⟨none, self1,
            by rw [hprep_tail, hr]; dsimp only; rw [hb3, bind_ok, hp2]; simp only [↓reduceIte, hge],
            fun _ hnone => by rw [he_ret, hnone] at hr; cases hr⟩

/-- An owed message that fits (`LeftOwed`) in `IpEvolvedInv` guarantees
`OwesPrepare ∨ HeldBack` directly via native `Ip.prepare` / `Ip.unblocked`. -/
theorem ip_owes_of_fits_evolved
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (htie : Routes4NoBcastTie e4 r4)
    (now : U64)
    (hfits : LeftOwed (StackEffect.Tx.ipMem R MB) s.host (callNow now))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    Machines.Calls.OwesPrepare (IpTakesOw R MB) s now ∨
    Machines.Calls.HeldBack (IpTakesOw R MB) s now := by
  obtain ⟨o, s1, hprep, _⟩ := ip_prepare_from_leftOwed_evolved (plain4 := plain4) hinv hinv6 hunf hmtu0 hns htie now hfits
  cases o with
  | some hd => exact Or.inl ⟨hd, s1, hprep⟩
  | none =>
    right
    refine ⟨{ s with deferred_at := core.num.U64.MAX, retry := none }, IpEffect.ip_unblocked_effect (StackEffect.Tx.ipMem R MB) s, ?_⟩
    obtain ⟨o2, s2, hprep2, hsome2⟩ := ip_prepare_from_leftOwed_evolved (plain4 := plain4)
      (hinv.with_retry core.num.U64.MAX none) hinv6 hunf hmtu0 hns htie now hfits
    cases o2 with
    | none => exact absurd (hsome2 rfl rfl) (by decide)
    | some hd2 => exact ⟨hd2, s2, hprep2⟩

/-- What is owed after `Host.set_now` moved the clock forward was owed before. -/
theorem leftOwed_of_set_now
    {h0 h1 : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {now1 : U64}
    (hset : Host.set_now (StackEffect.Tx.ipMem R MB) h0 now1 = ok h1)
    (hlt : now1.val < U64.max)
    (hlo : LeftOwed (StackEffect.Tx.ipMem R MB) h1 now1) :
    LeftOwed (StackEffect.Tx.ipMem R MB) h0 now1 := by
  have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
  unfold Host.set_now at hset
  rw [call_time_eq, bind_ok, hct] at hset
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if now1 > h0.now then (ok now1 : Result U64) else ok h0.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv := IpLayerHost.later_clock_val pick
  rw [pick, bind_ok] at hset
  have hfields : h1.pmtu6 = h0.pmtu6 ∧ h1.path_mtu_entries = h0.path_mtu_entries ∧ h1.has_pmtu6 = h0.has_pmtu6 ∧
      h1.icmp = h0.icmp ∧ h1.payload_max = h0.payload_max ∧ h1.config = h0.config ∧ h1.now = moved := by
    split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨e, act, o, ic, h1e, h2e, h3e, h4e⟩ := hlo
  have hmax_eq : core.cmp.impls.OrdU64.max now1 h1.now = core.cmp.impls.OrdU64.max now1 h0.now := by
    apply UScalar.eq_of_val_eq; rw [hfields.2.2.2.2.2.2]; unfold core.cmp.impls.OrdU64.max
    split_ifs with hlt1 hlt2 <;> scalar_tac
  refine ⟨e, act, o, ic, by rw [← hfields.1]; exact h1e, ?_, ?_, h4e⟩
  · have : IpLayerPmtu.owedCount h1 = IpLayerPmtu.owedCount h0 := by
      unfold IpLayerPmtu.owedCount; rw [hfields.2.1, hfields.2.2.1]
    rw [← this]; exact h2e
  · rw [← hfields.2.2.2.1, ← hfields.2.2.2.2.1, ← hfields.2.2.2.2.2.1, ← hmax_eq]; exact h3e

/-- The host at which `v4::arrive` starts: when there are IPv4 routes, `Host.set_now`
has moved the clock to the later of itself and the call's time first. -/
theorem ipEvolved_v4_entered
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {t : Nat} (ht : t = max (callNow now).val s.host.now.val) :
    ∃ h0,
      (if s.host.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) s.host (callNow now) else ok s.host) = ok h0 ∧
      IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := h0 } st.q ∧
      t = max (callNow now).val h0.now.val ∧
      (LeftOwed (StackEffect.Tx.ipMem R MB) h0 (callNow now) → LeftOwed (StackEffect.Tx.ipMem R MB) s.host (callNow now)) ∧
      h0.redirect4_set = s.host.redirect4_set ∧ redirOf h0 = redirOf s.host ∧
      (h0.now = s.host.now ∨ h0.now.val = t) := by
  have hr4_len : r4.length = s.host.routes4_len.val := by
    rw [← atSt.inv.routes4Take]; unfold liveRoutes4
    rw [List.length_take, s.host.routes4.property]; exact Nat.min_eq_left atSt.inv.routes4Len
  by_cases hr4 : r4 = []
  · have hr4z : (s.host.routes4_len != 0#usize) = false := by
      have hv : s.host.routes4_len.val = 0 := by rw [← hr4_len, hr4]; rfl
      have : s.host.routes4_len = 0#usize := UScalar.eq_of_val_eq hv; simp [this]
    exact ⟨s.host, by simp [hr4z], atSt.inv, ht, id, rfl, rfl, Or.inl rfl⟩
  · have hr4nz : (s.host.routes4_len != 0#usize) = true := by
      have hpos : 0 < r4.length := List.length_pos_iff.mpr hr4
      have hne : s.host.routes4_len ≠ 0#usize := fun hz => by rw [hz] at hr4_len; change r4.length = 0 at hr4_len; omega
      simpa using hne
    have hcn_lt : (callNow now).val < U64.max := by rw [callNow_val]; have := atSt.inv.nowBelowMax; omega
    have hcn_id : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
    obtain ⟨h0, hset_ok, h0_now, _, _, hinv0⟩ := atSt.inv.with_set_now_later (callNow now)
    have h0_val : h0.now.val = t := by
      rw [h0_now, hcn_id, ht]
    have hred : h0.redirect4_set = s.host.redirect4_set ∧ redirOf h0 = redirOf s.host := by
      have hset := hset_ok
      unfold Host.set_now at hset; rw [call_time_eq, bind_ok] at hset
      split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl⟩)
    exact ⟨h0, by simp only [hr4nz, ↓reduceIte]; exact hset_ok, hinv0, by rw [h0_val, ht]; omega,
      fun hlo => leftOwed_of_set_now hset_ok hcn_lt hlo, hred.1, hred.2, Or.inr h0_val⟩

end EvolvedOwes

#print axioms ip_owes_of_fits_evolved
#print axioms leftOwed_of_set_now
#print axioms ipEvolved_v4_entered

end StackGlue.Poll
