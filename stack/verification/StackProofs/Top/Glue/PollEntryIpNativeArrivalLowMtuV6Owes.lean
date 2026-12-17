import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6ExpireExec

/-! Low-MTU (`c.mtu.val < 1280`) `LeftOwed → OwesPrepare ∨ HeldBack` directly on
`IpNativeEvolvedInv`, requiring only `r4 = [] ∧ r6 = [] ∨ s.host.now.val ≤ (callNow now).val`. -/


open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Owes

variable {R MB : Usize}

private theorem ip_prepare_from_leftOwed_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280)
    (now : U64) (hmono : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val)
    (hfits : LeftOwed (ipMem R MB) s.host (callNow now))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ o s1,
      (ipTakes R MB).LayerInst.prepare s now = ok (o, s1) ∧
      (s.deferred_at = core.num.U64.MAX → s.retry = none → o.isSome = true) := by
  let mem := ipMem R MB
  let now1 : U64 := callNow now
  have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
  have hnow1_lt : now1.val < U64.max := by dsimp only [now1]; rw [callNow_val]; omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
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
        by_cases hlt' : eff < i1
        · obtain ⟨e1, he1, _⟩ := ok_of_spec (UScalar.add_spec (x := eff) (y := 1#u64) (by
            have h1 : eff.val < i1.val := by scalar_tac
            have h2 : i1.val = core.num.U64.MAX.val - 1 := by simpa [show (1#u64 : U64).val = 1 from rfl] using hi1v
            have h3 : core.num.U64.MAX.val = U64.max := hmax64
            scalar_tac))
          exact ⟨e1, by simp only [hlt', ↓reduceIte, he1]⟩
        · exact ⟨i1, by simp only [hlt', ↓reduceIte]⟩
      · simp only [hw0, ↓reduceIte]; split_ifs <;> exact ⟨_, rfl⟩
    · exact ⟨s.host.want_wake, by simp [hne]⟩
  let h0 : IpHostLowV6 R MB := { s.host with want_wake := ww }
  have hinv0 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h0 } q := hinv.with_want_wake ww
  obtain ⟨h_sn, hsn_ok, hinv_sn, hsn_icmp, hsn_pmtu, hsn_now_le, hsn_now_ge⟩ :
      ∃ h_sn, (if (s.host.routes4_len ||| s.host.routes6_len) != 0#usize then Host.set_now mem h0 now1 else ok h0) = ok h_sn ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_sn } q ∧
        h_sn.icmp = s.host.icmp ∧
        (h_sn.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_sn = IpLayerPmtu.owedCount s.host ∧
         h_sn.payload_max = s.host.payload_max ∧ h_sn.config = s.host.config) ∧
        h_sn.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_sn.now.val := by
    by_cases hrz : ((s.host.routes4_len ||| s.host.routes6_len) != 0#usize) = true
    · have hle : s.host.now.val ≤ now1.val := by
        rcases hmono with ⟨hr4, hr6⟩ | hle
        · exfalso
          have hz := hinv.routes_or_eq_zero_iff.mpr ⟨hr4, hr6⟩
          simp [hz] at hrz
        · exact hle
      have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
      obtain ⟨h_sn, hset, hnow_sn, _, _, hinv_sn⟩ := hinv0.with_set_now now1 (by rw [hct]; exact hle)
      have hfields : h_sn.icmp = h0.icmp ∧ h_sn.pmtu6 = h0.pmtu6 ∧ IpLayerPmtu.owedCount h_sn = IpLayerPmtu.owedCount h0 ∧
          h_sn.payload_max = h0.payload_max ∧ h_sn.config = h0.config := by
        unfold Host.set_now at hset; rw [call_time_eq, bind_ok] at hset
        split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      refine ⟨h_sn, by simp only [hrz, ↓reduceIte]; exact hset, hinv_sn, hfields.1,
        ⟨hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2⟩,
        by rw [hnow_sn, hct]; exact le_max_left _ _, by rw [hnow_sn, hct]; exact hle⟩
    · exact ⟨h0, by simp only [hrz, Bool.false_eq_true, ↓reduceIte], hinv0, rfl, ⟨rfl, rfl, rfl, rfl⟩, le_max_right _ _, le_refl _⟩
  have htick_step : ∀ (hx : IpHostLowV6 R MB),
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } q →
      hx.now.val ≤ max now1.val s.host.now.val →
      ∃ hy, Host.tick mem hx now1 = ok (hy.now, hy) ∧ hy = { hx with now := hy.now } ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hy } q ∧
        hx.now.val ≤ hy.now.val ∧ hy.now.val ≤ max now1.val s.host.now.val := by
    intro hx hinvx hle
    obtain ⟨eff, hy, htp⟩ := host_tick_val mem hx now1
    have hnb : hx.now.val < U64.max := hinvx.nowBelowMax
    have heff_val : eff.val = max now1.val hx.now.val := by
      rw [htp.eff_val, show min now1.val (U64.max - 1) = now1.val by omega, Nat.max_comm]
    have hge : hx.now.val ≤ eff.val := by omega
    have hhy := htp.host_eq; subst hhy
    exact ⟨{ hx with now := eff }, htp.run, rfl, hinvx.with_now hge (by omega), hge, by change eff.val ≤ _; omega⟩
  obtain ⟨h_mid, hmid_ok, hinv_mid, hmid_icmp, hmid_pmtu, hmid_now_le, hmid_now_ge⟩ :
      ∃ h_mid : IpHostLowV6 R MB,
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
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_mid } q ∧
        h_mid.icmp = s.host.icmp ∧
        (h_mid.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_mid = IpLayerPmtu.owedCount s.host ∧
         h_mid.payload_max = s.host.payload_max ∧ h_mid.config = s.host.config) ∧
        h_mid.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_mid.now.val := by
    by_cases hw : (h_sn.ident4_wake != 0#u64) = true
    · simp only [hw, ↓reduceIte]
      by_cases h1 : h_sn.ident4_wake <= now1
      · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_sn hinv_sn hsn_now_le
        let hz := { hy with ident4_wake := 0#u64 }
        have hinvz : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hz } q :=
          { hinvy with pmax := hinvy.pmax.frame rfl rfl rfl
                       routeCache := ⟨hinvy.routeCache.last4_empty, hinvy.routeCache.last6_valid⟩
                       ident4Deadline := Nat.zero_le _ }
        exact ⟨hz, by simp only [h1, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvz,
          by change hy.icmp = _; rw [hyeq]; exact hsn_icmp,
          by change hy.pmtu6 = _ ∧ IpLayerPmtu.owedCount hy = _ ∧ hy.payload_max = _ ∧ hy.config = _; rw [hyeq]; exact hsn_pmtu,
          hle', le_trans hsn_now_ge hge'⟩
      · by_cases h2 : h_sn.ident4_wake <= h_sn.now
        · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_sn hinv_sn hsn_now_le
          let hz := { hy with ident4_wake := 0#u64 }
          have hinvz : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hz } q :=
            { hinvy with pmax := hinvy.pmax.frame rfl rfl rfl
                         routeCache := ⟨hinvy.routeCache.last4_empty, hinvy.routeCache.last6_valid⟩
                         ident4Deadline := Nat.zero_le _ }
          exact ⟨hz, by simp only [h1, h2, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvz,
            by change hy.icmp = _; rw [hyeq]; exact hsn_icmp,
            by change hy.pmtu6 = _ ∧ IpLayerPmtu.owedCount hy = _ ∧ hy.payload_max = _ ∧ hy.config = _; rw [hyeq]; exact hsn_pmtu,
            hle', le_trans hsn_now_ge hge'⟩
        · exact ⟨h_sn, by simp only [h1, h2, ↓reduceIte], hinv_sn, hsn_icmp, hsn_pmtu, hsn_now_le, hsn_now_ge⟩
    · exact ⟨h_sn, by simp only [hw, Bool.false_eq_true, ↓reduceIte], hinv_sn, hsn_icmp, hsn_pmtu, hsn_now_le, hsn_now_ge⟩
  obtain ⟨h_id, hid_ok, hinv_id, hid_icmp, hid_pmtu, hid_now_le, _⟩ :
      ∃ h_id, Host.path_mtu_clock mem h_mid now1 = ok h_id ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h_id } q ∧
        h_id.icmp = s.host.icmp ∧
        (h_id.pmtu6 = s.host.pmtu6 ∧ IpLayerPmtu.owedCount h_id = IpLayerPmtu.owedCount s.host ∧
         h_id.payload_max = s.host.payload_max ∧ h_id.config = s.host.config) ∧
        h_id.now.val ≤ max now1.val s.host.now.val ∧ s.host.now.val ≤ h_id.now.val := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    by_cases hp : (h_mid.has_pmtu4 || h_mid.has_pmtu6) = true
    · obtain ⟨hy, hty, hyeq, hinvy, hge', hle'⟩ := htick_step h_mid hinv_mid hmid_now_le
      exact ⟨hy, by simp only [hp, ↓reduceIte]; rw [hty, bind_ok]; rfl, hinvy,
        by rw [hyeq]; exact hmid_icmp, by rw [hyeq]; exact hmid_pmtu, hle', le_trans hmid_now_ge hge'⟩
    · exact ⟨h_mid, by simp only [hp, Bool.false_eq_true, ↓reduceIte], hinv_mid, hmid_icmp, hmid_pmtu, hmid_now_le, hmid_now_ge⟩
  have hfits_id : LeftOwed mem h_id now1 := by
    obtain ⟨entries, active, o, i, he, ha, hff, hpos⟩ := hfits
    refine ⟨entries, active, o, i, by rw [hid_pmtu.1]; exact he, by rw [hid_pmtu.2.1]; exact ha, ?_, hpos⟩
    have hmax_u : core.cmp.impls.OrdU64.max now1 h_id.now = core.cmp.impls.OrdU64.max now1 s.host.now :=
      UScalar.eq_of_val_eq (by unfold core.cmp.impls.OrdU64.max; split_ifs <;> scalar_tac)
    rw [hid_icmp, hid_pmtu.2.2.1, hid_pmtu.2.2.2, hmax_u]; exact hff
  obtain ⟨st⟩ := settle_owed_native_unaged hinv_id now1 (max now1.val h_id.now.val)
  have hicmp_ne0 : (h_id.icmp.len != 0#usize) = true := by
    obtain ⟨entries, active, o, i, he, ha, hff, hpos⟩ := hfits_id
    by_contra h0
    have hl0 : h_id.icmp.len = 0#usize := by by_contra hne; exact h0 (bne_iff_ne.mpr hne)
    have hq0 : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hinv_id.owed.frames_len, hl0]; rfl)
    obtain ⟨e', a', o', he', ha', hff'⟩ := st.ring_eq
    have heq1 := Result.ok_injective (he'.symm.trans he); subst heq1
    have heq2 := Result.ok_injective (ha'.symm.trans ha); subst heq2
    have hreq : st.ring = i := congrArg Prod.snd (Result.ok_injective (hff'.symm.trans hff))
    have hdrops_nil : st.drops = [] := by
      have h1 := st.owedEq; rw [hq0] at h1; exact (List.append_eq_nil_iff.mp h1.symm).1
    have hnd := (st.none_dropped hdrops_nil).2
    rw [hreq] at hnd; rw [hnd, hl0] at hpos; exact Nat.lt_irrefl 0 hpos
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
  obtain ⟨self1, q_e, hexp_ok, hinv_e, he_pos, he_def, he_ret, he_now_le⟩ :
      ∃ self1 q_e,
        (if s.reasm.earliest != core.num.U64.MAX then do
          let eff ← if now1 > h2.now then ok now1 else ok h2.now
          let i20 ← reasm.Reassembly.wake mem s.reasm
          if i20 <= eff then Ip.expire mem { s with host := h2 } eff else ok { s with host := h2 }
        else ok { s with host := h2 }) = ok self1 ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 self1 q_e ∧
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
        obtain ⟨self1, q_e, hloop, hinv_e, hicmp_e, hdef_e, hret_e, hnow_e⟩ :=
          ip_expire_loop_native_exec (plain4 := plain4) hlt eff s.reasm.count.val { s with host := h2 } st.state 0#usize
            (by simp) (Nat.zero_le _) st.inv heff_ge heff_lt
        refine ⟨self1, q_e, ?_, hinv_e, lt_of_lt_of_le h2_pos hicmp_e, hdef_e, hret_e, le_trans hnow_e heff_le⟩
        unfold Ip.expire; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, hloop, bind_ok]; rfl
      · exact ⟨{ s with host := h2 }, st.state, by simp only [hdue, ↓reduceIte], st.inv, h2_pos, rfl, rfl, h2_now_le⟩
    · exact ⟨{ s with host := h2 }, st.state, by simp only [hearl, Bool.false_eq_true, ↓reduceIte], st.inv, h2_pos, rfl, rfl, h2_now_le⟩
  obtain ⟨o_fr, hfr_ok, _, hfr_cons⟩ := front_spec mem self1.host.icmp q_e.owed hinv_e.owed
  have hqe_ne : q_e.owed ≠ [] := fun hn => by
    have := hinv_e.owed.frames_len; rw [hn, List.length_nil] at this; omega
  obtain ⟨f0, frest, hqe_eq⟩ := List.exists_cons_of_ne_nil hqe_ne
  obtain ⟨unit, hofr_eq, _, _, _, _, _, _⟩ := hfr_cons f0 frest hqe_eq
  have hfront_ok : icmp.Icmp.front mem self1.host.icmp = ok (some unit) := by rw [hfr_ok, hofr_eq]
  have hprep_tail :
      (ipTakes R MB).LayerInst.prepare s now =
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
               let self2 ← (ipTakes R MB).LayerInst.unblocked self1; ok (some unit, self2)
             else ok (none, self1)
           | .OnLowerProgress => ok (none, self1)
         else do
           let self2 ← (ipTakes R MB).LayerInst.unblocked self1; ok (some unit, self2)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok]
    refine v6_low_bind hww ?_; simp only [lift, bind_ok]
    refine v6_low_bind hsn_ok (v6_low_bind hmid_ok (v6_low_bind hid_ok ?_))
    have hst_run : (if (h_id.icmp.len != 0#usize) = true then Host.settle_owed mem h_id now1 else ok h_id) = ok h2 := by
      simp only [hicmp_ne0, ↓reduceIte]; exact st.run
    exact v6_low_bind hst_run (v6_low_bind hexp_ok (v6_low_bind hfront_ok rfl))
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
        · exact ⟨none, self1, by rw [hprep_tail, hr]; dsimp only; rw [hb3, bind_ok, hp2]; simp only [↓reduceIte, hge],
            fun _ hnone => by rw [he_ret, hnone] at hr; cases hr⟩

/-- An owed message that fits (`LeftOwed`) in `IpNativeEvolvedInv` with
`c.mtu.val < 1280` guarantees `OwesPrepare ∨ HeldBack` directly via native
`Ip.prepare` / `Ip.unblocked`, without requiring `s.host.now ≤ callNow now`
when routes are empty. -/
theorem ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280)
    (now : U64) (hmono : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val)
    (hfits : LeftOwed (ipMem R MB) s.host (callNow now))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    Machines.Calls.OwesPrepare (ipTakes R MB) s now ∨
    Machines.Calls.HeldBack (ipTakes R MB) s now := by
  obtain ⟨o, s1, hprep, _⟩ := ip_prepare_from_leftOwed_native (plain4 := plain4) hinv hlt now hmono hfits
  cases o with
  | some hd => exact Or.inl ⟨hd, s1, hprep⟩
  | none =>
    right
    refine ⟨{ s with deferred_at := core.num.U64.MAX, retry := none },
      IpEffect.ip_unblocked_effect (ipMem R MB) s, ?_⟩
    obtain ⟨o2, s2, hprep2, hsome2⟩ :=
      ip_prepare_from_leftOwed_native (plain4 := plain4) (hinv.with_retry core.num.U64.MAX none) hlt now hmono hfits
    cases o2 with
    | none => exact absurd (hsome2 rfl rfl) (by decide)
    | some hd2 => exact ⟨hd2, s2, hprep2⟩

end NativeArrivalLowMtuV6Owes

#print axioms settle_owed_native_unaged
#print axioms ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280

end StackGlue.Poll
