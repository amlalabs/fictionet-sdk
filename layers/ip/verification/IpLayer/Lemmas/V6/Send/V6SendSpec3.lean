import IcmpWrite
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # IPv6 ICMPv6 send, report, and Parameter Problem (`v6.send`, `v6.report`, `v6.parameter`)

This file: `HostSameCore`, `now_eq`, `hostSameCore_refl`, `hostSameCore_with_icmp`, `hostSameCore_redirOf`, `ipInv_of_hostSameCore`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- IPv6 ICMP leaves the shared host configuration and path state unchanged. -/
structure HostSameCore
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  config : h2.config = h1.config
  v4 : h2.v4 = h1.v4
  v4_len : h2.v4_len = h1.v4_len
  v6 : h2.v6 = h1.v6
  v6_len : h2.v6_len = h1.v6_len
  groups4 : h2.groups4 = h1.groups4
  groups4_len : h2.groups4_len = h1.groups4_len
  groups6 : h2.groups6 = h1.groups6
  groups6_len : h2.groups6_len = h1.groups6_len
  last4 : h2.last4 = h1.last4
  last6 : h2.last6 = h1.last6
  redirect4_set : h2.redirect4_set = h1.redirect4_set
  redirect4_src : h2.redirect4_src = h1.redirect4_src
  redirect4_dst : h2.redirect4_dst = h1.redirect4_dst
  redirect4_tos : h2.redirect4_tos = h1.redirect4_tos
  redirect4_gw : h2.redirect4_gw = h1.redirect4_gw
  pmtu4 : h2.pmtu4 = h1.pmtu4
  routes4_len : h2.routes4_len = h1.routes4_len
  routes6_len : h2.routes6_len = h1.routes6_len
  payload_max : h2.payload_max = h1.payload_max
  now : h2.now = h1.now
  limit4 : h2.limit4 = h1.limit4
  want_wake : h2.want_wake = h1.want_wake
  pmtu6 : h2.pmtu6 = h1.pmtu6
  link_mtu6_acquiring4 : (h2.link_mtu6 = h1.link_mtu6 ∧ h2.acquiring4 = h1.acquiring4)
  icmp_count : h2.icmp.count = h1.icmp.count

theorem HostSameCore.now_eq
    {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb}
    (preserved : HostSameCore before after) : after.now = before.now :=
  preserved.now

theorem hostSameCore_refl
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) : HostSameCore h h :=
  { config := rfl
    v4 := rfl
    v4_len := rfl
    v6 := rfl
    v6_len := rfl
    groups4 := rfl
    groups4_len := rfl
    groups6 := rfl
    groups6_len := rfl
    last4 := rfl
    last6 := rfl
    redirect4_set := rfl
    redirect4_src := rfl
    redirect4_dst := rfl
    redirect4_tos := rfl
    redirect4_gw := rfl
    pmtu4 := rfl
    routes4_len := rfl
    routes6_len := rfl
    payload_max := rfl
    now := rfl
    limit4 := rfl
    want_wake := rfl
    pmtu6 := rfl
    link_mtu6_acquiring4 := ⟨rfl, rfl⟩
    icmp_count := rfl }

theorem hostSameCore_with_icmp
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcnt : icmp'.count = h.icmp.count) :
    HostSameCore h { h with icmp := icmp' } :=
  { hostSameCore_refl h with icmp_count := hcnt }

theorem hostSameCore_with_limit
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (lim : icmp.Limit) :
    HostSameCore h { h with limit := lim } :=
  { hostSameCore_refl h with }

theorem hostSameCore_redirOf
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb} (hs : HostSameCore h1 h2) :
    redirOf h2 = redirOf h1 := by
  unfold redirOf
  rw [hs.redirect4_set, hs.redirect4_src, hs.redirect4_dst, hs.redirect4_tos, hs.redirect4_gw]

theorem ipInv_of_hostSameCore
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hcore : HostSameCore s.host h')
    (hq_reasm : q'.reasm = q.reasm) (hq_paths : q'.paths = q.paths)
    (hq_sent4 : q'.sent4 = q.sent4)
    (howes : Owes mem h'.icmp q'.owed)
    (hcnt : h'.icmp.count = s.host.icmp.count)
    (hsz : h'.icmp.size = s.host.icmp.size)
    (howedOk : ∀ f ∈ q'.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf h') f)
    (hlim : LimitInv h'.limit q'.errors6)
    (hlimNow : h'.limit.last.val ≤ h'.now.val)
    (hq_held : q'.held = q.held := by rfl)
    (hq_slots : q'.slots = q.slots := by rfl) (hq_ring : q'.ring = q.ring := by rfl)
    (hq_pmtu4 : q'.pmtu4 = q.pmtu4 := by rfl)
    (hq_acquiring4 : q'.acquiring4 = q.acquiring4 := by rfl)
    (hq_linkMtu6 : q'.linkMtu6 = q.linkMtu6 := by rfl) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' } q' := by
  have hredir := hostSameCore_redirOf hcore
  have hnow := hcore.now_eq
  obtain ⟨hlinkMtu, hacquiring4⟩ := hcore.link_mtu6_acquiring4
  exact
    { memLaws := hinv.memLaws
      cfgEq := hcore.config.trans hinv.cfgEq
      cfgOk := hinv.cfgOk
      pmax := by
        refine { payload4 := ?_, payload6 := ?_, mtu6_eq := ?_,
                 mtu6_floor := ?_, mtu6_le := ?_ }
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.payload4
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.payload6
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_eq
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_floor
        · simpa only [hcore.payload_max, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
            IpLayerPmtu.hostMtu6, hlinkMtu, hcore.config] using hinv.pmax.mtu6_le
      addr4 := by rw [hcore.v4, hcore.v4_len]; exact hinv.addr4
      addr6 := by rw [hcore.v6, hcore.v6_len]; exact hinv.addr6
      groups4 := by rw [hcore.groups4, hcore.groups4_len]; exact hinv.groups4
      groups6 := by rw [hcore.groups6, hcore.groups6_len]; exact hinv.groups6
      last4 := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4
      last4Redir := by rw [hcore.last4, hcore.redirect4_set]; exact hinv.last4Redir
      last6 := by rw [hcore.last6]; exact hinv.last6
      reasm := by rw [hq_reasm]; exact hinv.reasm
      reasmV4Ok := by rw [hq_reasm]; exact hinv.reasmV4Ok
      owed := howes
      icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
      icmpSize := by rw [hsz]; exact hinv.icmpSize
      owedOk := howedOk
      limit := hlim
      limit4 := by rw [hcore.limit4]; exact hinv.limit4
      limitNow := ⟨hlimNow, by rw [hnow]; exact hinv.limitNow.2⟩
      paths := by rw [hq_paths, hredir]; exact hinv.paths
      sent4Atomic := by rw [hq_sent4]; exact hinv.sent4Atomic
      heldNone := by rw [hq_held]; exact hinv.heldNone
      holdNone := hinv.holdNone
      frozen := hinv.frozen_of hq_slots hq_ring rfl hcnt rfl
      sound := fun k r hm => hinv.sound k r (by rw [← hq_reasm]; exact hm)
      v4Live := fun s0 d0 p0 i0 r hm => hinv.v4Live s0 d0 p0 i0 r (by rw [← hq_reasm]; exact hm)
      defaults := ⟨hinv.defaults.1, by rw [hcore.routes4_len]; exact hinv.defaults.2.1, by rw [hcore.routes6_len]; exact hinv.defaults.2.2⟩
      pmtu := by rw [hq_paths, hcore.pmtu6]; exact hinv.pmtu
      pmtu4 := by rw [hq_pmtu4, hcore.pmtu4]; exact hinv.pmtu4
      acquiring4 := by rw [hq_acquiring4, hacquiring4]; exact hinv.acquiring4 }

/-- `icmp.Limit.take` sets `last'` to either `now` or `lim.last`, so `last'.val ≤ max lim.last.val now.val`. -/
theorem limit_take_last_le (lim lim' : icmp.Limit) (now : U64) (b : Bool)
    (h : icmp.Limit.take lim now = ok (b, lim')) :
    lim'.last.val ≤ max lim.last.val now.val := by
  unfold icmp.Limit.take at h
  have hnt : ∃ nt, now / 100#u64 = ok nt := by
    have hs : now / 100#u64 ⦃ _ => True ⦄ := by step
    obtain ⟨nt, hnt, _⟩ := ok_of_spec hs; exact ⟨nt, hnt⟩
  have hlt : ∃ lt, lim.last / 100#u64 = ok lt := by
    have hs : lim.last / 100#u64 ⦃ _ => True ⦄ := by step
    obtain ⟨lt, hlt, _⟩ := ok_of_spec hs; exact ⟨lt, hlt⟩
  obtain ⟨nt, hnt⟩ := hnt; obtain ⟨lt, hlt⟩ := hlt
  rw [hnt, bind_ok, hlt, bind_ok] at h
  by_cases hgt : nt > lt
  · simp only [hgt, ↓reduceIte] at h
    cases hel : nt - lt with
    | ret el =>
      rw [hel, bind_ok] at h
      cases hrm : icmp.BURST - lim.tokens with
      | ret rm =>
        rw [hrm, bind_ok] at h
        by_cases hge : el >= rm
        · simp only [hge, ↓reduceIte, bind_ok] at h
          change (if icmp.BURST = 0#u64 then _ else _) = ok (b, lim') at h
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
          · cases hsub : icmp.BURST - 1#u64 with
            | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
            | vis _ _ => rw [hsub] at h; simp at h
            | div => rw [hsub] at h; simp at h
        · simp only [hge, ↓reduceIte] at h
          cases hsum : lim.tokens + el with
          | ret sm =>
            rw [hsum, bind_ok, bind_ok] at h
            change (if sm = 0#u64 then _ else _) = ok (b, lim') at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
            · cases hsub : sm - 1#u64 with
              | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_right _ _
              | vis _ _ => rw [hsub] at h; simp at h
              | div => rw [hsub] at h; simp at h
          | vis _ _ => rw [hsum] at h; simp at h
          | div => rw [hsum] at h; simp at h
      | vis _ _ => rw [hrm] at h; simp at h
      | div => rw [hrm] at h; simp at h
    | vis _ _ => rw [hel] at h; simp at h
    | div => rw [hel] at h; simp at h
  · simp only [hgt, ↓reduceIte, bind_ok] at h
    change (if lim.tokens = 0#u64 then _ else _) = ok (b, lim') at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_left _ _
    · cases hsub : lim.tokens - 1#u64 with
      | ret v => rw [hsub, bind_ok, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact le_max_left _ _
      | vis _ _ => rw [hsub] at h; simp at h
      | div => rw [hsub] at h; simp at h

private theorem le_usize_max_1280 : (1280 : Nat) ≤ Usize.max := by
  have h : (1280#usize : Usize).val ≤ Usize.max := by scalar_tac
  exact h

private theorem v6_icmp_write_ok_clean (msg : fictionet_proto_ip.icmp.Message) (s9 : Slice U8) (h8 : 8 ≤ s9.length)
    (hmsg : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr)) :
    ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
      s10.length = s9.length := by
  have hwt : ∀ (k c : U8), (8#usize : Usize).val = 4 + (IcmpWrite.fieldsOf msg).length →
      fictionet_proto_ip.icmp.kind_and_code msg = ok (.V6, k, c) →
      fictionet_proto_ip.icmp.check_sent_code .V6 k c = ok (.Ok ()) →
      fictionet_proto_ip.icmp.check_next_hop_mtu msg = ok (.Ok ()) →
      fictionet_proto_ip.icmp.sent_length msg = ok (.Ok 8#usize) →
      ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
        s10.length = s9.length := by
    intro k c hn hkc hsc hmtu hsl
    obtain ⟨⟨r, s10⟩, hw_tail, hpost⟩ := ok_of_spec (IcmpWrite.write_tail s9 k c 0#u16 msg 8#usize hn)
    have h8v : (8#usize : Usize).val = 8 := rfl
    have hok_r : r = .Ok 8#usize ∧ s10.length = s9.length := by
      cases r with
      | Err _ => exfalso; exact absurd hpost.2.1 (by omega)
      | Ok n => exact ⟨congrArg _ hpost.1, hpost.2.2.1⟩
    refine ⟨s10, ?_, hok_r.2⟩
    unfold fictionet_proto_ip.icmp.write
    rw [hkc, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V6 k c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu msg
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ =>
          let r2 ← fictionet_proto_ip.icmp.sent_length msg
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if s9.len < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s9)
            else do
              let out1 ← s9.update 0#usize k
              let out2 ← out1.update 1#usize c
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields msg out3
              ok (core.result.Result.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
            ok (r3, s9)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
          ok (r2, s9)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
        ok (r1, s9)) = ok (.Ok 8#usize, s10)
    rw [hsc, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hmtu, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hsl, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hw_tail, hok_r.1]
  rcases hmsg with ⟨e, rfl⟩ | ⟨code, hc, rfl⟩ | ⟨code, hc, rfl⟩ | ⟨code, ptr, hc, rfl⟩
  · refine hwt 129#u8 0#u8 (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 0#u8 = ok 0#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 1#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 6#u8 = ok 6#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 3#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 1#u8 = ok 1#u8 from rfl) (v6_if_t (by scalar_tac))
  · refine hwt 4#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact v6_step_bind (show ok 3#u8 = ok 3#u8 from rfl) (v6_if_t (by scalar_tac))

private theorem trafficClass6_of_v6TrafficClass_zero (b : Bytes) (htc : v6TrafficClass b = 0) :
    trafficClass6 b = 0 := by
  unfold trafficClass6
  unfold v6TrafficClass be16 at htc
  have hbe : beNat b 0 2 = byteAt b 0 * 256 + byteAt b 1 := by simp [beNat, List.range_succ]
  rw [hbe] at htc
  have h0 : byteAt b 0 < 256 := by unfold byteAt; cases b[0]? with | none => simp | some x => simpa using x.toNat_lt
  have h1 : byteAt b 1 < 256 := by unfold byteAt; cases b[1]? with | none => simp | some x => simpa using x.toNat_lt
  omega

private theorem setSlice3_drop48 (base d0 d1 d2 : List U8)
    (hlen : base.length = 48 + d0.length + d1.length + d2.length) :
    (((base.setSlice! 48 d0).setSlice! (48 + d0.length) d1).setSlice! (48 + d0.length + d1.length) d2).drop 48 =
      d0 ++ d1 ++ d2 := by
  let l1 := base.setSlice! 48 d0
  let l2 := l1.setSlice! (48 + d0.length) d1
  let l3 := l2.setSlice! (48 + d0.length + d1.length) d2
  have hl1 : l1.length = base.length := List.length_setSlice! base 48 d0
  have hl2 : l2.length = base.length := by simp [l2, hl1]
  have hl3 : l3.length = base.length := by simp [l3, hl2]
  apply List.ext_getElem
  · simp [l3, hl3, hlen]; omega
  · intro j hj1 hj2
    have hj_lt : j < d0.length + d1.length + d2.length := by simp [l3, hl3, hlen] at hj1; omega
    rw [List.getElem_drop]
    have hopt : l3[48 + j]? = (d0 ++ d1 ++ d2)[j]? := by
      by_cases c0 : j < d0.length
      · have h3 := List.setSlice!_getElem?_prefix l2 d2 (48 + d0.length + d1.length) (48 + j) (by omega)
        have h2 := List.setSlice!_getElem?_prefix l1 d1 (48 + d0.length) (48 + j) (by omega)
        have h1 := List.setSlice!_getElem?_middle base d0 48 (48 + j) ⟨by omega, by omega, by omega⟩
        change l3[48 + j]? = _
        rw [show l3[48 + j]? = l2[48 + j]? from h3, show l2[48 + j]? = l1[48 + j]? from h2,
          show l1[48 + j]? = d0[48 + j - 48]? from h1, Nat.add_sub_cancel_left,
          List.append_assoc, List.getElem?_append_left c0]
      · by_cases c1 : j < d0.length + d1.length
        · have h3 := List.setSlice!_getElem?_prefix l2 d2 (48 + d0.length + d1.length) (48 + j) (by omega)
          have h2 := List.setSlice!_getElem?_middle l1 d1 (48 + d0.length) (48 + j) ⟨by omega, by omega, by omega⟩
          change l3[48 + j]? = _
          rw [show l3[48 + j]? = l2[48 + j]? from h3, show l2[48 + j]? = d1[48 + j - (48 + d0.length)]? from h2,
            show 48 + j - (48 + d0.length) = j - d0.length by omega,
            List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        · have h3 := List.setSlice!_getElem?_middle l2 d2 (48 + d0.length + d1.length) (48 + j) ⟨by omega, by omega, by omega⟩
          change l3[48 + j]? = _
          rw [show l3[48 + j]? = d2[48 + j - (48 + d0.length + d1.length)]? from h3,
            show 48 + j - (48 + d0.length + d1.length) = j - (d0.length + d1.length) by omega,
            List.getElem?_append_right (by simp; omega), List.length_append]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj2] at hopt
    exact Option.some.inj hopt

/-- An IPv6 packet `out` from `from_` to `to_` carrying the ICMPv6 message `x`
after a 40-octet header, whose packet is `pk`. -/
structure Icmp6Built (hop_limit : U8) (to_ from_ : U128) (x : Icmp6Message) (pay : List U8)
    (out : Bytes) (pk : Ipv6Packet) : Prop where
  length_eq : out.length = 48 + pay.length
  length_le : out.length ≤ 1280
  version : v6Version out = 6
  source : v6Src out = from_.val
  destination : v6Dst out = to_.val
  traffic_class : trafficClass6 out = 0
  encodes : (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out)
  pk_traffic_class : pk.header.trafficClass = 0
  pk_flow_label : pk.header.flowLabel = 0
  pk_hop_limit : pk.header.hopLimit.toNat = hop_limit.val
  pk_source : pk.header.src = from_.bv
  pk_destination : pk.header.dst = to_.bv
  pk_exts : pk.exts = []
  pk_tail : pk.tail = .upper nhIcmpv6 40
  icmp_encodes : Icmp6Encodes from_.bv to_.bv x pk.body

/-- Pure wire-packet witness builder: given `hop_limit`, `from_`, `to_`, valid `msg`, and payload `pay`
of length `≤ 1232`, constructs concrete bytes `out` encoding the ICMPv6 packet over IPv6. -/
theorem v6_build_icmp6_witness (hop_limit : U8) (to_ from_ : U128)
    (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message) (pay : List U8)
    (hpay_le : pay.length ≤ 1232)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire pay)
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire pay)
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire pay)
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire pay)
      | _ => False) :
    ∃ (out : Bytes) (pk : Ipv6Packet), Icmp6Built hop_limit to_ from_ x pay out pk := by
  have h8_le : 8 + pay.length ≤ Usize.max := Nat.le_trans (by omega) le_usize_max_1280
  have h48_le : 48 + pay.length ≤ Usize.max := Nat.le_trans (by omega) le_usize_max_1280
  let s9 : Slice U8 := Slice.from (List.replicate 8 0#u8 ++ pay) (by simp only [List.length_append, List.length_replicate]; exact h8_le)
  have hs9_len : s9.length = 8 + pay.length := by simp [s9, Slice.length]; omega
  have hs9_drop8 : s9.val.drop 8 = pay := by simp [s9, Slice.from_val]
  have hmsg_valid : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr) := by
    cases msg with
    | V6EchoReply e => exact Or.inl ⟨e, rfl⟩
    | V6DestinationUnreachable code => exact Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩)
    | V6TimeExceeded code => exact Or.inr (Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩))
    | V6ParameterProblem code ptr => exact Or.inr (Or.inr (Or.inr ⟨code, ptr, hmsg_ok.1, rfl⟩))
    | _ => simp at hmsg_ok
  obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean msg s9 (by omega) hmsg_valid
  have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := msg } s9
  rw [hs10_ok, bind_ok] at hws
  obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
  change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
  rw [hseal_ok, bind_ok] at hws
  change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
  rw [WP.spec_ok] at hws
  obtain ⟨_, hs12_len, _, henc_i⟩ := hws
  have hs12_l : s12.val.length = 8 + pay.length := by simpa [Slice.length, hs9_len] using hs12_len
  let out5 : Slice U8 := Slice.from (List.replicate 40 0#u8 ++ s12.val)
    (by simp only [List.length_append, List.length_replicate, hs12_l]; omega)
  have hout5_len : out5.length = 48 + pay.length := by simp [out5, Slice.length, hs12_l]; omega
  have hout5_drop40 : out5.val.drop 40 = s12.val := by simp [out5, Slice.from_val]
  let outg : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
      hop_limit := hop_limit, source := from_, destination := to_ }
  obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
    ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
  dsimp only at hb6_t hout6_len; subst hb6_t
  have hhdr_gen : ∀ cfg6 : Ipv6Config,
      v6Version (wire out6.val) = 6 ∧ v6TrafficClass (wire out6.val) = 0 ∧
      v6Src (wire out6.val) = from_.val ∧ v6Dst (wire out6.val) = to_.val ∧
      (∃ pk, Ipv6Encodes cfg6 pk (wire out6.val) ∧
        pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
        pk.header.hopLimit.toNat = hop_limit.val ∧
        pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
        pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
        pk.body = wire s12.val) := by
    intro cfg6
    have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
    have hv := hw6.version_6; have htc := hw6.traffic_class_eq
    have hsrc_w := hw6.src_eq; have hdst_w := hw6.dst_eq; have henc_fn := hw6.encoded
    have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
    obtain ⟨pk, hpk⟩ :=
      henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
    have henc_pk := hpk.encodes; have hptc := hpk.traffic_class_eq; have hpfl := hpk.flow_label_eq
    have hphl := hpk.hop_limit_eq; have hpsrc := hpk.src_eq; have hpdst := hpk.dst_eq
    have hpexts := hpk.exts_eq; have hptail := hpk.tail_eq; have hpbody := hpk.body_eq
    refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
      BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
      BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
      hpexts, by rw [hicmp58] at hptail; exact hptail,
      by rw [hpbody]; change (wire out5.val).drop 40 = wire s12.val; rw [← wire_drop, hout5_drop40]⟩
  obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
  have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
    have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using (IpLayerWire.Ipv6HeaderWritten.of hspec6).next_header_eq
  have henc_all_cfg : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk (wire out6.val) := by
    intro cfg6
    obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
    have hwalk_eq : ipv6Walk cfg6 (wire out6.val) = ipv6Walk Ipv6Walk.C (wire out6.val) := by
      unfold ipv6Walk
      have hnot0 : v6NextHeader (wire out6.val) ≠ nhHopByHop := by rw [hnh58_f]; decide
      simp only [hnot0, false_and, and_false, ↓reduceIte]
      conv_lhs => rw [walkChain.eq_def]
      conv_rhs => rw [walkChain.eq_def]
      simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
    have hm1 := henc_c.2.2.1
    have hm2 := henc'.2.2.1
    unfold ipv6Meaning at hm1 hm2
    rw [hwalk_eq] at hm2
    have hmeq : ipv6Meaning cfg6 (wire out6.val) = ipv6Meaning Ipv6Walk.C (wire out6.val) := by
      unfold ipv6Meaning; rw [hwalk_eq]
    have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
    subst hpk_eq; exact henc'
  have hx_enc : Icmp6Encodes from_.bv to_.bv x (wire s12.val) := by
    have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire pay := by
      rw [← List.map_drop, hs9_drop8]; rfl
    have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
    have hbv32 : ∀ u : U32, BitVec.ofNat 32 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt u)])
    cases msg with
    | V6EchoReply e => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
    | V6DestinationUnreachable code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
    | V6TimeExceeded code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
    | V6ParameterProblem code ptr => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8, hbv32] using henc_i
    | _ => simp at hmsg_ok
  refine ⟨wire out6.val, pk,
    { length_eq := by rw [wire_length]; exact hout6_len.trans hout5_len
      length_le := by rw [wire_length]; show out6.length ≤ 1280; omega
      version := hv6_f
      source := hsrc_f
      destination := hdst_f
      traffic_class := trafficClass6_of_v6TrafficClass_zero _ htc_f
      encodes := henc_all_cfg
      pk_traffic_class := h1
      pk_flow_label := h2
      pk_hop_limit := h3
      pk_source := h4
      pk_destination := h5
      pk_exts := h6
      pk_tail := h7
      icmp_encodes := by rw [hbody]; exact hx_enc }⟩

/-- The IPv6 packet `pk` the frame `f` that `v6.send` owes encodes, by name. -/
structure V6SentPacket (c : Config) (to_ from_ : U128) (x : Icmp6Message) (f : StackBoundary.Frame)
    (pk : Ipv6Packet) : Prop where
  encodes : (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes)
  traffic_class_eq : pk.header.trafficClass = 0
  flow_label_eq : pk.header.flowLabel = 0
  hop_limit_eq : pk.header.hopLimit.toNat = c.hop_limit.val
  src_eq : pk.header.src = from_.bv
  dst_eq : pk.header.dst = to_.bv
  exts_eq : pk.exts = []
  tail_eq : pk.tail = .upper nhIcmpv6 40
  body_encodes : Icmp6Encodes from_.bv to_.bv x pk.body

/-- The frame `f` that `v6.send` owes for an ICMPv6 message `x` in the pieces `d0`, `d1`, `d2`,
by name. -/
structure V6SentFrame (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (to_ from_ : U128) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (room : Usize) (f : StackBoundary.Frame) : Prop where
  length_eq : f.bytes.length = 48 + d0.length + d1.length + d2.length
  length_le : f.bytes.length ≤ room.val + 48
  tos_eq : f.tos = 0
  src_eq : v6Src f.bytes = from_.val
  dst_eq : v6Dst f.bytes = to_.val
  traffic_class_eq : trafficClass6 f.bytes = 0
  owed_ok : OwedFrameOk c e4 e6 g4 g6 (redirOf host) f
  packet : ∃ pk, V6SentPacket c to_ from_ x f pk

/-- What `v6.send` gives for an ICMPv6 message `msg` in three pieces: the host
`h'` and the frame owed, if any. -/
structure V6SendPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (room : Usize)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (owe : Option StackBoundary.Frame) : Prop where
  send_ok : v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, d1, d2]) room = ok h'
  core : HostSameCore host h'
  limit : h'.limit = host.limit
  owes : Owes mem h'.icmp (q.owed ++ owe.toList)
  icmp_count : h'.icmp.count = host.icmp.count
  icmp_size : h'.icmp.size = host.icmp.size
  /-- Why nothing is owed, or what the owed frame is. The match does not
  generalize over the fields above. -/
  outcome : match (generalizing := false) owe with
      | none =>
          room.val < d0.length + d1.length + d2.length ∨
          hop6Of c.gateway6 e6 to_ = none ∨
          host.icmp.len.val = host.icmp.count.val
      | some f => V6SentFrame c e4 e6 g4 g6 host to_ from_ x d0 d1 d2 room f

/-- Full 3-piece specification of `v6.send` with universal MTU (`ConfigOk` + `e6 ≠ []`). -/
theorem v6_send_spec_3
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (he6_ne : e6 ≠ [])
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (room : Usize) (hroom : room.val + 48 ≤ c.mtu.val)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire (d0.val ++ d1.val ++ d2.val))
      | _ => False) :
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      V6SendPost mem c e4 e6 g4 g6 host q to_ from_ msg x d0 d1 d2 room h' owe := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨hmtu1280, _⟩ := hostOf_mtu6_ge_1280 hok he6_ne
  have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  have hmtu_usz : c.mtu.val ≤ Usize.max := by scalar_tac
  have hmtu_hi : c.mtu.val ≤ 65535 := (hostOf_mtu4_ge_576 hok).2
  let arr : Std.Array (Slice U8) 3#usize := Array.make 3#usize [d0, d1, d2]
  have hi0 : Array.index_usize arr 0#usize = ok d0 := rfl
  have hi1 : Array.index_usize arr 1#usize = ok d1 := rfl
  have hi2 : Array.index_usize arr 2#usize = ok d2 := rfl
  by_cases hg0 : Slice.len d0 > room
  · have hgt : room.val < d0.length := by scalar_tac
    refine ⟨host, none,
      { send_ok := ?_
        core := hostSameCore_refl host
        limit := rfl
        owes := by simpa using howes
        icmp_count := rfl
        icmp_size := rfl
        outcome := Or.inl (by omega) }⟩
    unfold v6.send; exact v6_step_bind hi0 (v6_if_t hg0)
  have hd0_le : d0.length ≤ room.val := by scalar_tac
  obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := Slice.len d0) (by scalar_tac))
  have hrem1_eq : rem1.val = room.val - d0.length := hrem1v.1
  by_cases hg1 : Slice.len d1 > rem1
  · have hgt : room.val - d0.length < d1.length := by rw [← hrem1_eq]; scalar_tac
    refine ⟨host, none,
      { send_ok := ?_
        core := hostSameCore_refl host
        limit := rfl
        owes := by simpa using howes
        icmp_count := rfl
        icmp_size := rfl
        outcome := Or.inl (by omega) }⟩
    unfold v6.send
    exact v6_step_bind hi0 (by
      rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (v6_if_t hg1)))
  have hd1_le : d1.length ≤ room.val - d0.length := by rw [← hrem1_eq]; scalar_tac
  obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len d1) (by scalar_tac))
  have hrem2_eq : rem2.val = room.val - d0.length - d1.length := by rw [hrem2v.1, hrem1_eq]; rfl
  by_cases hg2 : Slice.len d2 > rem2
  · have hgt : room.val - d0.length - d1.length < d2.length := by rw [← hrem2_eq]; scalar_tac
    refine ⟨host, none,
      { send_ok := ?_
        core := hostSameCore_refl host
        limit := rfl
        owes := by simpa using howes
        icmp_count := rfl
        icmp_size := rfl
        outcome := Or.inl (by omega) }⟩
    unfold v6.send
    exact v6_step_bind hi0 (by
      rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (by
        rw [v6_if_f hg1]; exact v6_step_bind hi2 (v6_step_bind hrem1 (v6_step_bind hrem2 (v6_if_t hg2))))))
  have hd2_le : d2.length ≤ room.val - d0.length - d1.length := by rw [← hrem2_eq]; scalar_tac
  have hsum_le : d0.length + d1.length + d2.length ≤ room.val := by omega
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (Usize.add_spec (x := 48#usize) (y := Slice.len d0)
    (Nat.le_trans (by change 48 + d0.length ≤ c.mtu.val; omega) hmtu_usz))
  have hat0_val : at0.val = 48 + d0.length := hat0v
  obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at0) (y := Slice.len d1)
    (Nat.le_trans (by change at0.val + d1.length ≤ c.mtu.val; omega) hmtu_usz))
  have hat1_val : at1.val = 48 + d0.length + d1.length := by rw [hat1v, hat0_val]; rfl
  obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (Usize.add_spec (x := at1) (y := Slice.len d2)
    (Nat.le_trans (by change at1.val + d2.length ≤ c.mtu.val; omega) hmtu_usz))
  have hlenU_val : lenU.val = 48 + d0.length + d1.length + d2.length := by rw [hlenUv, hat1_val]; rfl
  obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem host s6 hs6 hs6le hr6 to_)
  rw [hcfg, hs6eq] at hhop_eq
  cases hcase : hop6Of c.gateway6 e6 to_ with
  | none =>
    rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
    refine ⟨host, none,
      { send_ok := ?_
        core := hostSameCore_refl host
        limit := rfl
        owes := by simpa using howes
        icmp_count := rfl
        icmp_size := rfl
        outcome := Or.inr (Or.inl hcase) }⟩
    unfold v6.send
    exact v6_step_bind hi0 (by
      rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (by
        rw [v6_if_f hg1]; exact v6_step_bind hi2 (v6_step_bind hrem1 (v6_step_bind hrem2 (by
          rw [v6_if_f hg2]
          exact v6_step_bind h48_add (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hlenU (v6_step_bind hnh6 rfl))))))))))
  | some nh =>
    rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
    by_cases hfull : host.icmp.len.val = host.icmp.count.val
    · obtain ⟨sback, hslot, hsback⟩ := slot_full mem host.icmp q.owed howes hadd_cap hfull
      refine ⟨host, none,
        { send_ok := ?_
          core := hostSameCore_refl host
          limit := rfl
          owes := by simpa using howes
          icmp_count := rfl
          icmp_size := rfl
          outcome := Or.inr (Or.inr hfull) }⟩
      unfold v6.send
      exact v6_step_bind hi0 (by
        rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (by
          rw [v6_if_f hg1]; exact v6_step_bind hi2 (v6_step_bind hrem1 (v6_step_bind hrem2 (by
            rw [v6_if_f hg2]
            exact v6_step_bind h48_add (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hlenU (v6_step_bind hnh6
              (v6_step_bind hslot (by simp [hsback]))))))))))))
    · have hroom : host.icmp.len.val < host.icmp.count.val := by have := howes.len_le; omega
      obtain ⟨place, sback, hslotPost⟩ := slot_push mem hml host.icmp q.owed howes hadd_cap hroom
      have hslot := hslotPost.run; have hplen := hslotPost.slot_length
      have hback_all := hslotPost.write_back
      have hfit_sz : lenU.val ≤ host.icmp.size.val := by omega
      have hlen_le_pl : lenU.val ≤ place.length := by omega
      have hnot_gt : ¬ lenU > Slice.len place := by show ¬ place.length < lenU.val; omega
      obtain ⟨out, back0, h_out_mut_ok, h_out_mut⟩ :=
        range_to_index_mut_ok place { «end» := lenU } hlen_le_pl
      have hout_ok := h_out_mut_ok; have hout_v := h_out_mut.val_eq
      have hout_len := h_out_mut.length_eq; have hback0 := h_out_mut.back_eq
      dsimp only at hout_v hout_len
      obtain ⟨s3, back1, h_s3_mut_ok, h_s3_mut⟩ :=
        range_index_mut_ok out { start := 48#usize, «end» := at0 }
          (by show 48 ≤ at0.val; omega) (by show at0.val ≤ out.length; omega)
      have hs3_ok := h_s3_mut_ok; have hs3_v := h_s3_mut.val_eq
      have hs3_len := h_s3_mut.length_eq; have hback1 := h_s3_mut.back_eq
      dsimp only at hs3_v hs3_len
      obtain ⟨s4, hs4_ok, hs4_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 d0
          (by rw [hs3_len, hat0_val, show (48#usize : Usize).val = 48 from rfl]; omega))
      let out1 := back1 s4
      have hout1_len : out1.length = lenU.val := by
        have : out1.val.length = out.val.length := by simp [out1, hback1, List.length_setSlice!]
        simpa [Slice.length, hout_len] using this
      obtain ⟨s5, back2, h_s5_mut_ok, h_s5_mut⟩ :=
        range_index_mut_ok out1 { start := at0, «end» := at1 }
          (by show at0.val ≤ at1.val; omega) (by show at1.val ≤ out1.length; omega)
      have hs5_ok := h_s5_mut_ok; have hs5_v := h_s5_mut.val_eq
      have hs5_len := h_s5_mut.length_eq; have hback2 := h_s5_mut.back_eq
      dsimp only at hs5_v hs5_len
      obtain ⟨s6', hs6'_ok, hs6'_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 d1 (by rw [hs5_len, hat0_val, hat1_val]; omega))
      let out2 := back2 s6'
      have hout2_len : out2.length = lenU.val := by
        have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
        simpa [Slice.length, hout1_len] using this
      obtain ⟨s7, back3, h_s7_mut_ok, h_s7_mut⟩ :=
        range_from_index_mut_ok out2 { start := at1 }
          (by show at1.val ≤ out2.length; omega)
      have hs7_ok := h_s7_mut_ok; have hs7_v := h_s7_mut.val_eq
      have hs7_len := h_s7_mut.length_eq; have hback3 := h_s7_mut.back_eq
      dsimp only at hs7_v hs7_len
      obtain ⟨s8, hs8_ok, hs8_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 d2 (by rw [hs7_len, hout2_len, hlenU_val, hat1_val]; omega))
      let out3 := back3 s8
      have hout3_len : out3.length = lenU.val := by
        have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
        simpa [Slice.length, hout2_len] using this
      have hout3_drop48 : out3.val.drop 48 = d0.val ++ d1.val ++ d2.val := by
        have h1v : out1.val = out.val.setSlice! 48 d0.val := by
          simp [out1, hback1, hs4_v, show (48#usize : Usize).val = 48 from rfl]
        have h2v : out2.val = out1.val.setSlice! (48 + d0.val.length) d1.val := by
          have : at0.val = 48 + d0.val.length := hat0_val
          simp [out2, hback2, hs6'_v, this]
        have h3v : out3.val = out2.val.setSlice! (48 + d0.val.length + d1.val.length) d2.val := by
          have : at1.val = 48 + d0.val.length + d1.val.length := hat1_val
          simp [out3, hback3, hs8_v, this]
        rw [h3v, h2v, h1v]
        exact setSlice3_drop48 out.val d0.val d1.val d2.val (by show out.length = _; rw [hout_len, hlenU_val])
      -- Slice `out3[40..]` for `icmp.write` and `icmp.seal6`:
      obtain ⟨s9, back4, h_s9_mut_ok, h_s9_mut⟩ :=
        range_from_index_mut_ok out3 { start := v6.HEADER } (by
          rw [h40_hdr]; show 40 ≤ out3.length; omega)
      have hs9_ok := h_s9_mut_ok; have hs9_v := h_s9_mut.val_eq
      have hs9_len := h_s9_mut.length_eq; have hback4 := h_s9_mut.back_eq
      dsimp only at hs9_v hs9_len
      have hs9_len_eq : s9.length = 8 + d0.length + d1.length + d2.length := by
        rw [hs9_len, hout3_len, hlenU_val, h40_hdr, show (40#usize : Usize).val = 40 from rfl]; omega
      have hs9_drop8 : s9.val.drop 8 = d0.val ++ d1.val ++ d2.val := by
        rw [hs9_v, h40_hdr, show (40#usize : Usize).val = 40 from rfl, List.drop_drop, hout3_drop48]
      have hmsg_valid : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
          (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
          (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr) := by
        cases msg with
        | V6EchoReply e => exact Or.inl ⟨e, rfl⟩
        | V6DestinationUnreachable code => exact Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩)
        | V6TimeExceeded code => exact Or.inr (Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩))
        | V6ParameterProblem code ptr => exact Or.inr (Or.inr (Or.inr ⟨code, ptr, hmsg_ok.1, rfl⟩))
        | _ => simp at hmsg_ok
      obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean msg s9 (by omega) hmsg_valid
      let out4 := back4 s10
      have hout4_len : out4.length = lenU.val := by
        have : out4.val.length = out3.val.length := by simp [out4, hback4, List.length_setSlice!]
        simpa [Slice.length, hout3_len] using this
      obtain ⟨s11, back5, h_s11_mut_ok, h_s11_mut⟩ :=
        range_from_index_mut_ok out4 { start := v6.HEADER } (by
          rw [h40_hdr]; show 40 ≤ out4.length; omega)
      have hs11_ok := h_s11_mut_ok; have hs11_v := h_s11_mut.val_eq
      have hs11_len := h_s11_mut.length_eq; have hback5 := h_s11_mut.back_eq
      dsimp only at hs11_v hs11_len
      have hs11_eq_s10 : s11 = s10 := by
        apply Slice.ext
        rw [hs11_v, h40_hdr]
        simp only [out4, hback4, h40_hdr, Slice.setSlice!_val, show (40#usize : Usize).val = 40 from rfl]
        have h40le : 40 ≤ out3.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out3.length)
        have hls10 : 40 + s10.val.length = out3.val.length := by
          have : s10.val.length = s9.length := hs10_len
          have : out3.val.length = out3.length := rfl
          omega
        unfold List.setSlice!
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
        rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := msg } s9
      rw [hs10_ok, bind_ok] at hws
      obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
      change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
      rw [hseal_ok, bind_ok] at hws
      change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
      rw [WP.spec_ok] at hws
      obtain ⟨_, hs12_len, _, henc_i⟩ := hws
      have hseal_s11 : fictionet_proto_ip.icmp.seal6 from_ to_ s11 = ok (ok_s, s12) := by rw [hs11_eq_s10]; exact hseal_ok
      let out5 := back5 s12
      have hout5_len : out5.length = lenU.val := by
        have : out5.val.length = out4.val.length := by simp [out5, hback5, List.length_setSlice!]
        simpa [Slice.length, hout4_len] using this
      have hout5_drop40 : out5.val.drop 40 = s12.val := by
        simp only [out5, hback5, h40_hdr, Slice.setSlice!_val, show (40#usize : Usize).val = 40 from rfl]
        have h40le : 40 ≤ out4.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out4.length)
        have hls12 : 40 + s12.val.length = out4.val.length := by
          have : s12.val.length = s9.length := hs12_len
          have : out4.val.length = out4.length := rfl
          omega
        unfold List.setSlice!
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
        rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      let outg : fictionet_proto_ip.ipv6.Outgoing :=
        { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
          hop_limit := c.hop_limit, source := from_, destination := to_ }
      obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
        ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
      dsimp only at hb6_t hout6_len; subst hb6_t
      have hw6_cfg : fictionet_proto_ip.ipv6.write out5
          { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
            hop_limit := host.config.hop_limit, source := from_, destination := to_ } = ok (true, out6) := by
        rw [hcfg]; exact hw6_ok
      let place1 := back0 out6
      have hplace1_len : place1.length = host.icmp.size.val := by
        have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
        simpa [Slice.length, hplen] using this
      have hplace1_take : place1.val.take lenU.val = out6.val := by
        rw [show place1.val = place.val.setSlice! 0 out6.val by simp [place1, hback0]]
        have hl6 : out6.val.length = lenU.val := by simpa [Slice.length] using hout6_len.trans hout5_len
        unfold List.setSlice!
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl6, Nat.min_eq_left hlen_le_pl]
        rw [List.take_append_of_le_length (by simp [hl6]), List.take_take, Nat.min_self,
          List.take_of_length_le (by rw [hl6])]
      have hpush_fn := (hback_all place1 hplace1_len).push
      obtain ⟨icmp', hpushed⟩ := hpush_fn lenU
        (.V6 (core.num.U128.to_be_bytes nh)) hfit_sz
      have hpush := hpushed.run; have howes' := hpushed.owes
      have hcnt' := hpushed.count_eq; have hsz' := hpushed.size_eq
      have hsend_eq : v6.send mem host (to_, from_) msg arr room = ok { host with icmp := icmp' } := by
        unfold v6.send
        refine v6_step_bind hi0 ?_
        rw [v6_if_f hg0]
        refine v6_step_bind hi1 (v6_step_bind hrem1 ?_)
        rw [v6_if_f hg1]
        refine v6_step_bind hi2 (v6_step_bind hrem1 (v6_step_bind hrem2 ?_))
        rw [v6_if_f hg2]
        refine v6_step_bind h48_add (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hlenU (v6_step_bind hnh6 (v6_step_bind hslot ?_)))))
        change (if lenU > Slice.len place then _ else _) = _
        rw [v6_if_f hnot_gt]
        refine v6_step_bind hout_ok (v6_step_bind hat0 (v6_step_bind hs3_ok (v6_step_bind hs4_ok
          (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hs5_ok (v6_step_bind hs6'_ok
            (v6_step_bind hat1 (v6_step_bind hs7_ok (v6_step_bind hs8_ok (v6_step_bind hs9_ok
              (v6_step_bind hs10_ok ?_))))))))))))
        dsimp only
        refine v6_step_bind hs11_ok (v6_step_bind hseal_s11 (v6_step_bind hw6_cfg ?_))
        change (if true = true then _ else _) = _
        rw [v6_if_t rfl]
        exact v6_step_bind hpush rfl
      let f : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out6.val, 0⟩
      have hf_eq : (⟨addrOf (.V6 (core.num.U128.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
        simp [f, addrOf, u128_to_be_bytes_wire, hplace1_take]
      rw [hf_eq] at howes'
      have hhdr_gen : ∀ cfg6 : Ipv6Config,
          v6Version f.bytes = 6 ∧ v6TrafficClass f.bytes = 0 ∧ v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
          (∃ pk, Ipv6Encodes cfg6 pk f.bytes ∧
            pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
            pk.header.hopLimit.toNat = c.hop_limit.val ∧
            pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            pk.body = wire s12.val) := by
        intro cfg6
        have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
        rw [hw6_ok, WP.spec_ok] at hspec6
        dsimp only at hspec6
        have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
        have hv := hw6.version_6; have htc := hw6.traffic_class_eq
        have hsrc_w := hw6.src_eq; have hdst_w := hw6.dst_eq; have henc_fn := hw6.encoded
        have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
        obtain ⟨pk, hpk⟩ :=
          henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
            (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
            (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        have henc_pk := hpk.encodes; have hptc := hpk.traffic_class_eq; have hpfl := hpk.flow_label_eq
        have hphl := hpk.hop_limit_eq; have hpsrc := hpk.src_eq; have hpdst := hpk.dst_eq
        have hpexts := hpk.exts_eq; have hptail := hpk.tail_eq; have hpbody := hpk.body_eq
        refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
          BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
          BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
          hpexts, by rw [hicmp58] at hptail; exact hptail,
          by rw [hpbody]; change (wire out5.val).drop 40 = wire s12.val; rw [← wire_drop, hout5_drop40]⟩
      obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
      have hf_len : f.bytes.length = 48 + d0.length + d1.length + d2.length := by
        dsimp only [f]; rw [wire_length]; exact (hout6_len.trans hout5_len).trans hlenU_val
      have htc6_f : trafficClass6 f.bytes = 0 := trafficClass6_of_v6TrafficClass_zero _ htc_f
      have hx_enc : Icmp6Encodes from_.bv to_.bv x (wire s12.val) := by
        have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire (d0.val ++ d1.val ++ d2.val) := by
          rw [← List.map_drop, hs9_drop8]; rfl
        have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
        have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
        have hbv32 : ∀ u : U32, BitVec.ofNat 32 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt u)])
        cases msg with
        | V6EchoReply e => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
        | V6DestinationUnreachable code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
        | V6TimeExceeded code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
        | V6ParameterProblem code ptr => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8, hbv32] using henc_i
        | _ => simp at hmsg_ok
      have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf host) f := by
        unfold OwedFrameOk; dsimp only
        have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true :=
          decide_eq_true ⟨by omega, hv6_f⟩
        refine ⟨by omega, rfl, (fun h => by rw [his6] at h; cases h), fun st hst => ?_⟩
        rw [his6]; simp only [↓reduceIte]
        have hkey6_f : Whole.key6 f.bytes = ⟨true, natBytes 16 from_.val, natBytes 16 to_.val, 0⟩ := by
          unfold Whole.key6
          rw [source6_eq f.bytes (by omega), destination6_eq f.bytes (by omega), hsrc_f, hdst_f, htc6_f]
        rw [hkey6_f]
        have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf host) st hst (natBytes 16 from_.val) to_ 0
        rw [hcase] at hfh; exact hfh
      have hnh58_f : v6NextHeader f.bytes = nhIcmpv6 := by
        have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
        rw [hw6_ok, WP.spec_ok] at hspec6
        dsimp only at hspec6
        simpa [f, wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using (IpLayerWire.Ipv6HeaderWritten.of hspec6).next_header_eq
      have henc_all_cfg : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes := by
        intro cfg6
        obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
        have hwalk_eq : ipv6Walk cfg6 f.bytes = ipv6Walk Ipv6Walk.C f.bytes := by
          unfold ipv6Walk
          have hnot0 : v6NextHeader f.bytes ≠ nhHopByHop := by rw [hnh58_f]; decide
          simp only [hnot0, false_and, and_false, ↓reduceIte]
          conv_lhs => rw [walkChain.eq_def]
          conv_rhs => rw [walkChain.eq_def]
          simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
        have hmeq : ipv6Meaning cfg6 f.bytes = ipv6Meaning Ipv6Walk.C f.bytes := by unfold ipv6Meaning; rw [hwalk_eq]
        have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
        subst hpk_eq; exact henc'
      refine ⟨{ host with icmp := icmp' }, some f,
        { send_ok := hsend_eq
          core := hostSameCore_with_icmp host icmp' hcnt'
          limit := rfl
          owes := by simpa using howes'
          icmp_count := hcnt'
          icmp_size := hsz'
          outcome :=
            { length_eq := hf_len, length_le := by omega, tos_eq := rfl, src_eq := hsrc_f, dst_eq := hdst_f,
              traffic_class_eq := htc6_f, owed_ok := howed_f,
              packet := ⟨pk,
                { encodes := henc_all_cfg, traffic_class_eq := h1, flow_label_eq := h2, hop_limit_eq := h3,
                  src_eq := h4, dst_eq := h5, exts_eq := h6, tail_eq := h7,
                  body_encodes := by rw [hbody]; exact hx_enc }⟩ } }⟩

/-- The frame `f` that `v6.send` owes for an ICMPv6 message `x` in one piece `d0`, by name. -/
structure V6SentFrameOne (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (to_ from_ : U128) (x : Icmp6Message)
    (d0 : Slice U8) (room : Usize) (f : StackBoundary.Frame) : Prop where
  length_eq : f.bytes.length = 48 + d0.length
  length_le : f.bytes.length ≤ room.val + 48
  tos_eq : f.tos = 0
  src_eq : v6Src f.bytes = from_.val
  dst_eq : v6Dst f.bytes = to_.val
  traffic_class_eq : trafficClass6 f.bytes = 0
  owed_ok : OwedFrameOk c e4 e6 g4 g6 (redirOf host) f
  packet : ∃ pk, V6SentPacket c to_ from_ x f pk

/-- What `v6.send` gives for an ICMPv6 message `msg` in one piece `d0` (the
other two pieces `emp` are empty). -/
structure V6SendOnePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 emp : Slice U8) (room : Usize)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (owe : Option StackBoundary.Frame) : Prop where
  send_ok : v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, emp, emp]) room = ok h'
  core : HostSameCore host h'
  limit : h'.limit = host.limit
  owes : Owes mem h'.icmp (q.owed ++ owe.toList)
  icmp_count : h'.icmp.count = host.icmp.count
  icmp_size : h'.icmp.size = host.icmp.size
  /-- Why nothing is owed, or what the owed frame is. The match does not
  generalize over the fields above. -/
  outcome : match (generalizing := false) owe with
      | none =>
          room.val < d0.length ∨
          hop6Of c.gateway6 e6 to_ = none ∨
          host.icmp.len.val = host.icmp.count.val
      | some f => V6SentFrameOne c e4 e6 g4 g6 host to_ from_ x d0 room f

/-- Single-slice corollary of `v6_send_spec_3`. -/
theorem v6_send_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (he6_ne : e6 ≠ [])
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message) (d0 : Slice U8)
    (room : Usize) (hroom : room.val + 48 ≤ c.mtu.val)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire d0.val)
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire d0.val)
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire d0.val)
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire d0.val)
      | _ => False) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      V6SendOnePost mem c e4 e6 g4 g6 host q to_ from_ msg x d0 emp room h' owe := by
  intro emp
  have hemp_v : emp.val = [] := rfl
  have hemp_l : emp.length = 0 := rfl
  obtain ⟨h', owe, hsend⟩ :=
    v6_send_spec_3 mem c e4 e6 g4 g6 host q hml hcfg hok he6_ne haddr6 hr6 howes hsz_ge hadd_cap
      to_ from_ msg x d0 emp emp room hroom (by simpa [hemp_v] using hmsg_ok)
  exact ⟨h', owe,
    { send_ok := hsend.send_ok
      core := hsend.core
      limit := hsend.limit
      owes := hsend.owes
      icmp_count := hsend.icmp_count
      icmp_size := hsend.icmp_size
      outcome := by
        have ho := hsend.outcome
        cases owe with
        | none => simpa only [hemp_v, hemp_l, List.append_nil, Nat.add_zero] using ho
        | some f =>
          exact
            { length_eq := by simpa only [hemp_l, Nat.add_zero] using ho.length_eq, length_le := ho.length_le,
              tos_eq := ho.tos_eq, src_eq := ho.src_eq, dst_eq := ho.dst_eq,
              traffic_class_eq := ho.traffic_class_eq, owed_ok := ho.owed_ok, packet := ho.packet } }⟩

/-! ## `v6.cut` and `v6.report` -/

theorem cut_spec (run : Slice U8) (room : Usize) :
    v6.cut run room ⦃ s => s.val = run.val.take room.val ∧ s.length = min run.length room.val ⦄ := by
  unfold v6.cut
  by_cases hlt : Slice.len run < room
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hlv : run.length < room.val := by scalar_tac
    have hrl : run.val.length = run.length := rfl
    exact ⟨(List.take_of_length_le (by omega)).symm, by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hge : room.val ≤ run.length := by scalar_tac
    refine WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } run hge) ?_
    intro s ⟨hsv, hsl⟩
    dsimp only at hsl
    exact ⟨hsv, by omega⟩

theorem take_append3 {α : Type} (a b c : List α) (n : Nat) :
    (a ++ b ++ c).take n = a.take n ++ b.take (n - a.length) ++ c.take (n - a.length - b.length) := by
  rw [List.take_append, List.take_append, List.length_append, Nat.sub_add_eq]

end IpLayerV6
