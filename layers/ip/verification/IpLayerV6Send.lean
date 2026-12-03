import IpLayerV6Field

/-! # IPv6 ICMPv6 send, report, and Parameter Problem (`v6.send`, `v6.report`, `v6.parameter`)

Proves:
* `v6_build_icmp6_witness`: pure wire-packet witness builder for an ICMPv6 packet
  (used both by `v6_send_spec_3` and to discharge the no-route branch of `Whole.Step.reject6`);
* `v6_send_spec_3` and `v6_send_spec`: 100% unconditional specs for `v6.send` over
  arbitrary 3-piece payloads `[d0, d1, d2]` and universal MTU (`ConfigOk` + `e6 ≠ []`);
* `cut_spec`, `v6_report_spec_3`, `v6_report_spec`: exact rate-limit (`LimitInv` at 100 ms ticks)
  and route/queue-before-take specs for `v6.report`;
* `v6_parameter_spec`: 100% unconditional Parameter Problem refinement against `Whole.Step.reject6`
  (zero `hreq_ok`, zero `hinsp`, using `packet_payload_len_spec` for exact `v6ErrorInspectLength`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

/-- IPv6 ICMP leaves the shared host configuration and path state unchanged. -/
def HostSameCore {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop :=
  h2.config = h1.config ∧ h2.v4 = h1.v4 ∧ h2.v4_len = h1.v4_len ∧
  h2.v6 = h1.v6 ∧ h2.v6_len = h1.v6_len ∧
  h2.groups4 = h1.groups4 ∧ h2.groups4_len = h1.groups4_len ∧
  h2.groups6 = h1.groups6 ∧ h2.groups6_len = h1.groups6_len ∧
  h2.last4 = h1.last4 ∧ h2.last6 = h1.last6 ∧
  h2.redirect4_set = h1.redirect4_set ∧ h2.redirect4_src = h1.redirect4_src ∧
  h2.redirect4_dst = h1.redirect4_dst ∧ h2.redirect4_tos = h1.redirect4_tos ∧
  h2.redirect4_gw = h1.redirect4_gw ∧
  h2.pmtu4 = h1.pmtu4 ∧
  h2.routes4_len = h1.routes4_len ∧ h2.routes6_len = h1.routes6_len ∧
  h2.payload_max = h1.payload_max ∧ h2.now = h1.now ∧ h2.limit4 = h1.limit4 ∧
  h2.want_wake = h1.want_wake ∧ h2.pmtu6 = h1.pmtu6 ∧
  (h2.link_mtu6 = h1.link_mtu6 ∧ h2.acquiring4 = h1.acquiring4) ∧ h2.icmp.count = h1.icmp.count

theorem HostSameCore.now_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    (preserved : HostSameCore before after) : after.now = before.now := by
  unfold HostSameCore at preserved
  iterate 20 (replace preserved := preserved.2)
  exact preserved.1

theorem hostSameCore_refl {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : HostSameCore h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

theorem hostSameCore_with_icmp {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hcnt : icmp'.count = h.icmp.count) :
    HostSameCore h { h with icmp := icmp' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, hcnt⟩

theorem hostSameCore_redirOf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (hs : HostSameCore h1 h2) :
    redirOf h2 = redirOf h1 := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, h12, h13, h14, h15, h16, _⟩
  unfold redirOf; rw [h12, h13, h14, h15, h16]

theorem ipInv_of_hostSameCore {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q q' : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
  rcases hcore with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hpm4, h18, h19, h20, h21, h22, _, hpm, ⟨hlinkMtu, hacquiring4⟩, _⟩
  exact
    { memLaws := hinv.memLaws
      cfgEq := h1.trans hinv.cfgEq
      cfgOk := hinv.cfgOk
      pmax := by
        simp only [h20, Whole.State.cfg6, HostConfig.withLinkMtu6, hq_linkMtu6,
          IpLayerPmtu.hostMtu6, hlinkMtu, h1]
        exact hinv.pmax
      addr4 := by rw [h2, h3]; exact hinv.addr4
      addr6 := by rw [h4, h5]; exact hinv.addr6
      groups4 := by rw [h6, h7]; exact hinv.groups4
      groups6 := by rw [h8, h9]; exact hinv.groups6
      last4 := by rw [h10, h12]; exact hinv.last4
      last4Redir := by rw [h10, h12]; exact hinv.last4Redir
      last6 := by rw [h11]; exact hinv.last6
      reasm := by rw [hq_reasm]; exact hinv.reasm
      reasmV4Ok := by rw [hq_reasm]; exact hinv.reasmV4Ok
      owed := howes
      icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
      icmpSize := by rw [hsz]; exact hinv.icmpSize
      owedOk := howedOk
      limit := hlim
      limit4 := by rw [h22]; exact hinv.limit4
      limitNow := hlimNow
      paths := by rw [hq_paths, hredir]; exact hinv.paths
      sent4Atomic := by rw [hq_sent4]; exact hinv.sent4Atomic
      heldNone := by rw [hq_held]; exact hinv.heldNone
      holdNone := hinv.holdNone
      frozen := hinv.frozen_of hq_slots hq_ring rfl hcnt rfl
      sound := fun k r hm => hinv.sound k r (by rw [← hq_reasm]; exact hm)
      v4Live := fun s0 d0 p0 i0 r hm => hinv.v4Live s0 d0 p0 i0 r (by rw [← hq_reasm]; exact hm)
      defaults := ⟨hinv.defaults.1, by rw [h18]; exact hinv.defaults.2.1, by rw [h19]; exact hinv.defaults.2.2⟩
      pmtu := by rw [hq_paths, hpm]; exact hinv.pmtu
      pmtu4 := by rw [hq_pmtu4, hpm4]; exact hinv.pmtu4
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
    ∃ (out : Bytes) (pk : Ipv6Packet),
      out.length = 48 + pay.length ∧ out.length ≤ 1280 ∧
      v6Version out = 6 ∧ v6Src out = from_.val ∧ v6Dst out = to_.val ∧
      trafficClass6 out = 0 ∧
      (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk out) ∧
      pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
      pk.header.hopLimit.toNat = hop_limit.val ∧
      pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
      pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
      Icmp6Encodes from_.bv to_.bv x pk.body := by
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
    obtain ⟨_, _, _, _, _, hv, htc, _, _, _, _, hsrc_w, hdst_w, henc_fn⟩ := hspec6
    have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
    obtain ⟨pk, henc_pk, hptc, hpfl, _, _, hphl, hpsrc, hpdst, hpexts, hptail, hpbody⟩ :=
      henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
    refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
      BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
      BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
      hpexts, by rw [hicmp58] at hptail; exact hptail,
      by rw [hpbody]; change (wire out5.val).drop 40 = wire s12.val; rw [← wire_drop, hout5_drop40]⟩
  obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
  have hnh58_f : v6NextHeader (wire out6.val) = nhIcmpv6 := by
    have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    simpa [wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using hspec6.2.2.2.2.2.2.2.2.2.1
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
  refine ⟨wire out6.val, pk, by rw [wire_length]; exact hout6_len.trans hout5_len,
    by rw [wire_length]; show out6.length ≤ 1280; omega,
    hv6_f, hsrc_f, hdst_f, trafficClass6_of_v6TrafficClass_zero _ htc_f,
    henc_all_cfg, h1, h2, h3, h4, h5, h6, h7, by rw [hbody]; exact hx_enc⟩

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

/-- Full 3-piece specification of `v6.send` with universal MTU (`ConfigOk` + `e6 ≠ []`). -/
theorem v6_send_spec_3 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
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
      v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, d1, d2]) room = ok h' ∧
      HostSameCore host h' ∧ h'.limit = host.limit ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      match owe with
      | none =>
          room.val < d0.length + d1.length + d2.length ∨
          hop6Of c.gateway6 e6 to_ = none ∨
          host.icmp.len.val = host.icmp.count.val
      | some f =>
          f.bytes.length = 48 + d0.length + d1.length + d2.length ∧ f.bytes.length ≤ room.val + 48 ∧ f.tos = 0 ∧
          v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
          trafficClass6 f.bytes = 0 ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
          ∃ pk,
            (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes) ∧
            pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
            pk.header.hopLimit.toNat = c.hop_limit.val ∧
            pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes from_.bv to_.bv x pk.body := by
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
    refine ⟨host, none, ?_, hostSameCore_refl host, rfl, by simpa using howes, rfl, rfl, Or.inl (by omega)⟩
    unfold v6.send; exact v6_step_bind hi0 (v6_if_t hg0)
  have hd0_le : d0.length ≤ room.val := by scalar_tac
  obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := Slice.len d0) (by scalar_tac))
  have hrem1_eq : rem1.val = room.val - d0.length := hrem1v.1
  by_cases hg1 : Slice.len d1 > rem1
  · have hgt : room.val - d0.length < d1.length := by rw [← hrem1_eq]; scalar_tac
    refine ⟨host, none, ?_, hostSameCore_refl host, rfl, by simpa using howes, rfl, rfl, Or.inl (by omega)⟩
    unfold v6.send
    exact v6_step_bind hi0 (by
      rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (v6_if_t hg1)))
  have hd1_le : d1.length ≤ room.val - d0.length := by rw [← hrem1_eq]; scalar_tac
  obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len d1) (by scalar_tac))
  have hrem2_eq : rem2.val = room.val - d0.length - d1.length := by rw [hrem2v.1, hrem1_eq]; rfl
  by_cases hg2 : Slice.len d2 > rem2
  · have hgt : room.val - d0.length - d1.length < d2.length := by rw [← hrem2_eq]; scalar_tac
    refine ⟨host, none, ?_, hostSameCore_refl host, rfl, by simpa using howes, rfl, rfl, Or.inl (by omega)⟩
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
    refine ⟨host, none, ?_, hostSameCore_refl host, rfl, by simpa using howes, rfl, rfl, Or.inr (Or.inl rfl)⟩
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
      refine ⟨host, none, ?_, hostSameCore_refl host, rfl, by simpa using howes, rfl, rfl, Or.inr (Or.inr hfull)⟩
      unfold v6.send
      exact v6_step_bind hi0 (by
        rw [v6_if_f hg0]; exact v6_step_bind hi1 (v6_step_bind hrem1 (by
          rw [v6_if_f hg1]; exact v6_step_bind hi2 (v6_step_bind hrem1 (v6_step_bind hrem2 (by
            rw [v6_if_f hg2]
            exact v6_step_bind h48_add (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hlenU (v6_step_bind hnh6
              (v6_step_bind hslot (by simp [hsback]))))))))))))
    · have hroom : host.icmp.len.val < host.icmp.count.val := by have := howes.2.2.1; omega
      obtain ⟨place, sback, hslot, hplen, hback_all⟩ := slot_push mem hml host.icmp q.owed howes hadd_cap hroom
      have hfit_sz : lenU.val ≤ host.icmp.size.val := by omega
      have hlen_le_pl : lenU.val ≤ place.length := by omega
      have hnot_gt : ¬ lenU > Slice.len place := by show ¬ place.length < lenU.val; omega
      obtain ⟨⟨out, back0⟩, hout_ok, hout_v, hout_len, hback0⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := lenU } place hlen_le_pl)
      dsimp only at hout_v hout_len
      obtain ⟨⟨s3, back1⟩, hs3_ok, hs3_v, hs3_len, hback1⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 48#usize, «end» := at0 } out
          (by show 48 ≤ at0.val; omega) (by show at0.val ≤ out.length; omega))
      dsimp only at hs3_v hs3_len
      obtain ⟨s4, hs4_ok, hs4_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 d0
          (by rw [hs3_len, hat0_val, show (48#usize : Usize).val = 48 from rfl]; omega))
      let out1 := back1 s4
      have hout1_len : out1.length = lenU.val := by
        have : out1.val.length = out.val.length := by simp [out1, hback1, List.length_setSlice!]
        simpa [Slice.length, hout_len] using this
      obtain ⟨⟨s5, back2⟩, hs5_ok, hs5_v, hs5_len, hback2⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := at0, «end» := at1 } out1
          (by show at0.val ≤ at1.val; omega) (by show at1.val ≤ out1.length; omega))
      dsimp only at hs5_v hs5_len
      obtain ⟨s6', hs6'_ok, hs6'_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 d1 (by rw [hs5_len, hat0_val, hat1_val]; omega))
      let out2 := back2 s6'
      have hout2_len : out2.length = lenU.val := by
        have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
        simpa [Slice.length, hout1_len] using this
      obtain ⟨⟨s7, back3⟩, hs7_ok, hs7_v, hs7_len, hback3⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := at1 } out2
          (by show at1.val ≤ out2.length; omega))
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
      obtain ⟨⟨s9, back4⟩, hs9_ok, hs9_v, hs9_len, hback4⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := v6.HEADER } out3 (by
          rw [h40_hdr]; show 40 ≤ out3.length; omega))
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
      obtain ⟨⟨s11, back5⟩, hs11_ok, hs11_v, hs11_len, hback5⟩ :=
        ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := v6.HEADER } out4 (by
          rw [h40_hdr]; show 40 ≤ out4.length; omega))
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
      obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
      obtain ⟨icmp', hpush, howes', hcnt', hsz'⟩ := hpush_fn lenU
        (.V6 (core.num.U128.to_be_bytes nh)) hfit_sz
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
        obtain ⟨_, _, _, _, _, hv, htc, _, _, _, _, hsrc_w, hdst_w, henc_fn⟩ := hspec6
        have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
        obtain ⟨pk, henc_pk, hptc, hpfl, _, _, hphl, hpsrc, hpdst, hpexts, hptail, hpbody⟩ :=
          henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
            (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
            (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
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
        simpa [f, wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using hspec6.2.2.2.2.2.2.2.2.2.1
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
      refine ⟨{ host with icmp := icmp' }, some f, hsend_eq, hostSameCore_with_icmp host icmp' hcnt', rfl,
        by simpa using howes', hcnt', hsz',
        hf_len, by omega, rfl, hsrc_f, hdst_f, htc6_f, howed_f,
        pk, henc_all_cfg, h1, h2, h3, h4, h5, h6, h7, by rw [hbody]; exact hx_enc⟩

/-- Single-slice corollary of `v6_send_spec_3`. -/
theorem v6_send_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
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
      v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, emp, emp]) room = ok h' ∧
      HostSameCore host h' ∧ h'.limit = host.limit ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      match owe with
      | none =>
          room.val < d0.length ∨
          hop6Of c.gateway6 e6 to_ = none ∨
          host.icmp.len.val = host.icmp.count.val
      | some f =>
          f.bytes.length = 48 + d0.length ∧ f.bytes.length ≤ room.val + 48 ∧ f.tos = 0 ∧
          v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
          trafficClass6 f.bytes = 0 ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
          ∃ pk,
            (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes) ∧
            pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
            pk.header.hopLimit.toNat = c.hop_limit.val ∧
            pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes from_.bv to_.bv x pk.body := by
  intro emp
  have hemp_v : emp.val = [] := rfl
  have hemp_l : emp.length = 0 := rfl
  simpa only [hemp_v, hemp_l, List.append_nil, Nat.add_zero] using
    v6_send_spec_3 mem c e4 e6 g4 g6 host q hml hcfg hok he6_ne haddr6 hr6 howes hsz_ge hadd_cap
      to_ from_ msg x d0 emp emp room hroom (by simpa [hemp_v] using hmsg_ok)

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

private theorem take_append3 {α : Type} (a b c : List α) (n : Nat) :
    (a ++ b ++ c).take n = a.take n ++ b.take (n - a.length) ++ c.take (n - a.length - b.length) := by
  rw [List.take_append, List.take_append, List.length_append, Nat.sub_add_eq]

/-- Shared inner body of `v6.report` after the source and group checks have passed,
for a 3-piece invoking packet `[inv0, inv1, inv2]`. -/
private theorem v6_report_inner_spec_3 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (fixed : fictionet_proto_ip.ipv6.Fixed)
    (hsrc_nz : fixed.source ≠ 0#u128) (hsrc_nl : fixed.source ≠ 1#u128)
    (hsrc_nm : multicast6 (natBytes 16 fixed.source.val) = false)
    (hdst_nl : fixed.destination ≠ 1#u128)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      (do
        let b2 ← v6.Host.own6 mem host fixed.destination
        if b2 then
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else if host.icmp.len >= host.icmp.count then ok host
          else do
            let (b4, l) ← icmp.Limit.take host.limit now
            if b4 then do
              let i ← v6.MTU_MIN - v6.HEADER
              let room ← i - 8#usize
              let first ← v6.cut inv0 room
              let s1 ← Array.index_usize invoking 1#usize
              let i1 := Slice.len first
              let i2 ← room - i1
              let second ← v6.cut s1 i2
              let s2 ← Array.index_usize invoking 2#usize
              let i3 := Slice.len first
              let i4 ← room - i3
              let i5 := Slice.len second
              let i6 ← i4 - i5
              let third ← v6.cut s2 i6
              v6.send mem { host with limit := l } (fixed.source, fixed.destination) rep.error
                (Array.make 3#usize [first, second, third]) room
            else ok { host with limit := l }
        else if host.v6_len > 0#usize then
          let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
          let c0 ← Slice.index_usize s1 0#usize
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else if host.icmp.len >= host.icmp.count then ok host
          else do
            let (b4, l) ← icmp.Limit.take host.limit now
            if b4 then do
              let i ← v6.MTU_MIN - v6.HEADER
              let room ← i - 8#usize
              let first ← v6.cut inv0 room
              let s2 ← Array.index_usize invoking 1#usize
              let i1 := Slice.len first
              let i2 ← room - i1
              let second ← v6.cut s2 i2
              let s3 ← Array.index_usize invoking 2#usize
              let i3 := Slice.len first
              let i4 ← room - i3
              let i5 := Slice.len second
              let i6 ← i4 - i5
              let third ← v6.cut s3 i6
              v6.send mem { host with limit := l } (fixed.source, c0.address) rep.error
                (Array.make 3#usize [first, second, third]) room
            else ok { host with limit := l }
        else ok host) = ok h' ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          (e6 = [] ∧ h' = host) ∨
          (hop6Of c.gateway6 e6 fixed.source = none ∧ h' = host ∧
            ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination)) ∨
          (host.icmp.len.val = host.icmp.count.val ∧ h' = host) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = fixed.source.val ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro invoking fullInv
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec mem host s6 hs6 hs6le fixed.destination)
  rw [hs6eq] at hown_val
  obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem host s6 hs6 hs6le hr6 fixed.source)
  rw [hcfg, hs6eq] at hhop_eq
  -- Helper for executing the route + queue + rate-limit + send block with a chosen source `from_ ∈ e6`:
  have hfrom_step : ∀ (from_ : U128),
      (∃ e ∈ e6, e.address = from_) →
      ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination) →
      ∃ (h' : _) (owe : Option StackBoundary.Frame),
        (do
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else if host.icmp.len >= host.icmp.count then ok host
          else do
            let (b4, l) ← icmp.Limit.take host.limit now
            if b4 then do
              let i ← v6.MTU_MIN - v6.HEADER
              let room ← i - 8#usize
              let first ← v6.cut inv0 room
              let s1 ← Array.index_usize invoking 1#usize
              let i1 := Slice.len first
              let i2 ← room - i1
              let second ← v6.cut s1 i2
              let s2 ← Array.index_usize invoking 2#usize
              let i3 := Slice.len first
              let i4 ← room - i3
              let i5 := Slice.len second
              let i6 ← i4 - i5
              let third ← v6.cut s2 i6
              v6.send mem { host with limit := l } (fixed.source, from_) rep.error
                (Array.make 3#usize [first, second, third]) room
            else ok { host with limit := l }) = ok h' ∧
        HostSameCore host h' ∧
        h'.limit.last.val ≤ max host.limit.last.val now.val ∧
        Owes mem h'.icmp (q.owed ++ owe.toList) ∧
        h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
        LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
        match owe with
        | none =>
            (e6 = [] ∧ h' = host) ∨
            (hop6Of c.gateway6 e6 fixed.source = none ∧ h' = host ∧
              ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
                ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination)) ∨
            (host.icmp.len.val = host.icmp.count.val ∧ h' = host) ∨
            ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
        | some f =>
            Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
            f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
            v6Dst f.bytes = fixed.source.val ∧
            OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
            Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
            ∃ pk x,
              (match rep.error with
               | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
               | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
               | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
               | _ => False) ∧
              (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
              Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
              pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
              Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
    intro from_ ⟨ef, hef_mem, hef_eq⟩ hfrom_uni
    have he6_ne : e6 ≠ [] := fun hnil => by rw [hnil] at hef_mem; cases hef_mem
    cases hcase : hop6Of c.gateway6 e6 fixed.source with
    | none =>
      have hhop_n : hop = none := by rw [hhop_eq, hcase]; rfl
      refine ⟨host, none, ?_, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, Or.inr (Or.inl ⟨rfl, rfl, from_, ⟨ef, hef_mem, hef_eq⟩, hfrom_uni⟩)⟩
      exact v6_step_bind hnh6 (by rw [hhop_n]; rfl)
    | some nh =>
      have hhop_s : hop = some (.V6 (core.num.U128.to_be_bytes nh)) := by rw [hhop_eq, hcase]; rfl
      by_cases hfull : host.icmp.len >= host.icmp.count
      · have hfull_eq : host.icmp.len.val = host.icmp.count.val := by
          have := howes.2.2.1; have : host.icmp.count.val ≤ host.icmp.len.val := by scalar_tac
          omega
        refine ⟨host, none, ?_, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
          by simpa using hlim, Or.inr (Or.inr (Or.inl ⟨hfull_eq, rfl⟩))⟩
        exact v6_step_bind hnh6 (by rw [hhop_s]; simp [core.option.Option.is_none, hfull])
      · have hnot_full : host.icmp.len.val < host.icmp.count.val := by
          have := howes.2.2.1; have : ¬ host.icmp.count.val ≤ host.icmp.len.val := by scalar_tac
          omega
        obtain ⟨b_lim, lim', htake_ok, _, hlim_t, hlim_f⟩ := limit_take_spec host.limit q.errors6 now hlim hmono
        have hlast_le := limit_take_last_le host.limit lim' now b_lim htake_ok
        cases hb : b_lim with
        | false =>
          rw [hb] at htake_ok
          obtain ⟨hlim_p, hnot_rl⟩ := hlim_f hb
          refine ⟨{ host with limit := lim' }, none, ?_, hostSameCore_refl host, hlast_le,
            by simpa using howes, rfl, rfl, by simpa using hlim_p, Or.inr (Or.inr (Or.inr hnot_rl))⟩
          exact v6_step_bind hnh6 (by
            rw [hhop_s]; simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte, hfull]
            exact v6_step_bind htake_ok (by simp))
        | true =>
          rw [hb] at htake_ok
          obtain ⟨hlim_app, hrl_app⟩ := hlim_t hb
          have hm1240 : v6.MTU_MIN - v6.HEADER = ok 1240#usize := by
            unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1280#usize) (y := 40#usize) (by scalar_tac))
            rw [hv, show v = 1240#usize from UScalar.eq_of_val_eq hvv.1]
          have hr1232 : (1240#usize : Usize) - 8#usize = ok 1232#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1240#usize) (y := 8#usize) (by scalar_tac))
            rw [hv, show v = 1232#usize from UScalar.eq_of_val_eq hvv.1]
          obtain ⟨first, hfirst_ok, hfirst_v, hfirst_l⟩ := ok_of_spec (cut_spec inv0 1232#usize)
          have hfirst_le : first.length ≤ 1232 := by rw [hfirst_l]; exact Nat.min_le_right _ _
          obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := 1232#usize) (y := Slice.len first) (by show first.length ≤ 1232; exact hfirst_le))
          obtain ⟨second, hsec_ok, hsec_v, hsec_l⟩ := ok_of_spec (cut_spec inv1 rem1)
          have hsec_le : second.length ≤ rem1.val := by rw [hsec_l]; exact Nat.min_le_right _ _
          obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len second) (by show second.length ≤ rem1.val; exact hsec_le))
          obtain ⟨third, hth_ok, hth_v, hth_l⟩ := ok_of_spec (cut_spec inv2 rem2)
          have hth_le : third.length ≤ rem2.val := by rw [hth_l]; exact Nat.min_le_right _ _
          have hrem1_eq : rem1.val = 1232 - first.length := hrem1v.1
          have hrem2_eq : rem2.val = rem1.val - second.length := hrem2v.1
          have hsum_1232 : first.length + second.length + third.length ≤ 1232 := by omega
          have hcat_eq : wire (first.val ++ second.val ++ third.val) = fullInv.take 1232 := by
            dsimp only [fullInv]; rw [← wire_take, take_append3]
            congr 1
            rw [hfirst_v, hsec_v, hth_v, hrem2_eq, hrem1_eq]
            have hf_l : first.length = min inv0.length 1232 := hfirst_l
            have hs_l : second.length = min inv1.length (1232 - first.length) := by rw [hsec_l, hrem1_eq]
            have hinv0_l : inv0.val.length = inv0.length := rfl
            have hinv1_l : inv1.val.length = inv1.length := rfl
            congr 1
            · congr 1; congr 1; omega
            · congr 1; omega
          let x : Icmp6Message := match rep.error with
            | .V6DestinationUnreachable code => .destinationUnreachable code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6TimeExceeded code => .timeExceeded code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6ParameterProblem code ptr => .parameterProblem code.bv ptr.bv (wire (first.val ++ second.val ++ third.val))
            | _ => .destinationUnreachable 0 []
          have hmsg_ok : match rep.error with
            | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire (first.val ++ second.val ++ third.val))
            | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire (first.val ++ second.val ++ third.val))
            | _ => False := by
            rcases hrep_msg with ⟨code, hc, hre⟩ | ⟨code, hc, hre⟩ | ⟨code, ptr, hc, hre⟩ <;> simp [hre, x, hc]
          obtain ⟨h', owe, hsend_ok, hcore', hlim_eq', howes', hcnt', hsz', hpost⟩ :=
            v6_send_spec_3 mem c e4 e6 g4 g6 { host with limit := lim' } q hml hcfg hok he6_ne
              ⟨s6, hs6, hs6le, hs6eq⟩ hr6 howes hsz_ge hadd_cap fixed.source from_ rep.error x first second third
              1232#usize (by have := (hostOf_mtu6_ge_1280 hok he6_ne).1; scalar_tac) hmsg_ok
          have hbody_eq : (do
            let o1 ← Host.next_hop6 mem host fixed.source
            let b3 := core.option.Option.is_none o1
            if b3 then ok host
            else if host.icmp.len >= host.icmp.count then ok host
            else do
              let (b4, l) ← icmp.Limit.take host.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER
                let room ← i - 8#usize
                let first' ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i1 := Slice.len first'
                let i2 ← room - i1
                let second' ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i3 := Slice.len first'
                let i4 ← room - i3
                let i5 := Slice.len second'
                let i6 ← i4 - i5
                let third' ← v6.cut s2 i6
                v6.send mem { host with limit := l } (fixed.source, from_) rep.error
                  (Array.make 3#usize [first', second', third']) room
              else ok { host with limit := l }) = ok h' := by
            refine v6_step_bind hnh6 ?_
            rw [hhop_s, show core.option.Option.is_none (some (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes nh))) = false from rfl]
            rw [v6_if_f (by decide : ¬ false = true), v6_if_f hfull]
            refine v6_step_bind htake_ok ?_; change (if true = true then _ else _) = _; rw [v6_if_t rfl]
            have hi1 : Array.index_usize invoking 1#usize = ok inv1 := rfl
            have hi2 : Array.index_usize invoking 2#usize = ok inv2 := rfl
            exact v6_step_bind hm1240 (v6_step_bind hr1232 (v6_step_bind hfirst_ok (v6_step_bind hi1
              (v6_step_bind hrem1 (v6_step_bind hsec_ok (v6_step_bind hi2 (v6_step_bind hrem1
                (v6_step_bind hrem2 (v6_step_bind hth_ok hsend_ok)))))))))
          cases owe with
          | none =>
            exfalso
            rcases hpost with hgt | hnh_n | hf_eq
            · have h1232 : (1232#usize : Usize).val = 1232 := rfl
              omega
            · rw [hcase] at hnh_n; cases hnh_n
            · dsimp only at hf_eq; omega
          | some f =>
            obtain ⟨_, hflen1280, hftos, hfsrc, hfdst, hftc6, howed_f, pk, henc_all, _, _, _, hpsrc, hpdst, hpexts, hptail, henc_i⟩ := hpost
            obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hok.2.2.2.2.2.2.1 ef hef_mem
            rw [hef_eq] at hf_nm hf_nz hf_nl
            have hsrc_bv : BitVec.ofNat 128 (v6Src f.bytes) = from_.bv := by
              rw [hfsrc]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt from_)])
            have hdst_bv : BitVec.ofNat 128 (v6Dst f.bytes) = fixed.source.bv := by
              rw [hfdst]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt fixed.source)])
            have hown_from : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast from_.bv := by
              show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
              rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨ef, hef_mem, by rw [hef_eq]⟩
            have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv
                (BitVec.ofNat 128 (v6Src f.bytes)) := by
              rw [hsrc_bv]
              refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
                fun hu => by rw [hfrom_uni hu],
                fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
            have hmay_send : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
              unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc, hpdst]
              have hdst_nm : v6IsMulticast fixed.source.val = false := by
                rw [multicast6_natBytes fixed.source.val (u128_lt _)] at hsrc_nm; exact hsrc_nm
              refine ⟨Or.inl hown_from,
                (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
                (by intro h; exact hsrc_nz (UScalar.eq_of_val_eq h)),
                (by rintro ⟨hm, _⟩; rw [show fixed.source.bv.toNat = fixed.source.val from rfl, hdst_nm] at hm; cases hm),
                fun _ => ⟨hf_nl, fun h => hsrc_nl (UScalar.eq_of_val_eq h)⟩⟩
            have hx_take : match rep.error with
                | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
                | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
                | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
                | _ => False := by
              rcases hrep_msg with ⟨code, _, hre⟩ | ⟨code, _, hre⟩ | ⟨code, ptr, _, hre⟩ <;> simp only [hre, x, hcat_eq]
            refine ⟨h', some f, hbody_eq, hcore', by rw [hlim_eq']; exact hlast_le,
              by simpa using howes', hcnt', hsz', by rw [hlim_eq']; simpa using hlim_app,
              hrl_app, hflen1280, hftos, hftc6, hfdst, howed_f, hsrc_addr,
              pk, x, hx_take, fun cfg6 _ => henc_all cfg6, hmay_send, hpexts, hptail, by rw [hsrc_bv, hdst_bv]; exact henc_i⟩
  -- Dispatch on `b_own`:
  by_cases hown : b_own = true
  · have hmem_dst : ∃ e ∈ e6, e.address = fixed.destination := by
      rw [hown] at hown_val
      obtain ⟨e, he, hd⟩ := List.any_eq_true.mp hown_val.symm
      exact ⟨e, he, by simpa using hd⟩
    obtain ⟨h', owe, hbody, hrest⟩ := hfrom_step fixed.destination hmem_dst (fun _ => rfl)
    exact ⟨h', owe, v6_step_bind hown_ok (by rw [hown]; simp only [↓reduceIte]; exact hbody), hrest⟩
  · have hown_f : b_own = false := Bool.eq_false_iff.mpr hown
    have hnot_own : ¬ (nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv := by
      intro ⟨hu, _, _, _⟩
      rcases hu with h1 | hlb
      · simp only [nodeAddresses] at h1; rw [hostOf_own6] at h1
        simp only [List.any_eq_true, beq_iff_eq] at h1
        obtain ⟨e, he, heq⟩ := h1
        have heq' : e.address = fixed.destination :=
          UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) heq).symm
        rw [hown_f] at hown_val
        have := List.any_eq_false.mp hown_val.symm e he
        simp [heq'] at this
      · exact hdst_nl (UScalar.eq_of_val_eq hlb)
    by_cases hv6_pos : host.v6_len > 0#usize
    · have h0lt_v6 : 0 < host.v6_len.val := hv6_pos
      have hs6_0 : 0 < s6.length := by omega
      obtain ⟨c0, hc0_ok, hc0_v⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize hs6_0)
      have hc0_mem : c0 ∈ e6 := by
        rw [← hs6eq]
        have h0s : 0 < s6.val.length := hs6_0
        have : (s6.val.take host.v6_len.val)[0]'(by simp [h0lt_v6, h0s]) = c0 := by rw [List.getElem_take, hc0_v]; rfl
        rw [← this]; exact List.getElem_mem _
      obtain ⟨h', owe, hbody, hrest⟩ := hfrom_step c0.address ⟨c0, hc0_mem, rfl⟩ (fun hu => absurd hu hnot_own)
      refine ⟨h', owe, ?_, hrest⟩
      exact v6_step_bind hown_ok (by
        rw [hown_f, v6_if_f (by decide), v6_if_t hv6_pos]
        exact v6_step_bind hs6 (v6_step_bind hc0_ok hbody))
    · have hv6_0 : host.v6_len.val = 0 := by
        have : ¬ (0 : Nat) < host.v6_len.val := hv6_pos
        omega
      have he6_nil : e6 = [] := by rw [← hs6eq, hv6_0]; rfl
      refine ⟨host, none, ?_, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, Or.inl ⟨he6_nil, rfl⟩⟩
      exact v6_step_bind hown_ok (by rw [hown_f, v6_if_f (by decide), v6_if_f hv6_pos])

/-- Full specification of `v6.report` over all `LinkCast` values and a 3-piece invoking packet `[inv0, inv1, inv2]`. -/
theorem v6_report_spec_3 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      v6.report mem host now cast (Array.make 3#usize [inv0, inv1, inv2]) rep = ok h' ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨
          v6Src (wire inv0.val) = 1 ∨
          v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6 = [] ∧ h' = host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of c.gateway6 e6 src_ = none ∧ h' = host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (host.icmp.len.val = host.icmp.count.val ∧ h' = host) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
          v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = v6Src (wire inv0.val) ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro fullInv
  let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
  have hi0 : Array.index_usize invoking 0#usize = ok inv0 := rfl
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire inv0.val).length < 40 at hlt; rw [wire_length] at hlt; change inv0.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    obtain ⟨_, _, _, _, _, hsrc, hdst⟩ := hfix_spec
    change fixed.source.val = v6Src (wire inv0.val) at hsrc
    change fixed.destination.val = v6Dst (wire inv0.val) at hdst
    obtain ⟨bm_s, hbm_s, hbm_sv⟩ := ok_of_spec (multicast_spec fixed.source)
    have hmc_s_iff : bm_s = v6IsMulticast (v6Src (wire inv0.val)) := by
      rw [hbm_sv, multicast6_natBytes fixed.source.val (u128_lt _), hsrc]; rfl
    by_cases hbad_s : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || bm_s) = true
    · have hbad_prop : v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_s
        rcases hbad_s with (h0 | h1) | hm
        · exact Or.inl (by rw [← hsrc, h0]; rfl)
        · exact Or.inr (Or.inl (by rw [← hsrc, h1]; rfl))
        · exact Or.inr (Or.inr (by rw [← hmc_s_iff]; exact hm))
      refine ⟨host, none, ?_, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, ?_⟩
      · unfold v6.report
        exact v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (v6_if_t hbad_s)))
      · rcases hbad_prop with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · have hs_nz : fixed.source ≠ 0#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nl : fixed.source ≠ 1#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nm_b : bm_s = false := by
        cases h : bm_s
        · rfl
        · exact absurd (by simp [h]) hbad_s
      have hs_nm : multicast6 (natBytes 16 fixed.source.val) = false := by rw [← hbm_sv]; exact hs_nm_b
      have hvs_nz : v6Src (wire inv0.val) ≠ 0 := fun h => hs_nz (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nl : v6Src (wire inv0.val) ≠ 1 := fun h => hs_nl (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nm : v6IsMulticast (v6Src (wire inv0.val)) = false := by rw [← hmc_s_iff]; exact hs_nm_b
      obtain ⟨bm_d, hbm_d, hbm_dv⟩ := ok_of_spec (multicast_spec fixed.destination)
      have hmc_d_iff : bm_d = v6IsMulticast (v6Dst (wire inv0.val)) := by
        rw [hbm_dv, multicast6_natBytes fixed.destination.val (u128_lt _), hdst]; rfl
      have hdst_nl_u : fixed.destination ≠ 1#u128 := fun h => hdst_nl (by rw [← hdst, h]; rfl)
      have hdst_bv : fixed.destination.bv = BitVec.ofNat 128 (v6Dst (wire inv0.val)) := by
        rw [← hdst]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
      have hcond_eq : ∀ (isUni : Bool),
          (((bm_d || !isUni) && !rep.group) = true ↔
            ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ isUni = false) ∧ rep.group = false)) := by
        intro isUni; rw [← hmc_d_iff]; cases bm_d <;> cases isUni <;> cases rep.group <;> simp
      have hrun_inner : ∀ (isUni : Bool),
          (isUni = true ↔ cast = .Unicast) →
          (if (bm_d || !isUni) && !rep.group then ok host
           else do
            let b2 ← v6.Host.own6 mem host fixed.destination
            if b2 then
              let o1 ← Host.next_hop6 mem host fixed.source
              let b3 := core.option.Option.is_none o1
              if b3 then ok host
              else if host.icmp.len >= host.icmp.count then ok host
              else do
                let (b4, l) ← icmp.Limit.take host.limit now
                if b4 then do
                  let i ← v6.MTU_MIN - v6.HEADER
                  let room ← i - 8#usize
                  let first ← v6.cut inv0 room
                  let s1 ← Array.index_usize invoking 1#usize
                  let i1 := Slice.len first
                  let i2 ← room - i1
                  let second ← v6.cut s1 i2
                  let s2 ← Array.index_usize invoking 2#usize
                  let i3 := Slice.len first
                  let i4 ← room - i3
                  let i5 := Slice.len second
                  let i6 ← i4 - i5
                  let third ← v6.cut s2 i6
                  v6.send mem { host with limit := l } (fixed.source, fixed.destination) rep.error
                    (Array.make 3#usize [first, second, third]) room
                else ok { host with limit := l }
            else if host.v6_len > 0#usize then
              let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
              let c0 ← Slice.index_usize s1 0#usize
              let o1 ← Host.next_hop6 mem host fixed.source
              let b3 := core.option.Option.is_none o1
              if b3 then ok host
              else if host.icmp.len >= host.icmp.count then ok host
              else do
                let (b4, l) ← icmp.Limit.take host.limit now
                if b4 then do
                  let i ← v6.MTU_MIN - v6.HEADER
                  let room ← i - 8#usize
                  let first ← v6.cut inv0 room
                  let s2 ← Array.index_usize invoking 1#usize
                  let i1 := Slice.len first
                  let i2 ← room - i1
                  let second ← v6.cut s2 i2
                  let s3 ← Array.index_usize invoking 2#usize
                  let i3 := Slice.len first
                  let i4 ← room - i3
                  let i5 := Slice.len second
                  let i6 ← i4 - i5
                  let third ← v6.cut s3 i6
                  v6.send mem { host with limit := l } (fixed.source, c0.address) rep.error
                    (Array.make 3#usize [first, second, third]) room
                else ok { host with limit := l }
            else ok host) = v6.report mem host now cast invoking rep →
          ∃ (h' : _) (owe : Option StackBoundary.Frame),
            v6.report mem host now cast invoking rep = ok h' ∧
            HostSameCore host h' ∧
            h'.limit.last.val ≤ max host.limit.last.val now.val ∧
            Owes mem h'.icmp (q.owed ++ owe.toList) ∧
            h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
            LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
            match owe with
            | none =>
                v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
                ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
                (e6 = [] ∧ h' = host) ∨
                (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of c.gateway6 e6 src_ = none ∧ h' = host ∧
                  v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
                  ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
                  ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
                    ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                      from_.val = v6Dst (wire inv0.val))) ∨
                (host.icmp.len.val = host.icmp.count.val ∧ h' = host) ∨
                ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
            | some f =>
                v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
                v6IsMulticast (v6Src (wire inv0.val)) = false ∧
                ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
                Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
                f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
                v6Dst f.bytes = v6Src (wire inv0.val) ∧
                OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
                Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
                ∃ pk x,
                  (match rep.error with
                   | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
                   | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
                   | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
                   | _ => False) ∧
                  (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
                  Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
                  pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
                  Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
        intro isUni hisUni hrep_eq
        by_cases hgrp : ((bm_d || !isUni) && !rep.group) = true
        · rw [v6_if_t hgrp] at hrep_eq
          obtain ⟨hmc_or, hrgf⟩ := (hcond_eq isUni).mp hgrp
          have hgrp_c : (v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false :=
            ⟨hmc_or.imp id (fun h hf => by rw [hisUni.mpr hf] at h; cases h), hrgf⟩
          exact ⟨host, none, hrep_eq.symm, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
            by simpa using hlim, Or.inr (Or.inr (Or.inr (Or.inl hgrp_c)))⟩
        · rw [v6_if_f hgrp] at hrep_eq
          have hallow : (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true := by
            by_cases hrg : rep.group = true
            · exact Or.inr hrg
            · have hrgf : rep.group = false := Bool.eq_false_iff.mpr hrg
              have hnf := mt (hcond_eq isUni).mpr hgrp
              cases hmd : v6IsMulticast (v6Dst (wire inv0.val))
              · cases hi : isUni
                · exfalso; exact hnf ⟨Or.inr hi, hrgf⟩
                · exact Or.inl ⟨rfl, hisUni.mp hi⟩
              · exfalso; exact hnf ⟨Or.inl hmd, hrgf⟩
          obtain ⟨h', owe, hinner, hcore', hlast', howes', hcnt', hsz', hlim', hpost⟩ :=
            v6_report_inner_spec_3 mem c e4 e6 g4 g6 host q now hml hcfg hok haddr6 hr6
              howes hsz_ge hadd_cap hlim hmono inv0 inv1 inv2 fixed hs_nz hs_nl hs_nm hdst_nl_u rep hrep_msg
          refine ⟨h', owe, hrep_eq.symm.trans hinner, hcore', hlast', howes', hcnt', hsz', hlim', ?_⟩
          cases owe with
          | none =>
            rcases hpost with h1 | ⟨h2, hheq, from_, hfe, hfu⟩ | h3 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨fixed.source, hsrc, h2, hheq, hvs_nz, hvs_nl, hvs_nm, hallow, from_, hfe, fun hu => ?_⟩)))))
              rw [← hdst_bv] at hu; rw [hfu hu, hdst]
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
          | some f =>
            rw [hsrc, hdst_bv] at hpost
            exact ⟨hvs_nz, hvs_nl, hvs_nm, hallow, hpost⟩
      cases cast with
      | Unicast =>
        refine hrun_inner true (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Multicast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Broadcast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm

/-- Single-slice corollary of `v6_report_spec_3`. -/
theorem v6_report_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      v6.report mem host now cast (Array.make 3#usize [inv0, emp, emp]) rep = ok h' ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6 = [] ∧ h' = host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of c.gateway6 e6 src_ = none ∧ h' = host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (host.icmp.len.val = host.icmp.count.val ∧ h' = host) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
          v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = v6Src (wire inv0.val) ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf host) f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv ((wire inv0.val).take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro emp
  have hemp_v : emp.val = [] := rfl
  simpa only [hemp_v, List.append_nil] using
    v6_report_spec_3 mem c e4 e6 g4 g6 host q now cast hml hcfg hok haddr6 hr6 howes hsz_ge hadd_cap
      hlim hmono inv0 emp emp h40 hv6 hdst_nl rep hrep_msg

/-! ## `v6.parameter` (100% unconditional Parameter Problem refinement) -/

theorem v6_fixed_header_prefix (b : Bytes) (n : Nat) (h40 : 40 ≤ n) (hle : n ≤ b.length) :
    v6Version (b.take n) = v6Version b ∧
    v6Src (b.take n) = v6Src b ∧
    v6Dst (b.take n) = v6Dst b ∧
    v6NextHeader (b.take n) = v6NextHeader b ∧
    v6PayloadLength (b.take n) = v6PayloadLength b := by
  have hb : ∀ i < 40, byteAt (b.take n) i = byteAt b i := fun i hi => by
    unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
  have hbe : ∀ off len, off + len ≤ 40 → beNat (b.take n) off len = beNat b off len := fun off len h => by
    unfold beNat; apply List.foldl_ext; intro acc k hk
    have hk' := List.mem_range.mp hk; rw [hb (off + k) (by omega)]
  exact ⟨by unfold v6Version; rw [hb 0 (by omega)],
    by unfold v6Src; exact hbe 8 16 (by omega),
    by unfold v6Dst; exact hbe 24 16 (by omega),
    by unfold v6NextHeader; rw [hb 6 (by omega)],
    by unfold v6PayloadLength be16; exact hbe 4 2 (by omega)⟩

/-- **100% unconditional specification of `v6.parameter`**:
- Uses `packet_payload_len_spec` so `invoking.length = v6ErrorInspectLength (wire p.val)` for all packets (including jumbograms!).
- Either refines `Whole.Step.reject6` preserving `IpInv`, OR (only when `s.host.icmp.len = s.host.icmp.count`) leaves `s.host` untouched. -/
theorem v6_parameter_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hnow_eq : now.val = s.host.now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ h',
      v6.parameter mem s.host now cast p problem = ok h' ∧
      HostSameCore s.host h' ∧
      ((∃ owe q',
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q') ∨
        (h' = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  let a : Ipv6Arrival := ⟨wire p.val, cast != .Unicast, false, false⟩
  have hcast_eq : (cast != .Unicast) = true ↔ cast ≠ .Unicast := by cases cast <;> simp
  have hany_f : (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)) = false := rfl
  have hlg_eq : (⟨wire p.val, cast != .Unicast, (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ : Ipv6Arrival) = a := by
    simp [a, hany_f]
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  obtain ⟨hdst_nl, hdst_nsc0, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire p.val).length < 40 at hlt; rw [wire_length] at hlt; change p.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    obtain ⟨_, _, hfpl, hfnh, _, hfsrc, hfdst⟩ := hfix_spec
    change fixed.payload_length.val = v6PayloadLength (wire p.val) at hfpl
    change fixed.next_header.val = v6NextHeader (wire p.val) at hfnh
    change fixed.source.val = v6Src (wire p.val) at hfsrc
    change fixed.destination.val = v6Dst (wire p.val) at hfdst
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    obtain ⟨pl, hpl_ok, hpl_val, hpl_mj_iff⟩ := ok_of_spec (packet_payload_len_spec p fixed.next_header fixed.payload_length h40 hfnh hfpl)
    have hinv_build : ∃ inv : Slice U8,
        (if fixed.payload_length = 0#u16 then
           if fixed.next_header = 0#u8 then
             if pl = 0#usize then ok p
             else do
               let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
               if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p
           else do
             let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
             if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p
         else do
           let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
           if end_ < Slice.len p then core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ } else ok p) = ok inv ∧
        inv.val = p.val.take (v6ErrorInspectLength (wire p.val)) ∧
        inv.length = v6ErrorInspectLength (wire p.val) := by
      have hsat_branch :
          ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ (v6ValidJumboField (wire p.val)).isNone = true) →
          ∃ inv : Slice U8,
            (do
              let end_ ← lift (core.num.Usize.saturating_add v6.HEADER pl)
              if end_ < Slice.len p then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := end_ }
              else ok p) = ok inv ∧
            inv.val = p.val.take (v6ErrorInspectLength (wire p.val)) ∧
            inv.length = v6ErrorInspectLength (wire p.val) := by
        intro hnmj
        have hinsp_eq : v6ErrorInspectLength (wire p.val) = min p.length (40 + pl.val) := by
          unfold v6ErrorInspectLength; rw [v6_if_f hnmj, wire_length, hpl_val]
        set endU : Usize := core.num.Usize.saturating_add v6.HEADER pl
        have hendU_val : endU.val = min (40 + pl.val) (UScalar.max .Usize) := by
          dsimp only [endU]; rw [h40_hdr, core.num.Usize.saturating_add_val_eq, Nat.min_comm]; rfl
        have hplen_le_max : p.length ≤ UScalar.max .Usize := by scalar_tac
        by_cases hlt : endU < Slice.len p
        · have hlt_v : endU.val < p.length := by scalar_tac
          have hend_eq : endU.val = 40 + pl.val := by omega
          obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
            ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := endU } p (le_of_lt hlt_v))
          dsimp only at hinv_v hinv_l
          have heq_m : endU.val = v6ErrorInspectLength (wire p.val) := by rw [hinsp_eq]; omega
          refine ⟨inv, by simp only [lift, bind_ok, hlt, ↓reduceIte]; exact hinv_ok,
            by rw [hinv_v, heq_m]; simp [List.slice], by rw [hinv_l, heq_m]⟩
        · have hge_v : p.length ≤ endU.val := by scalar_tac
          have heq_m : p.length = v6ErrorInspectLength (wire p.val) := by rw [hinsp_eq]; omega
          refine ⟨p, by simp only [lift, bind_ok, hlt, ↓reduceIte],
            by rw [← heq_m]; exact (List.take_of_length_le (le_refl _)).symm, heq_m⟩
      by_cases h1 : fixed.payload_length = 0#u16
      · by_cases h2 : fixed.next_header = 0#u8
        · by_cases h3 : pl = 0#usize
          · have hmj := hpl_mj_iff.mp ⟨h1, h2, h3⟩
            have hinsp_eq : v6ErrorInspectLength (wire p.val) = p.length := by
              unfold v6ErrorInspectLength; rw [v6_if_t hmj, wire_length]
            refine ⟨p, by simp only [h1, h2, h3, ↓reduceIte],
              by rw [hinsp_eq]; exact (List.take_of_length_le (le_refl _)).symm, hinsp_eq.symm⟩
          · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h3 (hpl_mj_iff.mpr hm).2.2)
            exact ⟨inv, by simp only [h1, h2, h3, ↓reduceIte]; exact hok', hv', hl'⟩
        · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h2 (hpl_mj_iff.mpr hm).2.1)
          exact ⟨inv, by simp only [h1, h2, ↓reduceIte]; exact hok', hv', hl'⟩
      · obtain ⟨inv, hok', hv', hl'⟩ := hsat_branch (fun hm => h1 (hpl_mj_iff.mpr hm).1)
        exact ⟨inv, by simp only [h1, ↓reduceIte]; exact hok', hv', hl'⟩
    obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ := hinv_build
    have hinv_w : wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) := by rw [hinv_v, wire_take]
    have hinsp_ge40 : 40 ≤ v6ErrorInspectLength (wire p.val) := by
      unfold v6ErrorInspectLength; split_ifs
      · rw [wire_length]; exact h40
      · rw [wire_length]; change 40 ≤ min p.length _; omega
    have hinsp_le : v6ErrorInspectLength (wire p.val) ≤ p.length := by
      unfold v6ErrorInspectLength; split_ifs
      · rw [wire_length]
      · rw [wire_length]; exact Nat.min_le_left _ _
    have hinv_40 : 40 ≤ inv.length := by omega
    obtain ⟨hinv_v6, hinv_src, hinv_dst, hinv_nh, _⟩ :=
      v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) hinsp_ge40 (by simpa [wire_length] using hinsp_le)
    rw [← hinv_w] at hinv_v6 hinv_src hinv_dst hinv_nh
    obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper inv fixed.next_header v6.HEADER (inv.length + 1) (by omega))
    have hqu_eq : quotedUpper (inv.length + 1) (wire inv.val) fixed.next_header.val v6.HEADER.val =
        chainUpperAt (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := by
      rw [h40_hdr, show (40#usize : Usize).val = 40 from rfl, hfnh]
      have hwl : (wire inv.val).length = inv.length := wire_length inv.val
      rw [quotedUpper_eq_chainUpperAt (wire inv.val) (inv.length + 1) (v6NextHeader (wire p.val)) 40 (by omega) (by omega)]
      congr 1; rw [hinv_w]; unfold slice; rw [List.drop_take]
    have hqu_eq' : quotedUpper (inv.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) inv.val)
        fixed.next_header.val v6.HEADER.val =
        chainUpperAt (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := hqu_eq
    rw [hqu_eq'] at hou_eq
    have hex_eq : (Icmp6Cause.headerError err).multicastException = problem.group := by
      cases hg : problem.group
      · unfold Icmp6Cause.multicastException
        cases he : err with
        | optionUnrecognized pos act =>
          by_cases h2 : act = 2
          · subst h2; exfalso; have := hgrp_iff.mpr ⟨pos, he⟩; rw [hg] at this; cases this
          · simp [h2]
        | _ => rfl
      · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hg; rfl
    have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
      intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
      exact le_trans (hinv.limit.2.1 x hx) hmono
    have hrl_past : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := hinv.limit.2.2.1
    have hcode_bv : BitVec.ofNat 8 problem.code.val = problem.code.bv :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt problem.code)])
    have hptr_bv : BitVec.ofNat 32 problem.pointer.val = problem.pointer.bv :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt problem.pointer)])
    have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) (.headerError err)
        (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) := by
      refine ⟨herr, ?_⟩; rw [hrep_eq]; exact ⟨(wire inv.val).take 1232, by rw [hcode_bv, hptr_bv]⟩
    have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
      unfold Icmp6Quote ipv6MinMtu; rw [hinv_w]; exact ⟨by omega, rfl⟩
    -- Helper to emit `owe = none` when forbidden, optional, rate-limited, no own6, or no route:
    have hnone_step : ∀ (h' : _) (hpar : v6.parameter mem s.host now cast p problem = ok h')
        (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
        (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count) (hsz' : h'.icmp.size = s.host.icmp.size)
        (hlim' : LimitInv h'.limit q.errors6),
        (err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent ∨
         Icmp6ErrorForbidden a (Icmp6Cause.headerError err).multicastException ∨
         ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∨
         e6 = [] ∨
         (∃ f, Reject6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err (some f) ∧
           ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 f.bytes) hop)) →
        ∃ h'_, v6.parameter mem s.host now cast p problem = ok h'_ ∧
          HostSameCore s.host h'_ ∧
          ((∃ owe q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h'_ } q') ∨
          (h'_ = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro h' hpar hcore' hlast howes' hcnt' hsz' hlim' hwhy
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.reject6 now.val (wire p.val) (cast != .Unicast) err none) q := by
        refine ⟨?_, by cases q; simp [Whole.State.owe]⟩
        rcases hwhy with hopt | hforb | hrl | he6nil | hnoroute
        · left; refine ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg_eq]; exact Or.inl (not_not.mpr hopt)
        · left; refine ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg_eq]; exact Or.inr (Or.inl hforb)
        · left; refine ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
          rw [hlg_eq]; exact Or.inr (Or.inr (by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl))
        · right; refine ⟨rfl, haddr, Or.inl ?_⟩
          rintro ⟨addr, hown⟩; simp only [nodeAddresses] at hown; rw [hostOf_own6, he6nil] at hown; cases hown
        · right; exact ⟨rfl, haddr, Or.inr hnoroute⟩
      have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
      have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl howes' hcnt' hsz'
        (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) hlim' hlimNow'
      exact ⟨h', hpar, hcore', Or.inl ⟨none, q, hstep, hinv'⟩⟩
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    let rep : v6.Report6 := { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group }
    -- Helper when `v6.parameter` falls through to `v6.report` (knowing `¬ carriesIcmp6ErrorOrRedirect a`):
    have hcall_report : ¬ carriesIcmp6ErrorOrRedirect a →
        v6.parameter mem s.host now cast p problem =
          v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep →
        ∃ h', v6.parameter mem s.host now cast p problem = ok h' ∧
          HostSameCore s.host h' ∧
          ((∃ owe q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h' } q') ∨
          (h' = s.host ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro hncar hpar_eq
      obtain ⟨h', owe, hrep_ok, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
        v6_report_spec mem c e4 e6 g4 g6 s.host q now cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
          hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf hinv.limit hmono inv hinv_40 (hinv_v6.trans hv6) (by rw [hinv_dst]; exact hdst_nl)
          rep (Or.inr (Or.inr ⟨problem.code, problem.pointer, hcode_le, rfl⟩))
      rw [← hpar_eq] at hrep_ok
      have hnforb_of_allow :
          v6Src (wire p.val) ≠ 0 → v6Src (wire p.val) ≠ 1 → v6IsMulticast (v6Src (wire p.val)) = false →
          ((v6IsMulticast (v6Dst (wire p.val)) = false ∧ cast = .Unicast) ∨ problem.group = true) →
          ¬ Icmp6ErrorForbidden a (decide (problem.code.bv.toNat = 2 ∧ optionAction (byteAt a.packet problem.pointer.bv.toNat) = 2)) := by
        intro hs_nz hs_nl hs_nm hallow
        unfold Icmp6ErrorForbidden
        rintro (hcar | hsc0 | ⟨hfl, hm_or_lg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
        · exact hncar hcar
        · exact hdst_nsc0 hsc0
        · rcases hallow with ⟨hnm, huni⟩ | hgt
          · rcases hm_or_lg with hm | hlg
            · rw [hnm] at hm; cases hm
            · simp [a, huni] at hlg
          · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hgt
            simp only [Ipv6Error.report, show (2 : Nat) ≥ 2 by omega, ↓reduceIte, ErrorReport.parameterProblem.injEq] at hrep_eq
            obtain ⟨hc2, hp_eq⟩ := hrep_eq
            have hact2 := ipv6HasError_optionUnrec_action _ (wire p.val) pos 2 herr
            have hcode_eq : problem.code.bv.toNat = problem.code.val := rfl
            have hptr_eq : problem.pointer.bv.toNat = problem.pointer.val := rfl
            rw [hcode_eq, hptr_eq, ← hc2, ← hp_eq] at hfl
            change decide (2 = 2 ∧ optionAction (byteAt (wire p.val) pos) = 2) = false at hfl
            rw [hact2] at hfl; simp at hfl
        · exact hs_nz hs0
        · rw [hs_nm] at hsm; cases hsm
        · simp [a] at hany
        · exact hs_nl hs1
      cases owe with
      | none =>
        rw [hinv_src, hinv_dst] at hpost
        rcases hpost with hs0 | hs1 | hsmc | hgrp | ⟨he6n, _⟩ |
          ⟨src_, hsrc_v, hnh_n, _, hs_nz, hs_nl, hs_nm, hallow, from_, ⟨ef, hef_m, hef_e⟩, hfrom_uni⟩ |
          ⟨hfull, hheq⟩ | hnot_rl
        · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hs0))))))
        · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs1⟩))))))))
        · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsmc)))))))
        · have hgr' : (Icmp6Cause.headerError err).multicastException = false := by rw [hex_eq]; exact hgrp.2
          exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hgr', hgrp.1.imp id (fun h => hcast_eq.mpr h)⟩)))))
        · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inr (Or.inr (Or.inl he6n))))
        · -- No route to `src_` (`hop6Of = none`): build pure witness `f` if rate-limited, else rate-limit branch!
          by_cases hrl : Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
          · let pay := inv.val.take 1232
            have hpay_w : wire pay = (wire inv.val).take 1232 := by simp [pay, wire_take]
            obtain ⟨out_w, pk_w, _, _, _, hsrc_w, hdst_w, htc_w, henc_w, _, _, _, hpsrc_w, hpdst_w, _, hptail_w, hi_w⟩ :=
              v6_build_icmp6_witness c.hop_limit src_ from_ (.V6ParameterProblem problem.code problem.pointer)
                (.parameterProblem problem.code.bv problem.pointer.bv (wire pay)) pay (by simp [pay]) ⟨hcode_le, rfl⟩
            rw [hpay_w] at hi_w
            obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hinv.cfgOk.2.2.2.2.2.2.1 ef hef_m
            rw [hef_e] at hf_nm hf_nz hf_nl
            have hown_from : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast from_.bv := by
              show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
              rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]; exact ⟨ef, hef_m, by rw [hef_e]⟩
            have hsrc_bv : BitVec.ofNat 128 (v6Src out_w) = from_.bv := by
              rw [hsrc_w]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
            have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6))
                (BitVec.ofNat 128 (v6Dst (wire p.val))) (BitVec.ofNat 128 (v6Src out_w)) := by
              rw [hsrc_bv]
              refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
                fun hu => BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_ofNat, show v6Dst (wire p.val) % 2 ^ 128 = v6Dst (wire p.val) from Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 24 16)]
                  exact hfrom_uni hu),
                fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
            have hmay_w : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk_w.header := by
              unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc_w, hpdst_w]
              refine ⟨Or.inl hown_from,
                (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
                (by rw [show src_.bv.toNat = src_.val from rfl, hsrc_v]; exact hs_nz),
                (by rintro ⟨hm, _⟩; rw [show src_.bv.toNat = src_.val from rfl, hsrc_v, hs_nm] at hm; cases hm),
                fun _ => ⟨hf_nl, by rw [show src_.bv.toNat = src_.val from rfl, hsrc_v]; exact hs_nl⟩⟩
            have hdst_bv_w : BitVec.ofNat 128 (v6Dst out_w) = src_.bv := by
              rw [hdst_w]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt _)])
            have hresp_w : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6))
                (nodeAddresses (hostOf c e4 e6 g4 g6)) a (.headerError err) out_w
                (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) :=
              ⟨by simpa [a, wire_length] using h40, hv6, hnforb_of_allow hs_nz hs_nl hs_nm hallow, (fun h => by cases h),
                herr_for, ⟨pk_w, 40, henc_w _, hmay_w, hptail_w, by rw [hsrc_bv, hdst_bv_w]; exact hi_w, hquote⟩,
                by rw [hdst_w, hsrc_v], hsrc_addr⟩
            let f_w : StackBoundary.Frame := ⟨[], out_w, 0⟩
            have hrej_w : Reject6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err (some f_w) := by
              refine ⟨haddr, some (out_w, .parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)),
                ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, rfl, by rw [htc_w]⟩
              rw [hlg_eq]; exact ⟨by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl, hresp_w⟩
            have hnfh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 f_w.bytes) hop := by
              have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 from_.val, natBytes 16 src_.val, 0⟩ := by
                unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hsrc_w, hdst_w, htc_w]
              change ¬ ∃ hop, FirstHop _ _ (Whole.key6 out_w) hop
              rw [hkey_w]
              have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths (natBytes 16 from_.val) src_ 0
              rw [hnh_n] at hfh; exact hfh
            exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨f_w, hrej_w, hnfh⟩))))
          · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
              (Or.inr (Or.inr (Or.inl hrl)))
        · exact ⟨h', hrep_ok, hcore', Or.inr ⟨hheq, hfull⟩⟩
        · exact hnone_step h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
            (Or.inr (Or.inr (Or.inl hnot_rl)))
      | some f =>
        obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
          pk, x, hx_eq, henc, hmay, hexts, htail, hi_enc⟩ := hpost
        rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
        rw [hinv_dst] at hallow hsrc_a
        dsimp only [rep] at hx_eq hallow
        subst hx_eq
        have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
            a (.headerError err) f.bytes (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) :=
          ⟨by simpa [a, wire_length] using h40, hv6, hnforb_of_allow hs_nz hs_nl hs_nm hallow, (fun h => by cases h),
            herr_for, ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, hquote⟩, hfdst_f, hsrc_a⟩
        have hrej : Reject6 (hostOf c e4 e6 g4 g6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err (some f) := by
          refine ⟨haddr, some (f.bytes, .parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)),
            ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, rfl, by rw [hftos, hftc]⟩
          rw [hlg_eq]; exact ⟨by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
        let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ [now.val] }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.reject6 now.val (wire p.val) (cast != .Unicast) err (some f)) q' := ⟨Or.inl hrej, rfl⟩
        have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
        have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl
          (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
          (fun g hg => by
            simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
            rw [hostSameCore_redirOf hcore']
            rcases hg with hg | rfl
            · exact hinv.owedOk g hg
            · exact howed_f) (by simpa [q', Whole.State.owe] using hlim') hlimNow'
        exact ⟨h', hrep_ok, hcore', Or.inl ⟨some f, q', hstep, hinv'⟩⟩
    have hpar_eval_fn : ∀ (o : Option (U8 × Usize)),
        fictionet_proto_ip.ipv6.upper inv fixed.next_header v6.HEADER = ok o →
        v6.parameter mem s.host now cast p problem =
        match o with
        | none => v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
        | some (pr_u, up_u) =>
          if pr_u = 58#u8 then
            if up_u < Slice.len inv then
              do let b_up ← Slice.index_usize inv up_u
                 if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
                 else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
            else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
          else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep := by
      intro o ho_ok
      unfold v6.parameter
      rw [hfix_ok, bind_ok]; dsimp only
      rw [hpl_ok, bind_ok, hinv_ok, bind_ok, ho_ok, bind_ok]
      cases o with
      | none => simp [lift, bind_ok, emp, rep]
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        dsimp only
        by_cases h58 : pr_u = 58#u8
        · subst h58; rw [v6_if_t rfl]
          change (if up_u < Slice.len inv then do
              let i4 ← inv.index_usize up_u
              if (decide (i4 < 128#u8) || decide (i4 = 137#u8)) = true then ok s.host
              else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep
            else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                    v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          by_cases hlt_up : up_u < Slice.len inv
          · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
            by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [hb, lift, bind_ok, emp, rep]
          · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, emp, rep]
        · rw [v6_if_f h58]
          change (match pr_u with
            | UScalar.mk (58#8) => _
            | _ => do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          split
          · exact absurd rfl h58
          · simp [lift, bind_ok, emp, rep]
    have hpar_eval := hpar_eval_fn ou hou_ok
    cases ou with
    | none =>
      have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by rintro ⟨off, hcu, _⟩; rw [hcu] at hou_eq; cases hou_eq
      exact hcall_report hncar hpar_eval
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩
      dsimp only at hpar_eval
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [v6_if_t rfl] at hpar_eval
        by_cases hlt_up : up_u < Slice.len inv
        · rw [v6_if_t hlt_up] at hpar_eval
          have hlt_v : up_u.val < inv.length := by scalar_tac
          obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec inv up_u hlt_v)
          rw [hb_ok, bind_ok] at hpar_eval
          have hb_byte : b_up.val = byteAt (wire p.val) up_u.val := by
            have h1 : (wire inv.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
              unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
            have h2 : byteAt (wire inv.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
            rw [← h2, hinv_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
          by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
          · have hinv_le_all : inv.length ≤ v6ErrorInspectLength (wire p.val) ∧ inv.length ≤ p.length := by
              have h1 := congrArg List.length hinv_w
              rw [wire_length, List.length_take, wire_length] at h1; omega
            have hcar : carriesIcmp6ErrorOrRedirect a := by
              refine ⟨up_u.val, hou_eq.symm, Nat.lt_of_lt_of_le hlt_v hinv_le_all.1,
                by change up_u.val < (wire p.val).length; rw [wire_length]; exact Nat.lt_of_lt_of_le hlt_v hinv_le_all.2, ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
              rw [← hb_byte]
              rcases hcond_i with hlt128 | h137
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (by rw [h137]; rfl)
            rw [v6_if_t hcond_i] at hpar_eval
            exact hnone_step s.host hpar_eval (hostSameCore_refl s.host) (le_max_left _ _)
              hinv.owed rfl rfl hinv.limit (Or.inr (Or.inl (Or.inl hcar)))
          · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
              rintro ⟨off, hcu, _, _, hb_bad⟩
              rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
              obtain ⟨_, rfl⟩ := hcu; rw [← hb_byte] at hb_bad
              apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hb_bad with h1 | h2
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (UScalar.eq_of_val_eq h2)
            rw [v6_if_f hcond_i] at hpar_eval
            exact hcall_report hncar hpar_eval
        · have hge_v : inv.length ≤ up_u.val := by scalar_tac
          have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
            rintro ⟨off, hcu, hlt_off, _, _⟩
            rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, rfl⟩ := hcu; change up_u.val < v6ErrorInspectLength (wire p.val) at hlt_off; omega
          rw [v6_if_f hlt_up] at hpar_eval
          exact hcall_report hncar hpar_eval
      · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
          rintro ⟨off, hcu, _, _, _⟩
          rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
          exact h58 (UScalar.eq_of_val_eq hcu.1)
        rw [v6_if_f h58] at hpar_eval
        exact hcall_report hncar hpar_eval

end IpLayerV6
