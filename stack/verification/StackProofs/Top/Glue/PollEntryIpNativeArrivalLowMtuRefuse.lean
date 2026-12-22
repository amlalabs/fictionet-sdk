import StackProofs.Top.Glue.PollEntryIpNativeArrivalNotices
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps

/-! Low-MTU (`68..575`) native structural invariants and refusal theorems
directly on `IpNativeEvolvedRel`:
- `NativeConfigOk.e6_nil_of_lt_1280`, `IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280`,
  `IpNativeEvolvedInv.data_max_ge_556`, and `NativeConfigOk.liftConfigOk_576`
  capture the exact low-MTU structural facts without weakening `ConfigOk`;
- `v6_own6_false_of_v6_len_zero`, `v6_report_eq_host_of_v6_len_zero`,
  `v6_refused_eq_host_of_v6_len_zero`, and `ipNativeEvolvedRel_refused_v6_of_lt_1280`
  prove complete exact native IPv6 refusal over `68..1279` across arbitrary
  live static routes `r4`/`r6`;
- `v4_report_no_frame_of_oversize_quote` binds sub-96 oversize-quote IPv4 error
  drops in `v4.report` directly to `Whole.HandBack4 ... []`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuRefuse

variable {R MB : Usize}

private theorem low_refuse_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Low-MTU structural invariants (`68 ≤ c.mtu.val < 576`) -/

/-- Whenever `c.mtu.val < 1280`, `NativeConfigOk` forces `e6 = []`. -/
theorem NativeConfigOk.e6_nil_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (h : NativeConfigOk c e4 e6 g4 g6) (hlt : c.mtu.val < 1280) :
    e6 = [] := by
  have hge := h.mtu_ge
  by_cases he : e6 = []
  · exact he
  · simp only [he, ↓reduceIte] at hge; omega

/-- Whenever `c.mtu.val < 1280`, `IpNativeEvolvedInv` forces both `e6 = []` and
`s.host.v6_len = 0#usize`. -/
theorem IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (hlt : c.mtu.val < 1280) :
    e6 = [] ∧ s.host.v6_len = 0#usize := by
  have he6 : e6 = [] := h.cfgOk.e6_nil_of_lt_1280 hlt
  obtain ⟨s6, _, hle, heq⟩ := h.addr6
  have hlen : s.host.v6_len.val = 0 := by
    have h1 := congrArg List.length heq
    rw [he6, List.length_take] at h1
    simp only [Slice.length] at hle
    simp only [List.length_nil] at h1
    omega
  exact ⟨he6, UScalar.eq_of_val_eq hlen⟩

/-- Unconditional RFC 1122 reassembly buffer payload capacity `556 ≤ data_max`
across the entire native `68..65535` range. -/
theorem IpNativeEvolvedInv.data_max_ge_556
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    556 ≤ s.reasm.data_max.val := by
  have := h.data_room_576; omega

/-- Lifting only `c.mtu` to `576#usize` when `c.mtu.val < 576` (so `e6 = []`)
produces a `ConfigOk` witness with identical addresses, groups, hop limit,
timeout, and `any_ip` flags, enabling reuse of MTU-independent `IpLayer`
addressing lemmas without modifying `ConfigOk`. -/
theorem NativeConfigOk.liftConfigOk_576
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (h : NativeConfigOk c e4 e6 g4 g6) (hlt : c.mtu.val < 576) :
    ConfigOk { c with mtu := 576#usize } e4 e6 g4 g6 where
  mtu_ge := by
    have he6 := h.e6_nil_of_lt_1280 (by omega)
    simp [he6]
  mtu_le := by show (576#usize : Usize).val ≤ 65535; decide
  hop_limit_pos := h.hop_limit_pos
  reassembly_timeout_pos := h.reassembly_timeout_pos
  addrs4_ok := h.addrs4_ok
  addrs6_ok := h.addrs6_ok
  groups4_ok := h.groups4_ok
  groups6_ok := fun g inside => by have := (h.groups6_ok g inside).2.2.2; omega

theorem hostOf_with_mtu_addressed4 (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (p : List UInt8) (lc : StackBoundary.LinkCast) :
    Addressed4 (hostOf { c with mtu := m } e4 e6 g4 g6) p lc ↔
      Addressed4 (hostOf c e4 e6 g4 g6) p lc := by
  rfl

theorem hostOf_with_mtu_addressed6 (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (p : List UInt8) :
    Addressed6 (hostOf { c with mtu := m } e4 e6 g4 g6) p ↔
      Addressed6 (hostOf c e4 e6 g4 g6) p := by
  rfl

/-! ## Section 2: Exact low-MTU `v6.report` / `v6.refused` and sub-96 `v4.report` -/

/-- Whenever `host.v6_len = 0#usize`, `v6.Host.own6` returns `ok false`. -/
theorem v6_own6_false_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (d : U128)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.Host.own6 mem host d = ok false := by
  unfold v6.Host.own6
  rw [has6, bind_ok, hZero, v6.Host.own6_loop]
  rfl

/-- Whenever `host.v6_len = 0#usize` (automatic for all `mtu < 1280`, including
the entire `68..575` low-MTU range), `v6.report` always returns `ok host`
unchanged without queueing any ICMPv6 error or touching `host.limit`. -/
theorem v6_report_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (invoking : Array (Slice U8) 3#usize) (rep : v6.Report6)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.report mem host now cast invoking rep = ok host := by
  unfold v6.report
  obtain ⟨s0, hs0, _⟩ := ok_of_spec (Array.index_usize_spec invoking 0#usize (by simp))
  refine low_refuse_bind hs0 ?_
  obtain ⟨ofix, hfix, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C s0)
  refine low_refuse_bind hfix ?_
  cases ofix with
  | none => rfl
  | some fixed =>
    dsimp only
    obtain ⟨b, hb, _⟩ := ok_of_spec (show v6.multicast fixed.source ⦃ _ => True ⦄ by
      unfold v6.multicast; step)
    refine low_refuse_bind hb ?_
    by_cases hsrc : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || b) = true
    · simp only [hsrc, ↓reduceIte]
    · simp only [hsrc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1, _⟩ := ok_of_spec (show v6.multicast fixed.destination ⦃ _ => True ⦄ by
        unfold v6.multicast; step)
      refine low_refuse_bind hb1 ?_
      have hown := v6_own6_false_of_v6_len_zero mem host s6 fixed.destination has6 hZero
      cases cast <;> (
        dsimp only; split
        · rfl
        · refine low_refuse_bind hown ?_
          simp only [Bool.false_eq_true, ↓reduceIte, hZero]
          rfl)

/-- Whenever `host.v6_len = 0#usize`, `v6.refused` always returns `ok host`
unchanged. -/
theorem v6_refused_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.refused mem host now cast p why = ok host := by
  unfold v6.refused
  obtain ⟨dec, hdec, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  refine low_refuse_bind hdec ?_
  cases dec with
  | Err _ => rfl
  | Ok h =>
    dsimp only
    cases htl : h.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ => rfl
    | Upper pr _ =>
      dsimp only
      by_cases h58 : pr = v6.ICMP6
      · simp only [h58, ↓reduceIte]
      · simp only [h58, ↓reduceIte]
        obtain ⟨m, hmean, _, hend_eq, _, _⟩ := hdec_spec
        have hend_eq' : h.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
        have hend_le : h.end.val ≤ p.length := by
          have hcond : (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) := by
            unfold ipv6Meaning at hmean
            by_contra hc
            have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
                (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                  40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
                v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := fun h => hc h.2.1
            rw [ite_eq_right hneg] at hmean; cases hmean
          have hwl : (wire p.val).length = p.length := wire_length p.val
          omega
        obtain ⟨inv, hinv_ok, _, _⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
        simp only [core.slice.index.Slice.index]
        cases why with
        | Protocol =>
          dsimp only
          rw [show lift (UScalar.cast .U32 h.field) = ok (UScalar.cast .U32 h.field) from rfl, bind_ok,
            bind_ok, hinv_ok, bind_ok,
            show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
          exact v6_report_eq_host_of_v6_len_zero mem host s6 now cast _ _ has6 hZero
        | Port =>
          dsimp only
          rw [bind_ok, hinv_ok, bind_ok,
            show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
          exact v6_report_eq_host_of_v6_len_zero mem host s6 now cast _ _ has6 hZero

private theorem ipNativeEvolvedAt_refused_v6_datagram_of_lt_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 1280)
    (h40 : 40 ≤ dg.packet.length) (hv6b : byteAt (wire dg.packet.val) 0 / 16 = 6)
    (hacc0 : ∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire dg.packet.val) pr0 pos0)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let mem := ipMem R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  obtain ⟨_, hv6z⟩ := atSt.inv.e6_nil_and_v6_len_zero_of_lt_1280 (by rw [hMtu]; exact hlt)
  obtain ⟨s6, hs6, _, _⟩ := atSt.inv.addr6
  obtain ⟨pr0, pos0, hacc⟩ := hacc0
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val mem s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by rw [atSt.aged]; exact heff_ge) (le_refl _)
  have href6 : v6.refused mem { s.host with now := eff } eff dg.link dg.packet which =
      ok { s.host with now := eff } :=
    v6_refused_eq_host_of_v6_len_zero mem { s.host with now := eff } s6 eff dg.link dg.packet which hs6 hv6z
  obtain ⟨b0, hb0, hb0v⟩ := slice_idx_ok dg.packet 0#usize 0 rfl (by omega)
  obtain ⟨ver, hver, hverv⟩ := ok_of_spec (show (b0 >>> 4#i32) ⦃ v => v.val = b0.val / 16 ⦄ by
    step as ⟨v, hv, _⟩; rw [hv, Nat.shiftRight_eq_div_pow])
  have hempty : core.slice.Slice.is_empty dg.packet = ok false := by
    obtain ⟨b, hb, hbiff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec dg.packet)
    cases b with | false => exact hb | true => exfalso; have := hbiff.mp rfl; omega
  have hv6Eq : ver = 6#u8 := by
    have hval : ver.val = 6 := by
      have hb0_eq : byteAt (wire dg.packet.val) 0 = b0.val := by
        unfold byteAt wire
        have h0 : 0 < dg.packet.val.length := by simpa [Slice.length] using (show 0 < dg.packet.length by omega)
        simp [List.getElem?_eq_getElem h0, hb0v]
      omega
    exact UScalar.eq_of_val_eq hval
  have hRefRun : (ipTakes R MB).refused s now why = ok { s with host := { s.host with now := eff } } := by
    have hspec : (ipTakes R MB).refused s now why ⦃ res => res = { s with host := { s.host with now := eff } } ⦄ := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      have hr : refusal_of why ⦃ o => o = some (dg, which) ⦄ := by rw [hrefOf]; simp
      have ht : Host.tick mem s.host now ⦃ p => p = (eff, { s.host with now := eff }) ⦄ := by rw [htick_ok]; simp
      have he : core.slice.Slice.is_empty dg.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
      have hb : Slice.index_usize dg.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
      have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
      step with hr as ⟨o, ho⟩; subst ho
      step with ht as ⟨now1, h1, h1e, h2e⟩
      rw [h1e, h2e]
      step with he as ⟨b, hb_eq⟩; subst hb_eq
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with hb as ⟨i, hi_eq⟩; subst hi_eq
      step with hv as ⟨v, hv_eq⟩; subst hv_eq
      rw [hv6Eq]; simp only [↓reduceIte]
      have hc : v6.refused mem { s.host with now := eff } eff dg.link dg.packet which ⦃ x => x = { s.host with now := eff } ⦄ := by
        rw [href6]; simp
      step with hc as ⟨x, hx⟩; rw [hx]
    obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
    exact hres
  have hmono : s.host.limit.last.val / 100 ≤ eff.val / 100 :=
    Nat.div_le_div_right (le_trans atSt.inv.limitLeNow heff_ge)
  have hpast_le : ∀ t ∈ qa.errors6.map (· / 100), t ≤ eff.val / 100 := by
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨x, hx, rfl⟩ := ht
    exact le_trans (hInvA.limit.past_le_last x hx) hmono
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  have hhb : HandBack6 (hostOf c e4 e6 st.groups4 st.groups6) ipChoices eff.val qa.errors6 (wire dg.packet.val)
      (IpLayerV4.castOf dg.link != .unicast) hb none := by
    refine ⟨pr0, pos0, hacc, ?_⟩
    cases which with
    | Protocol =>
      dsimp only [hb]
      exact ⟨.headerError (.nextHeaderUnrecognized 0), none, (fun h => by cases h), (fun _ => ⟨0, rfl⟩),
        ⟨by decide, by decide, hpast_le, hInvA.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
    | Port =>
      dsimp only [hb]
      exact ⟨.portUnreachable, none, (fun _ => rfl), (fun h => by cases h),
        ⟨by decide, by decide, hpast_le, hInvA.limit.rate_limited, Or.inl (fun h => h)⟩, trivial⟩
  have hStepR : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa
      (.handBack6 eff.val (wire dg.packet.val) (IpLayerV4.castOf dg.link) hb none) qa :=
    ⟨Or.inl hhb, by cases qa; simp [Whole.State.owe]⟩
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evr : IpEvolvedEv := .normal (.handBack6 eff.val (wire dg.packet.val) (IpLayerV4.castOf dg.link) hb none)
  have hRunsA := atSt.snoc_normal hStepA (by simp [Whole.Ev.Reconfig])
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInvA.six (hInvA.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInvA.loopback hInvA.timeout4
  have hRunsR : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [eva, evr]) { st with q := qa } := by
    rw [show l ++ [eva, evr] = (l ++ [eva]) ++ [evr] by simp]
    exact .snoc hRunsA ⟨id, qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ qa
      rw [hHostA]; exact hStepR), rfl⟩
  have hRunInitR : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evr]) { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsR
  have hKeptR : Kept r RfcFormIpReading.ipReading (l ++ [eva, evr]) (h ++ [.above (.refusal why)]) :=
    kept_native_evolved_append hRunInitR atSt.kept
      (by simp [ipEvolvedBelow, eva, evr, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
      (by rw [hAbv]; simp [ipEvolvedAbove, eva, evr, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
      (by simp [ipEvolvedUp, eva, evr, Whole.whole, Machines.Rfc.ofSteps, ups])
      (by simp [ipEvolvedDown, eva, evr, Whole.whole, Machines.Rfc.ofSteps, downs])
  have hAtR : r.At (r.clock l now) [eva, evr] := by
    intro x hx tx htx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (change some eff.val = some tx at htx; injection htx with htx; omega)
  exact ⟨{ s with host := { s.host with now := eff } }, [eva, evr], hRefRun,
    ⟨c, e4, e6, r4, r6, { st with q := qa }, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRunsR, inv := hInvA, v6_entries := by rw [hShapeA]; exact atSt.v6_entries, kept := hKeptR
      now_eq := by
        change eff.val = _
        rw [show l ++ [eva, evr] = (l ++ [eva]) ++ [evr] by simp, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ eff.val rfl, latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]; omega
      aged := by rw [hShapeA] }⟩, hAtR,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunInitR hInvA.heldNone (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) hAtR⟩

/-- Complete exact `ipTakes.refused` theorem for IPv6 datagrams and errors on
`IpNativeEvolvedAt` across all `68 ≤ c₀.mtu.val < 1280` (covering the entire
`68..575` low-MTU range) and arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_refused_v6_of_lt_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 1280)
    (htr6 : ∀ pr d, u = .Upward (.Transport pr d) →
      40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
      (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0))
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  rcases hbu with rfl | ⟨pr, dg, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Transport pr dg =>
      obtain ⟨h40, hv6b, hacc0⟩ := htr6 pr dg rfl
      exact ipNativeEvolvedAt_refused_v6_datagram_of_lt_1280 now dg .Protocol
        (.Neither (.Upward (.Transport pr dg))) atSt hlt h40 hv6b hacc0 rfl
        (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
    | Error pr er =>
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf er)
      have hRuns' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
      have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev'])
          (h ++ [.above (.refusal (.Neither (.Upward (.Error pr er))))]) :=
        kept_native_evolved_append hRunInit' atSt.kept
          (by simp [ipEvolvedBelow, ev', Whole.whole, Machines.Rfc.ofSteps, tookBelow])
          (by simp [ipEvolvedAbove, ev', Whole.whole, Machines.Rfc.ofSteps, tookAbove, RfcFormIpReading.ipReading])
          (by simp [ipEvolvedUp, ev', Whole.whole, Machines.Rfc.ofSteps, ups])
          (by simp [ipEvolvedDown, ev', Whole.whole, Machines.Rfc.ofSteps, downs])
      have hAt' : r.At (r.clock l now) [.normal ev'] := fun x hx _ ht' => by
        simp only [List.mem_singleton] at hx; subst hx; cases ht'
      have hRefRun : (ipTakes R MB).refused s now (.Neither (.Upward (.Error pr er))) = ok s := by
        dsimp only [ipTakes]
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of]
      exact ⟨s, [.normal ev'], hRefRun, ⟨c, e4, e6, r4, r6, st, { atSt with
        runs := hRuns', kept := hKept'
        now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
        hAt', ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          hRunInit' atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt'⟩
  · obtain ⟨h40, hv6b, hacc0⟩ := htr6 pr dg rfl
    exact ipNativeEvolvedAt_refused_v6_datagram_of_lt_1280 now dg .Port (.Refused ⟨dg⟩) atSt hlt
      h40 hv6b hacc0 rfl
      (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

/-- Sub-96 IPv4 oversize-quote silent drop in `v4.report`: whenever the outer
header plus ICMPv4 quote `28 + min d.length (h.header_len.val + 8)` exceeds
`host.config.mtu.val`, every successful `v4.report` return leaves the ICMP
queue and all non-`limit4` host fields completely unchanged (matching
`Whole.HandBack4 ... []`). -/
theorem v4_report_no_frame_of_oversize_quote
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8)
    (err : fictionet_proto_ip.icmp.Message)
    (hHeadLe60 : h.header_len.val ≤ 60)
    (hOver : host.config.mtu.val < 28 + min d.length (h.header_len.val + 8))
    (hRun : v4.report mem host now cast h d err = ok h') :
    (h' = host ∨ ∃ l, h' = { host with limit4 := l }) ∧
    h'.icmp = host.icmp ∧ h'.now = host.now ∧
    ∀ cfg st p link why, Whole.HandBack4 cfg st p link why [] := by
  have hdropBranch : ∀ (l : icmp.Limit) (b2 : Bool),
      (if b2 then do
        let i := Slice.len d
        let i1 ← h.header_len + 8#usize
        let quoted ← if i < i1 then ok (Slice.len d) else ok i1
        let s1 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) d { «end» := quoted }
        v4.send mem { host with limit4 := l } (h.destination, h.source) err s1
      else ok { host with limit4 := l }) = ok h' →
      h' = { host with limit4 := l } := by
    intro l b2 hb
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hb; exact hb.symm
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨i1, hi1, hb⟩ := Library.bind_ok_inv hb
      obtain ⟨i1', hi1', hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
      have hi1Eq : i1 = i1' := Result.ok_injective (hi1.symm.trans hi1')
      have hi1Val : i1.val = h.header_len.val + 8 := by rw [hi1Eq]; simpa [show (8#usize : Usize).val = 8 from rfl] using hi1v
      obtain ⟨quoted, hq, hb⟩ := Library.bind_ok_inv hb
      have hqVal : quoted.val = min d.length (h.header_len.val + 8) := by
        by_cases hlt : Slice.len d < i1
        · simp only [hlt, ↓reduceIte, ok.injEq] at hq; subst hq
          have hlt' : d.length < i1.val := by simpa [Slice.len, Slice.length] using hlt
          change d.length = min d.length (h.header_len.val + 8); omega
        · simp only [hlt, ↓reduceIte, ok.injEq] at hq; subst hq
          have hlt' : ¬ d.length < i1.val := by simpa [Slice.len, Slice.length] using hlt
          omega
      obtain ⟨s1, hs1, hb⟩ := Library.bind_ok_inv hb
      have hs1Len : s1.length = quoted.val := by
        obtain ⟨s1', hs1', -, hs1l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := quoted } d (by dsimp only; omega))
        have hs1Eq : s1 = s1' := Result.ok_injective (hs1.symm.trans hs1')
        subst hs1Eq; simpa [Slice.length] using hs1l
      have hFit : 28 + s1.length ≤ Usize.max := by
        have : 96 ≤ Usize.max := by scalar_tac
        omega
      have hOverS : ({ host with limit4 := l } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6).config.mtu.val <
          28 + s1.length := by show host.config.mtu.val < 28 + s1.length; omega
      rw [v4_send_drops_oversize_quote mem { host with limit4 := l } (h.destination, h.source) err s1 hFit hOverS,
        ok.injEq] at hb
      exact hb.symm
  have hres : h' = host ∨ ∃ l, h' = { host with limit4 := l } := by
    unfold v4.report at hRun
    obtain ⟨ac, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨b, _, hRun⟩ := Library.bind_ok_inv hRun
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; exact Or.inl hRun.symm
    | true =>
      simp only [↓reduceIte] at hRun
      by_cases hfo : (h.fragment_offset != 0#u16) = true
      · simp only [hfo, ↓reduceIte, ok.injEq] at hRun; exact Or.inl hRun.symm
      · simp only [hfo, Bool.false_eq_true, ↓reduceIte] at hRun
        by_cases hic : h.protocol = v4.ICMP
        · simp only [hic, ↓reduceIte] at hRun
          obtain ⟨s, _, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨b1, _, hRun⟩ := Library.bind_ok_inv hRun
          cases b1 with
          | true => simp only [↓reduceIte, ok.injEq] at hRun; exact Or.inl hRun.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hRun
            obtain ⟨⟨b2, l⟩, _, hRun⟩ := Library.bind_ok_inv hRun
            exact Or.inr ⟨l, hdropBranch l b2 hRun⟩
        · simp only [hic, ↓reduceIte] at hRun
          obtain ⟨⟨b1, l⟩, _, hRun⟩ := Library.bind_ok_inv hRun
          exact Or.inr ⟨l, hdropBranch l b1 hRun⟩
  refine ⟨hres, ?_, ?_, fun _ _ _ _ _ => Or.inl rfl⟩
  · rcases hres with rfl | ⟨l, rfl⟩ <;> rfl
  · rcases hres with rfl | ⟨l, rfl⟩ <;> rfl

end NativeArrivalLowMtuRefuse

#print axioms NativeConfigOk.e6_nil_of_lt_1280
#print axioms IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280
#print axioms IpNativeEvolvedInv.data_max_ge_556
#print axioms NativeConfigOk.liftConfigOk_576
#print axioms hostOf_with_mtu_addressed4
#print axioms hostOf_with_mtu_addressed6
#print axioms v6_own6_false_of_v6_len_zero
#print axioms v6_report_eq_host_of_v6_len_zero
#print axioms v6_refused_eq_host_of_v6_len_zero
#print axioms ipNativeEvolvedRel_refused_v6_of_lt_1280
#print axioms v4_report_no_frame_of_oversize_quote

end StackGlue.Poll
