import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns
import StackProofs.Top.Glue.PollConfiguredIpStart

/-! # Native `v4.timed_out` silence binding, strong-to-native adapters, and floor separation

1. Binds `Expire4NativeSilence` directly to the actual translated native
   `fictionet_layer_ip.v4.timed_out` return (`v4_timed_out_eq_host_of_oversize_quote`,
   `v4_timed_out_eq_host_of_expire4NativeSilence`, and
   `ipNativeEvolvedStep_configuredExpire4_of_native_v4_timed_out`) with zero
   `routes4_len = 0` or `576` premise.
2. Provides unconditional strong-to-native adapters preserving existing callers
   of the strict `576+` relation (`IpEvolvedAt.toNative`, `IpEvolvedRel.toNative`,
   `IpNativeEvolvedRel.toEvolved_of_ge_576`, `IpNativeEvolvedRel.iff_strict_of_ge_576`,
   `IpNativeEvolvedRel.of_ipRelHosts`).
3. Explicitly separates native 68-byte floor readbacks (`IpNativeEvolvedRel.device_mtu_floor_68`)
   from constructor-evidenced 576-byte readbacks (`IpNativeEvolvedRel.device_mtu_floor_of_576`,
   leaving strict `IpEvolvedRel.device_mtu_floor` untouched on the strict relation),
   while proving unconditional `egressMtu`, `now_below_max`, `snoc_normal`, `snoc_age`,
   and `set_acquiring4_step` / `ipNativeEvolvedRel_acquireStep` over `68..65535`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Direct binding of `Expire4NativeSilence` to native `v4.timed_out` -/

section NativeTimedOutBinding

/-- **Actual native `v4.timed_out` silent-return theorem** (zero static-route or
576-byte assumption): whenever the active slot's ICMPv4 quote length
`slot.head.val + min slot.zero.val 8` plus the 28-byte outer IPv4+ICMP header
exceeds `host.config.mtu.val`, every successful `v4.timed_out` return leaves
`host` completely unchanged (`h' = host`). -/
theorem v4_timed_out_eq_host_of_oversize_quote {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (atIdx : Usize) (now : U64) (slot : reasm.Slot)
    (hSlot : reasm.Reassembly.slot mem gathered atIdx = ok slot)
    (hOver : host.config.mtu.val < 28 + (slot.head.val + min slot.zero.val 8))
    (hRun : v4.timed_out mem host gathered atIdx now = ok h') :
    h' = host := by
  unfold v4.timed_out at hRun
  rw [hSlot, bind_ok] at hRun
  cases hcast : slot.cast with
  | Multicast =>
    simp only [hcast, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun
    exact hRun.symm
  | Broadcast =>
    simp only [hcast, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun
    exact hRun.symm
  | Unicast =>
    simp only [hcast, bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at hRun
    by_cases hbad : ((slot.head < v4.HEADER) || (slot.head > 60#usize)) = true
    · simp only [hbad, ↓reduceIte, ok.injEq] at hRun; exact hRun.symm
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hRun
      have hHeadLe60 : slot.head.val ≤ 60 := by
        by_contra hgt
        have h60 : (60#usize : Usize).val = 60 := rfl
        have hgtU : slot.head > 60#usize := by show (60#usize : Usize).val < slot.head.val; omega
        exact hbad (by simp [hgtU])
      obtain ⟨unit, _, hRun⟩ := Library.bind_ok_inv hRun
      by_cases hshort : Slice.len unit < slot.head
      · simp only [hshort, ↓reduceIte, ok.injEq] at hRun; exact hRun.symm
      · simp only [hshort, ↓reduceIte] at hRun
        obtain ⟨qlen, hqlen, hRun⟩ := Library.bind_ok_inv hRun
        have hqlenVal : qlen.val = min slot.zero.val 8 := by
          by_cases hlt : slot.zero < 8#usize
          · simp only [hlt, ↓reduceIte, ok.injEq] at hqlen
            subst hqlen; have : slot.zero.val < 8 := hlt; omega
          · simp only [hlt, ↓reduceIte, ok.injEq] at hqlen
            subst hqlen; have : ¬ slot.zero.val < 8 := hlt; show 8 = min slot.zero.val 8; omega
        obtain ⟨total, htot, hRun⟩ := Library.bind_ok_inv hRun
        have htotVal : total.val = slot.head.val + min slot.zero.val 8 := by
          obtain ⟨t', ht', ht'v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := slot.head) (y := qlen) (by scalar_tac))
          have htEq : total = t' := Result.ok_injective (htot.symm.trans ht')
          subst htEq; omega
        obtain ⟨⟨s, back0⟩, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨s1, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨s2, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨⟨s3, back1⟩, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨s4, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨s5, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨quote, hquote, hRun⟩ := Library.bind_ok_inv hRun
        have hqLen : quote.length = total.val := by
          obtain ⟨q', hq', -, hq'l⟩ := Library.ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total }
              (back1 s5).to_slice (by
                show total.val ≤ (back1 s5).to_slice.length
                simp [Array.to_slice, Slice.length]; omega))
          have hqArr : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (back1 s5) { «end» := total } = ok q' := hq'
          have hqEq : quote = q' := Result.ok_injective (hquote.symm.trans hqArr)
          subst hqEq; simpa [Slice.length] using hq'l
        have hFit : 28 + quote.length ≤ Usize.max := by
          have : 96 ≤ Usize.max := by scalar_tac
          omega
        have hOverQ : host.config.mtu.val < 28 + quote.length := by omega
        obtain ⟨src, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨dst, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨ac, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨b1, _, hRun⟩ := Library.bind_ok_inv hRun
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; exact hRun.symm
        | true =>
          simp only [↓reduceIte] at hRun
          by_cases hicmp : slot.key.protocol = v4.ICMP
          · simp only [hicmp, ↓reduceIte] at hRun
            obtain ⟨s6, _, hRun⟩ := Library.bind_ok_inv hRun
            obtain ⟨b2, _, hRun⟩ := Library.bind_ok_inv hRun
            cases b2 with
            | true => simp only [↓reduceIte, ok.injEq] at hRun; exact hRun.symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hRun
              obtain ⟨from_, _, hRun⟩ := Library.bind_ok_inv hRun
              rw [v4_send_drops_oversize_quote mem host (from_, src)
                (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote hFit hOverQ,
                ok.injEq] at hRun
              exact hRun.symm
          · simp only [hicmp, ↓reduceIte] at hRun
            obtain ⟨from_, _, hRun⟩ := Library.bind_ok_inv hRun
            rw [v4_send_drops_oversize_quote mem host (from_, src)
              (fictionet_proto_ip.icmp.Message.V4TimeExceeded 1#u8) quote hFit hOverQ,
              ok.injEq] at hRun
            exact hRun.symm

/-- Direct binding from `Expire4NativeSilence c₀ z` to the actual native
`v4.timed_out` return whenever `slot.head` and `slot.zero` record `z.invoking`'s
header and offset-zero payload lengths (matching `ReasmInv`). -/
theorem v4_timed_out_eq_host_of_expire4NativeSilence {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (atIdx : Usize) (now : U64) (slot : reasm.Slot) (c₀ : Config) (z : Zero)
    (hCfg : host.config = c₀)
    (hSlot : reasm.Reassembly.slot mem gathered atIdx = ok slot)
    (hHead : slot.head.val = v4HeaderLen z.invoking)
    (hInvGe : v4HeaderLen z.invoking ≤ z.invoking.length)
    (hZero : min slot.zero.val 8 = min (z.invoking.length - v4HeaderLen z.invoking) 8)
    (hSil : Expire4NativeSilence c₀ z)
    (hRun : v4.timed_out mem host gathered atIdx now = ok h') :
    h' = host := by
  have hTakeLen : (z.invoking.take (v4HeaderLen z.invoking + 8)).length =
      slot.head.val + min slot.zero.val 8 := by
    rw [List.length_take, hHead, hZero]; omega
  have hOver : host.config.mtu.val < 28 + (slot.head.val + min slot.zero.val 8) := by
    rw [hCfg, ← hTakeLen]; exact hSil
  exact v4_timed_out_eq_host_of_oversize_quote mem host h' gathered atIdx now slot hSlot hOver hRun

/-- End-to-end binding of the actual native `v4.timed_out` silent return under
`Expire4NativeSilence c₀ z` directly to the `.configuredExpire4 now k []` step
of `IpNativeEvolvedStep`. -/
theorem ipNativeEvolvedStep_configuredExpire4_of_native_v4_timed_out {R MB : Usize}
    {c₀ : Config}
    {s : StackDriven.IpState R MB} {h' : StackHost R MB}
    {atIdx : Usize} {nowU : U64} {slot : reasm.Slot}
    {st : IpEvolvedState} {k : Key} {r : Reassembly} {z : Zero}
    (hCfgMtu : s.host.config.mtu = c₀.mtu)
    (hSlot : reasm.Reassembly.slot (ipMem R MB) s.reasm atIdx = ok slot)
    (hHead : slot.head.val = v4HeaderLen z.invoking)
    (hInvGe : v4HeaderLen z.invoking ≤ z.invoking.length)
    (hZero : min slot.zero.val 8 = min (z.invoking.length - v4HeaderLen z.invoking) 8)
    (hSil : Expire4NativeSilence c₀ z)
    (hRun : v4.timed_out (ipMem R MB) s.host s.reasm atIdx nowU = ok h')
    (hMem : (k, r) ∈ st.q.reasm) (hV4 : ∃ src dst pr id, k = .v4 src dst pr id)
    (hDue : r.deadline ≤ nowU.val) (hUnf : ¬ ∃ n z', Finished r n z')
    (hRz : r.zero = some z) :
    h' = s.host ∧
    IpNativeEvolvedStep c₀ st (.configuredExpire4 nowU.val k [])
      { st with q := { st.q with
        owed := st.q.owed ++ []
        reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
        held := if st.q.held = some k then none else st.q.held } } := by
  have hSilHost : Expire4NativeSilence s.host.config z := by
    unfold Expire4NativeSilence at hSil ⊢; rw [hCfgMtu]; exact hSil
  refine ⟨v4_timed_out_eq_host_of_expire4NativeSilence (ipMem R MB) s.host h' s.reasm atIdx nowU
    slot s.host.config z rfl hSlot hHead hInvGe hZero hSilHost hRun,
    ⟨r, hMem, hV4, hDue, hUnf,
      Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨z, hRz, Or.inr (Or.inl hSil)⟩))⟩, rfl⟩⟩

end NativeTimedOutBinding

/-! ## Section 2: Proved strong-to-native adapters and explicit floor separation -/

section StrongToNativeAdapters

variable {R MB : Usize}

/-- Unconditional strong-to-native state adapter: every strict `IpEvolvedAt`
(which implies `576 ≤ c₀.mtu.val`, hence `96 ≤ c₀.mtu.val`) embeds into
`IpNativeEvolvedAt` with identical log, history, clock, and state. -/
theorem IpEvolvedAt.toNative
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st where
  cfgBase := atSt.cfgBase
  addrs4Eq := atSt.addrs4Eq
  routes4Eq := atSt.routes4Eq
  routes6Eq := atSt.routes6Eq
  runs := ipEvolvedRuns_toNative atSt.runs
  inv := atSt.inv.toNative
  v6_entries := atSt.v6_entries
  kept := ipNativeEvolved_kept_of_evolved atSt.kept
  now_eq := by rw [ipNativeEvolved_latest_eq_evolved]; exact atSt.now_eq
  aged := atSt.aged

/-- Unconditional strong-to-native relation adapter preserving every existing
strict `IpEvolvedRel` caller on `IpNativeEvolvedRel`. -/
theorem IpEvolvedRel.toNative
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt.toNative⟩

/-- Converse native-to-strict adapter given explicit `576 ≤ c₀.mtu.val` evidence. -/
theorem IpNativeEvolvedRel.toEvolved_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (h576 : 576 ≤ c₀.mtu.val) :
    IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt.toEvolved (Or.inl h576)⟩

/-- Exact equivalence between the native relation (`IpNativeEvolvedRel`) and the
strict `576+` relation (`IpEvolvedRel`) whenever `576 ≤ c₀.mtu.val`. -/
theorem IpNativeEvolvedRel.iff_strict_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (h576 : 576 ≤ c₀.mtu.val) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h ↔
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h :=
  ⟨fun r => r.toEvolved_of_ge_576 h576, fun r => r.toNative⟩

/-- Embed every frozen `Ip.build` / `IpRelHosts` state into `IpNativeEvolvedRel`. -/
theorem IpNativeEvolvedRel.of_ipRelHosts
    {H : Whole.Hosts} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List Whole.Ev}
    {h : List IpEv} (hH : HostsOf H c₀ e4₀ g4 g6) (hlb : H.loopback₀ = c₀.loopback)
    (hto : H.timeout4₀ = c₀.reassembly_timeout_ms.val)
    (hgw₀ : H.gateway4₀ = RfcFormIpReading.ipGateway4 c₀.gateway4)
    (hlbc : s.host.config.loopback = c₀.loopback)
    (htoc : s.host.config.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (setting : s.host.config.any_ip = c₀.any_ip)
    (rel : IpRelHosts (ipMem R MB) H c₀ e4₀ g4 g6 ctor s l h)
    (quiet : ∀ e ∈ l, ¬ e.SetsHost) :
    IpNativeEvolvedRel c₀ e4₀ g4 g6 H.six₀ ctor s (l.map .normal) h :=
  (IpEvolvedRel.of_ipRelHosts hH hlb hto hgw₀ hlbc htoc setting rel quiet).toNative

/-- Explicit native 68-byte link MTU floor readback from `IpNativeEvolvedRel`
(distinct from strict `IpEvolvedRel.device_mtu_floor`, which stays `576` on the
strict relation). -/
theorem IpNativeEvolvedRel.device_mtu_floor_68
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    68 ≤ ip.host.config.mtu.val ∧ ip.host.config.mtu.val ≤ 65535 := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  rw [atIp.inv.cfgEq]
  exact nativeConfigOk_mtu4_ge_68 atIp.inv.cfgOk

/-- Constructor-evidenced 576-byte link MTU floor readback on `IpNativeEvolvedRel`:
retains explicit `576 ≤ c₀.mtu.val` evidence rather than claiming 576 from `68`. -/
theorem IpNativeEvolvedRel.device_mtu_floor_of_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
    (h576 : 576 ≤ c₀.mtu.val) :
    576 ≤ ip.host.config.mtu.val := by
  obtain ⟨c, _, _, _, _, _, atIp⟩ := rel
  have hEq : ip.host.config.mtu = c₀.mtu := by rw [atIp.inv.cfgEq, atIp.cfgBase]
  rw [hEq]; exact h576

/-- Unconditional native egress MTU & payload bounds across `68..65535`. -/
theorem IpNativeEvolvedRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpEgressMtu c₀.mtu ip := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  exact IpEgressMtu.of_nativeInv atIp.inv (by rw [atIp.inv.cfgEq, atIp.cfgBase])

theorem IpNativeEvolvedRel.now_below_max
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.inv.nowBelowMax

theorem IpNativeEvolvedRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.kept

theorem IpNativeEvolvedRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.now_eq

end StrongToNativeAdapters

#print axioms v4_timed_out_eq_host_of_oversize_quote
#print axioms v4_timed_out_eq_host_of_expire4NativeSilence
#print axioms ipNativeEvolvedStep_configuredExpire4_of_native_v4_timed_out
#print axioms IpEvolvedAt.toNative
#print axioms IpEvolvedRel.toNative
#print axioms IpNativeEvolvedRel.toEvolved_of_ge_576
#print axioms IpNativeEvolvedRel.iff_strict_of_ge_576
#print axioms IpNativeEvolvedRel.of_ipRelHosts
#print axioms IpNativeEvolvedRel.device_mtu_floor_68
#print axioms IpNativeEvolvedRel.device_mtu_floor_of_576
#print axioms IpNativeEvolvedRel.egressMtu
#print axioms IpNativeEvolvedRel.now_below_max
#print axioms IpNativeEvolvedRel.kept
#print axioms IpNativeEvolvedRel.clock

end StackGlue.Poll
