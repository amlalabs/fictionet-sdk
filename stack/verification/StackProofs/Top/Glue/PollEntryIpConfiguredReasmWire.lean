import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Step.DropTo
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.LaterClock

/-! Shared configured-IP route semantics, reassembly-coexistence lemmas, and
`IpConfiguredInv` frame helpers factored independently of any full bundle
(`FirstHop4Static`, `NoHop4Static`, `FirstHop6Static`, `NoHop6Static`,
`mergeReasmCfg`, `reasmInv_weaken_cfg`, `IpConfiguredInv.reasm_merged`,
`with_now`, `with_set_now`, `with_limit4`, `with_retry`, `lower_progress`,
`with_owed_sub`, and `unreachable_configured`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RouteSemantics

variable {R MB : Usize}

/-- Live IPv4 next-hop predicate matching native `Host.next_hop4_for_at` against
the installed static route list `r4` at time `now` (using the shared
`LongestPrefixRoute4` + `hop4WithStatic` vocabulary). -/
def FirstHop4Static (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (now : U64)
    (src dst : U32) (tos : U8) (nh : U32) : Prop :=
  ∃ sg : Option U32,
    LongestPrefixRoute4
      (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop4WithStatic c e4 redir sg src dst tos = some nh

/-- Live IPv4 no-route predicate matching native `Host.next_hop4_for_at = ok none`. -/
def NoHop4Static (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (now : U64)
    (src dst : U32) (tos : U8) : Prop :=
  ∃ sg : Option U32,
    LongestPrefixRoute4
      (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop4WithStatic c e4 redir sg src dst tos = none

/-- Live IPv6 next-hop predicate matching native `Host.next_hop6_at` against
the installed static route list `r6` at time `now` (using the shared
`LongestPrefixRoute6` + `hop6Of` vocabulary). -/
def FirstHop6Static (c : Config) (e6 : List Cidr6) (r6 : List routes.Route6)
    (now : U64) (dst : U128) (nh : U128) : Prop :=
  ∃ sg : Option U128,
    LongestPrefixRoute6
      (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop6Of (sg.getD c.gateway6) e6 dst = some nh

/-- Live IPv6 no-route predicate matching native `Host.next_hop6_at = ok none`. -/
def NoHop6Static (c : Config) (e6 : List Cidr6) (r6 : List routes.Route6)
    (now : U64) (dst : U128) : Prop :=
  ∃ sg : Option U128,
    LongestPrefixRoute6
      (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop6Of (sg.getD c.gateway6) e6 dst = none

/-- When `r4 = []`, `FirstHop4Static` collapses to frozen `hop4For`. -/
theorem firstHop4Static_nil_iff {c : Config} {e4 : List Cidr4}
    {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {src dst : U32} {tos : U8} {nh : U32} :
    FirstHop4Static c e4 [] redir now src dst tos nh ↔ hop4For c e4 redir src dst tos = some nh := by
  have hnone : hop4WithStatic c e4 redir none src dst tos = hop4For c e4 redir src dst tos := by
    unfold hop4WithStatic hop4For; cases redir <;> rfl
  constructor
  · rintro ⟨sg, hlpm, hhop⟩
    cases sg with
    | none => rw [hnone] at hhop; exact hhop
    | some g => simp only [List.map_nil, Option.map_some, LongestPrefixRoute4] at hlpm; obtain ⟨r, hr, _⟩ := hlpm; cases hr
  · intro hhop
    exact ⟨none, by simp [LongestPrefixRoute4], by rw [hnone]; exact hhop⟩

/-- When `r4 = []`, `NoHop4Static` collapses to frozen `hop4For = none`. -/
theorem noHop4Static_nil_iff {c : Config} {e4 : List Cidr4}
    {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {src dst : U32} {tos : U8} :
    NoHop4Static c e4 [] redir now src dst tos ↔ hop4For c e4 redir src dst tos = none := by
  have hnone : hop4WithStatic c e4 redir none src dst tos = hop4For c e4 redir src dst tos := by
    unfold hop4WithStatic hop4For; cases redir <;> rfl
  constructor
  · rintro ⟨sg, hlpm, hhop⟩
    cases sg with
    | none => rw [hnone] at hhop; exact hhop
    | some g => simp only [List.map_nil, Option.map_some, LongestPrefixRoute4] at hlpm; obtain ⟨r, hr, _⟩ := hlpm; cases hr
  · intro hhop
    exact ⟨none, by simp [LongestPrefixRoute4], by rw [hnone]; exact hhop⟩

/-- When `r6 = []`, `FirstHop6Static` collapses to frozen `hop6Of c.gateway6`. -/
theorem firstHop6Static_nil_iff {c : Config} {e6 : List Cidr6}
    {now : U64} {dst nh : U128} :
    FirstHop6Static c e6 [] now dst nh ↔ hop6Of c.gateway6 e6 dst = some nh := by
  constructor
  · rintro ⟨sg, hlpm, hhop⟩
    cases sg with
    | none => simpa using hhop
    | some g => simp only [List.map_nil, Option.map_some, LongestPrefixRoute6] at hlpm; obtain ⟨r, hr, _⟩ := hlpm; cases hr
  · intro hhop
    exact ⟨none, by simp [LongestPrefixRoute6], by simpa using hhop⟩

theorem ipConfiguredInv_liveAddrs6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    liveAddrs6 s = e6 := by
  obtain ⟨s6, hs6, _, ht6⟩ := hinv.addr6
  have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
  subst this; simpa only [Array.val_to_slice, liveAddrs6] using ht6

/-- Live `Host.next_hop6_at` lookup directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop6_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ sg : Option U128,
      LongestPrefixRoute6
        (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem R MB) s.host dst now =
        ok ((hop6Of (sg.getD c.gateway6) e6 dst).map
          fun nh => .V6 (core.num.U128.to_be_bytes nh)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop6_live_lookup hinv.bounds dst now
  rw [hinv.routes6Take] at hlpm
  rw [show liveGateway6 s = c.gateway6 from congrArg Config.gateway6 hinv.cfgEq,
    ipConfiguredInv_liveAddrs6 hinv] at hrun
  exact ⟨sg, hlpm, hrun⟩

/-- Live `Host.next_hop6` lookup at `s.host.now` directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    ∃ sg : Option U128,
      LongestPrefixRoute6
        (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv s.host.now.val (sg.map UScalar.bv) ∧
      Host.next_hop6 (StackEffect.Tx.ipMem R MB) s.host dst =
        ok ((hop6Of (sg.getD c.gateway6) e6 dst).map
          fun nh => .V6 (core.num.U128.to_be_bytes nh)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ipConfiguredInv_next_hop6_at hinv dst s.host.now
  exact ⟨sg, hlpm, by unfold Host.next_hop6; exact hrun⟩

end RouteSemantics

section ReasmCoexistence

variable {R MB : Usize}

/-- Union of a retained reassembly host config `rCfg` with the current effective
host config `curCfg`: preserves exact timeout alignment while accepting both
retained legacy IPv4 destinations and current IPv4 destinations in `SlotGathering`. -/
def mergeReasmCfg (rCfg curCfg : HostConfig) : HostConfig :=
  { curCfg with
    local4 := fun a => rCfg.local4 a || curCfg.local4 a
    broadcast4 := fun a => rCfg.broadcast4 a || curCfg.broadcast4 a
    groups4 := fun a => rCfg.groups4 a || curCfg.groups4 a }

theorem mergeReasmCfg_timeout (rCfg curCfg : HostConfig) (k : Key) :
    FictionetSpec.Ip.Host.timeout (mergeReasmCfg rCfg curCfg) k =
      FictionetSpec.Ip.Host.timeout curCfg k := by
  cases k <;> rfl

theorem destined4_mergeReasmCfg_left (rCfg curCfg : HostConfig) (a : List UInt8)
    (h : destined4 rCfg a = true) :
    destined4 (mergeReasmCfg rCfg curCfg) a = true := by
  unfold destined4 broadcastTo4 at h ⊢
  unfold mergeReasmCfg
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨hnl, h1 | h2⟩
  · refine ⟨hnl, Or.inl ?_⟩
    rcases h1 with hl | ((hlm | hz) | hb)
    · exact Or.inl (Or.inl hl)
    · exact Or.inr (Or.inl (Or.inl hlm))
    · exact Or.inr (Or.inl (Or.inr hz))
    · exact Or.inr (Or.inr (Or.inl hb))
  · exact ⟨hnl, Or.inr ⟨h2.1, Or.inl h2.2⟩⟩

theorem destined4_mergeReasmCfg_right (rCfg curCfg : HostConfig) (a : List UInt8)
    (h : destined4 curCfg a = true) :
    destined4 (mergeReasmCfg rCfg curCfg) a = true := by
  unfold destined4 broadcastTo4 at h ⊢
  unfold mergeReasmCfg
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨hnl, h1 | h2⟩
  · refine ⟨hnl, Or.inl ?_⟩
    rcases h1 with hl | ((hlm | hz) | hb)
    · exact Or.inl (Or.inr hl)
    · exact Or.inr (Or.inl (Or.inl hlm))
    · exact Or.inr (Or.inl (Or.inr hz))
    · exact Or.inr (Or.inr (Or.inr hb))
  · exact ⟨hnl, Or.inr ⟨h2.1, Or.inr h2.2⟩⟩

/-- Weakening `destined` in `SlotGathering` preserves every field verbatim. -/
theorem slotGathering_weaken_destined {d₁ d₂ : List UInt8 → Bool}
    {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {qr : FictionetSpec.Ip.Host.Reassembly}
    (himp : ∀ a, d₁ a = true → d₂ a = true)
    (h : SlotGathering d₁ dataMax bs i sl qr) :
    SlotGathering d₂ dataMax bs i sl qr where
  total_last := h.total_last
  reach_eq := h.reach_eq
  fragments_ok := h.fragments_ok
  blocks_marked := h.blocks_marked
  data_held := h.data_held
  ecn_eq := h.ecn_eq
  ecn_no_mix := h.ecn_no_mix
  head_zero_iff := h.head_zero_iff
  zero_source_route := h.zero_source_route
  zero_kept := fun z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := h.zero_kept z hz
    refine ⟨h1, h2, h3, ?_⟩
    cases hv : sl.key.version with
    | V6 => simpa only [hv] using h4
    | V4 =>
      rw [hv] at h4
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h4
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, himp _ a14, a15, a16⟩

/-- Weakening `cfg` in `SlotMatches` when `destined4` widens. -/
theorem slotMatches_weaken_cfg {cfg₁ cfg₂ : HostConfig}
    {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : Key} {qr : FictionetSpec.Ip.Host.Reassembly}
    (hDest : ∀ a, destined4 cfg₁ a = true → destined4 cfg₂ a = true)
    (h : SlotMatches cfg₁ dataMax bs i sl k qr) :
    SlotMatches cfg₂ dataMax bs i sl k qr :=
  { h with gathering := fun hg => slotGathering_weaken_destined hDest (h.gathering hg) }

/-- Weakening `cfg` across an entire `ReasmInv` table preserves all legacy and live slots. -/
theorem reasmInv_weaken_cfg {cfg₁ cfg₂ : HostConfig}
    {r : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {qr : List (Key × FictionetSpec.Ip.Host.Reassembly)}
    (hDest : ∀ a, destined4 cfg₁ a = true → destined4 cfg₂ a = true)
    (h : ReasmInv (StackEffect.Tx.ipMem R MB) cfg₁ r qr) :
    ReasmInv (StackEffect.Tx.ipMem R MB) cfg₂ r qr where
  wf := h.wf
  pairwise := h.pairwise
  matchSlices := fun ss bs hss hbs => by
    obtain ⟨he, hact, hmem⟩ := h.matchSlices ss bs hss hbs
    refine ⟨he, fun i hi hl ha => ?_, fun k r' hk => ?_⟩
    · obtain ⟨r', hm, hsm⟩ := hact i hi hl ha
      exact ⟨r', hm, slotMatches_weaken_cfg hDest hsm⟩
    · obtain ⟨i, hi⟩ := hmem k r' hk
      exact ⟨i, { hi with slot_matches := slotMatches_weaken_cfg hDest hi.slot_matches }⟩

/-- From any `IpConfiguredInv`, obtain a single merged `reasmCfg` that agrees on
all timeouts, contains all current `hostOf c e4 e6 g4 g6` destinations, and
witnesses `ReasmInv` for every retained legacy and current slot without dropping any. -/
theorem IpConfiguredInv.reasm_merged
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ reasmCfg : HostConfig,
      (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
        FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
      (∀ a, destined4 (hostOf c e4 e6 g4 g6) a = true → destined4 reasmCfg a = true) ∧
      ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm := by
  obtain ⟨rCfg, hR⟩ := hinv.reasm
  let mCfg := mergeReasmCfg rCfg (hostOf c e4 e6 g4 g6)
  refine ⟨mCfg, mergeReasmCfg_timeout rCfg _, destined4_mergeReasmCfg_right rCfg _, ?_⟩
  exact reasmInv_weaken_cfg
    (destined4_mergeReasmCfg_left rCfg _) hR

end ReasmCoexistence

section FrameHelpers

variable {R MB : Usize}

namespace IpConfiguredInv

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- Monotonically advance `s.host.now` to `eff < U64.max`. -/
theorem with_now (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (eff : U64) (hge : s.host.now.val ≤ eff.val) (hlt : eff.val < U64.max) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    limitLeNow := Nat.le_trans hinv.limitLeNow hge
    nowBelowMax := hlt
    ident4Clock := hinv.ident4Clock.advance hge
    ident4Deadline := hinv.ident4Deadline.trans (Nat.add_le_add_right hge _)
    sent4Ids := hinv.sent4Ids.advance hge
    agedLe := Nat.le_trans hinv.agedLe hge }

/-- Native `Host.set_now` at a monotonic clock `callNow now ≥ s.host.now` preserves
`IpConfiguredInv` (invalidating `last4`/`last6` only when expired). -/
theorem with_set_now (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (hge : s.host.now.val ≤ (callNow now).val) :
    ∃ h', Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' ∧
      h'.now = callNow now ∧
      h'.limit = s.host.limit ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  have hlt : (callNow now).val < U64.max := by rw [callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { s.host with
      last4 := p4
      last6 := p6
      now := callNow now
      last4_until := u4
      last6_until := u6 }
  have hrun : Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok, IpLayerHost.later_clock_of_le hge, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now (callNow now) hge hlt
  refine ⟨h', hrun, rfl, rfl, { hinvNow with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    last4 := fun d nh h => by
      dsimp only [h', p4] at h
      split_ifs at h with h4
      · cases h
      · exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]
      split_ifs
      · rfl
      · exact hinv.last4Redir hr
    last6 := fun src dst nh h => by
      dsimp only [h', p6] at h
      split_ifs at h with h6
      · cases h
      · exact hinv.last6 src dst nh h }⟩

/-- Update `s.host.limit4` while keeping `tokens ≤ 10`. -/
theorem with_limit4 (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (lim4 : icmp.Limit) (htok : lim4.tokens.val ≤ 10) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with limit4 := lim4 } } q :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    limit4 := htok }

/-- Update `deferred_at` and `retry` (unchanged host/reasm). -/
theorem with_retry (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (defAt : U64) (ret : Option (fictionet_core.addresses.Address × layer.Retry)) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := defAt, retry := ret } q :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩ }

/-- Native `lower_progress` preserves `IpConfiguredInv` and `host`. -/
theorem lower_progress (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.Tx.ipMem R MB) s = ok s' ∧
      s'.host = s.host ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with h | h
  · exact ⟨s, h, rfl, hinv⟩
  · exact ⟨_, h, rfl, hinv.with_retry core.num.U64.MAX none⟩

/-- Update `s.host.icmp` and `q.owed` when every surviving frame came from `q.owed`. -/
theorem with_owed_sub (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {icmp' : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {owed' : List StackBoundary.Frame}
    (howes : Owes (StackEffect.Tx.ipMem R MB) icmp' owed')
    (hcnt : icmp'.count = s.host.icmp.count) (hsz : icmp'.size = s.host.icmp.size)
    (hsub : ∀ f ∈ owed', f ∈ q.owed) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := icmp' } } { q with owed := owed' } :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    owed := howes
    icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ icmp'.size.val; rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun f hf => hinv.owedWire f (hsub f hf)
    owedOk6 := fun routes f hf hne => hinv.owedOk6 routes f (hsub f hf) hne
    ringFrozen := by show q.ring = icmp'.count.val; rw [hcnt]; exact hinv.ringFrozen }

/-- Native `Ip.unreachable` on `IpConfiguredInv`: drops owed frames to `hop`,
preserving all other legacy IPv4 and live IPv6 owed frames. -/
theorem unreachable_configured (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hop : fictionet_core.addresses.Address) (resolution : U64) :
    ∃ s', Ip.unreachable (StackEffect.Tx.ipMem R MB) s hop resolution = ok s' ∧
      s'.host.now = s.host.now ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' { q with owed := q.owed.filter (IpLayerDropTo.Keep hop) } := by
  obtain ⟨i, hdropPost⟩ :=
    IpLayerDropTo.drop_to_spec (StackEffect.Tx.ipMem R MB) hinv.memLaws s.host.icmp q.owed hop hinv.owed hinv.icmpCountHalf
  let failure := match (generalizing := false) hop with | .V4 _ => s.failed_v6 | .V6 _ => resolution
  let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := i }, failed_v6 := failure }
  have hinv1 := hinv.with_owed_sub hdropPost.owes hdropPost.count_eq hdropPost.size_eq
    (fun f hf => (List.mem_filter.mp hf).1)
  refine ⟨s1, ?_, rfl, { hinv1 with
    pmax := ⟨hinv1.pmax.payload4, hinv1.pmax.payload6, hinv1.pmax.mtu6_eq,
      hinv1.pmax.mtu6_floor, hinv1.pmax.mtu6_le⟩ }⟩
  unfold Ip.unreachable; rw [hdropPost.run, bind_ok]
  cases hop <;> simp [s1, failure, bind_ok]

end IpConfiguredInv

end FrameHelpers

#print axioms firstHop4Static_nil_iff
#print axioms noHop4Static_nil_iff
#print axioms firstHop6Static_nil_iff
#print axioms ipConfiguredInv_next_hop6_at
#print axioms ipConfiguredInv_next_hop6
#print axioms mergeReasmCfg_timeout
#print axioms destined4_mergeReasmCfg_left
#print axioms destined4_mergeReasmCfg_right
#print axioms slotGathering_weaken_destined
#print axioms slotMatches_weaken_cfg
#print axioms reasmInv_weaken_cfg
#print axioms IpConfiguredInv.reasm_merged
#print axioms IpConfiguredInv.with_now
#print axioms IpConfiguredInv.with_set_now
#print axioms IpConfiguredInv.with_limit4
#print axioms IpConfiguredInv.with_retry
#print axioms IpConfiguredInv.lower_progress
#print axioms IpConfiguredInv.with_owed_sub
#print axioms IpConfiguredInv.unreachable_configured

end StackGlue.Poll
