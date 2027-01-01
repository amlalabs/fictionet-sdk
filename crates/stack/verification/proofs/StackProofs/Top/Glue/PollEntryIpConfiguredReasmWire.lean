import StackProofs.Top.Glue.PollEntryIpConfiguredInv
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.LaterClock

/-! Shared configured-IP route semantics, reassembly-coexistence lemmas, and
`IpConfiguredInv` frame helpers factored independently of any full bundle
(`FirstHop4Static`, `NoHop4Static`, `FirstHop6Static`, `NoHop6Static`,
`mergeReasmCfg`, `reasmInv_weaken_cfg`, `IpConfiguredInv.reasm_merged`,
`with_now`, `with_limit4`, `with_retry`, and `lower_progress`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RouteSemantics

variable {im : IpMemory}

/-- Live IPv6 next-hop predicate matching native `Host.next_hop6_at` against
the installed static route list `r6` at time `now` (using the shared
`LongestPrefixRoute6` + `hop6Of` vocabulary). -/
def FirstHop6Static (c : Config) (e6 : Addresses6) (r6 : List routes.Route6)
    (now : U64) (dst : U128) (nh : U128) : Prop :=
  ∃ sg : Option U128,
    LongestPrefixRoute6
      (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop6Of (sg.getD c.gateway6) e6 dst = some nh

/-- Live IPv6 no-route predicate matching native `Host.next_hop6_at = ok none`. -/
def NoHop6Static (c : Config) (e6 : Addresses6) (r6 : List routes.Route6)
    (now : U64) (dst : U128) : Prop :=
  ∃ sg : Option U128,
    LongestPrefixRoute6
      (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (sg.map UScalar.bv) ∧
    hop6Of (sg.getD c.gateway6) e6 dst = none

/-- When `r6 = []`, `FirstHop6Static` collapses to frozen `hop6Of c.gateway6`. -/
theorem firstHop6Static_nil_iff {c : Config} {e6 : Addresses6}
    {now : U64} {dst nh : U128} :
    FirstHop6Static c e6 [] now dst nh ↔ hop6Of c.gateway6 e6 dst = some nh := by
  constructor
  · rintro ⟨sg, hlpm, hhop⟩
    cases sg with
    | none => simpa using hhop
    | some g => simp only [List.map_nil, Option.map_some, LongestPrefixRoute6] at hlpm; obtain ⟨r, hr, _⟩ := hlpm; cases hr
  · intro hhop
    exact ⟨none, by simp [LongestPrefixRoute6], by simpa using hhop⟩

theorem ipConfiguredInv_liveAddresses6
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    liveAddresses6 s = e6 := by
  obtain ⟨s6, hs6, _, ht6⟩ := hinv.addr6
  have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
  subst this
  cases e6
  simp only [liveAddresses6, Addresses6.mk.injEq]
  exact ⟨by simpa only [Array.val_to_slice, liveAddrs6] using ht6,
    hinv.six.networks.symm, hinv.six.duplicates.symm⟩

/-- Live `Host.next_hop6_at` lookup directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop6_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ sg : Option U128,
      LongestPrefixRoute6
        (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop6_at (StackEffect.Tx.ipMem im) s.host dst now =
        ok ((hop6Of (sg.getD c.gateway6) e6 dst).map
          fun nh => .V6 (core.num.U128.to_be_bytes nh)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop6_live_lookup hinv.bounds dst now
  replace hlpm := longest6_tried hlpm
  rw [hinv.routes6Take] at hlpm
  rw [show liveGateway6 s = c.gateway6 from congrArg Config.gateway6 hinv.cfgEq,
    ipConfiguredInv_liveAddresses6 hinv] at hrun
  exact ⟨sg, hlpm, hrun⟩

/-- Live `Host.next_hop6` lookup at `s.host.now` directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop6
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    ∃ sg : Option U128,
      LongestPrefixRoute6
        (r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv s.host.now.val (sg.map UScalar.bv) ∧
      Host.next_hop6 (StackEffect.Tx.ipMem im) s.host dst =
        ok ((hop6Of (sg.getD c.gateway6) e6 dst).map
          fun nh => .V6 (core.num.U128.to_be_bytes nh)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ipConfiguredInv_next_hop6_at hinv dst s.host.now
  exact ⟨sg, hlpm, by unfold Host.next_hop6; exact hrun⟩

end RouteSemantics

section ReasmCoexistence

variable {im : IpMemory}

/-- Union of a retained reassembly host config `rCfg` with the current effective
host config `curCfg`: preserves exact timeout alignment while accepting both
retained legacy IPv4 destinations and current IPv4 destinations in `SlotGathering`. -/
def mergeReasmCfg (rCfg curCfg : HostConfig) : HostConfig :=
  { curCfg with
    local4 := fun a => rCfg.local4 a || curCfg.local4 a
    broadcast4 := fun a => rCfg.broadcast4 a || curCfg.broadcast4 a
    groups4 := fun a => rCfg.groups4 a || curCfg.groups4 a }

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
  headless := h.headless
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
    {r : reasm.Reassembly im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {qr : List (Key × FictionetSpec.Ip.Host.Reassembly)}
    (hDest : ∀ a, destined4 cfg₁ a = true → destined4 cfg₂ a = true)
    (h : ReasmInv (StackEffect.Tx.ipMem im) cfg₁ r qr) :
    ReasmInv (StackEffect.Tx.ipMem im) cfg₂ r qr where
  wf := h.wf
  pairwise := h.pairwise
  matchSlices := fun ss bs hss hbs => by
    obtain ⟨he, hact, hmem⟩ := h.matchSlices ss bs hss hbs
    refine ⟨he, fun i hi hl ha => ?_, fun k r' hk => ?_⟩
    · obtain ⟨r', hm, hsm⟩ := hact i hi hl ha
      exact ⟨r', hm, slotMatches_weaken_cfg hDest hsm⟩
    · obtain ⟨i, hi⟩ := hmem k r' hk
      exact ⟨i, { hi with slot_matches := slotMatches_weaken_cfg hDest hi.slot_matches }⟩
  turnOrder := h.turnOrder

end ReasmCoexistence

section FrameHelpers

variable {im : IpMemory}

namespace IpConfiguredInv

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState im} {q : Whole.State}

/-- Monotonically advance `s.host.now` to `eff < U64.max`. -/
theorem with_now (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (eff : U64) (hge : s.host.now.val ≤ eff.val) (hlt : eff.val < U64.max) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    limitLeNow := Nat.le_trans hinv.limitLeNow hge
    nowBelowMax := hlt
    agedLe := Nat.le_trans hinv.agedLe hge }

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
        (StackEffect.Tx.ipMem im) s = ok s' ∧
      s'.host = s.host ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem im) s with h | h
  · exact ⟨s, h, rfl, hinv⟩
  · exact ⟨_, h, rfl, hinv.with_retry core.num.U64.MAX none⟩

end IpConfiguredInv

end FrameHelpers

#print axioms firstHop6Static_nil_iff
#print axioms ipConfiguredInv_next_hop6_at
#print axioms ipConfiguredInv_next_hop6
#print axioms destined4_mergeReasmCfg_left
#print axioms destined4_mergeReasmCfg_right
#print axioms slotGathering_weaken_destined
#print axioms slotMatches_weaken_cfg
#print axioms reasmInv_weaken_cfg
#print axioms IpConfiguredInv.with_now
#print axioms IpConfiguredInv.with_retry
#print axioms IpConfiguredInv.lower_progress

end StackGlue.Poll
