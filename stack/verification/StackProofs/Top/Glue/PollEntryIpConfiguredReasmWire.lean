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
`with_owed_sub`, `with_owed_push4`, and `unreachable_configured`). -/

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

theorem ipConfiguredInv_liveAddrs4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    liveAddrs4 s = e4 := by
  obtain ⟨s4, hs4, _, ht4⟩ := hinv.addr4
  have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
  subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht4

theorem ipConfiguredInv_liveAddrs6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) :
    liveAddrs6 s = e6 := by
  obtain ⟨s6, hs6, _, ht6⟩ := hinv.addr6
  have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
  subst this; simpa only [Array.val_to_slice, liveAddrs6] using ht6

/-- Live `Host.next_hop4_for_at` lookup directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop4_for_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ sg : Option U32,
      LongestPrefixRoute4
        (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) sg src dst tos) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup hinv.bounds src dst tos now
    (.of_off _ (by rw [hinv.cfgEq]; exact hinv.anyIpOff) _)
  rw [hinv.routes4Take] at hlpm
  rw [hinv.cfgEq, ipConfiguredInv_liveAddrs4 hinv] at hrun
  exact ⟨sg, hlpm, hrun⟩

/-- Live `Host.next_hop4_for` lookup at `s.host.now` directly from `IpConfiguredInv`. -/
theorem ipConfiguredInv_next_hop4_for
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) :
    ∃ sg : Option U32,
      LongestPrefixRoute4
        (r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv s.host.now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host src dst tos =
        ok ((hop4WithStatic c e4 (redirOf s.host) sg src dst tos).map
          fun nh => .V4 (core.num.U32.to_be_bytes nh)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ipConfiguredInv_next_hop4_for_at hinv src dst tos s.host.now
  refine ⟨sg, hlpm, ?_⟩
  unfold Host.next_hop4_for
  rw [hrun, bind_ok]
  cases hop4WithStatic c e4 (redirOf s.host) sg src dst tos with
  | none => rfl
  | some hop => simp [addresses.Address.v4, lift]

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

private theorem source_for_error4_loop_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {s4 : Slice Cidr4}
    (hs4le : s.host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take s.host.v4_len.val = e4)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∀ (n : Nat) (k : Usize), s.host.v4_len.val - k.val = n →
      ∃ from_,
        v4.source_for_error4_loop (StackEffect.Tx.ipMem R MB)
          s.host.config s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
          s.host.last4 s.host.last6 s.host.limit s.host.limit4
          s.host.icmp s.host.payload_max s.host.routes4_len s.host.routes6_len s.host.now
          s.host.last4_until s.host.last6_until s.host.routes4 s.host.routes6
          s.host.want_wake s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
          s.host.redirect4_set s.host.redirect4_gw s.host.groups4_len s.host.groups6_len
          s.host.groups4 s.host.groups6 s.host.pmtu6 s.host.path_mtu_entries
          s.host.has_pmtu4 s.host.has_pmtu6 s.host.ident4 s.host.ident4_wake
          s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
          s.host.address_limits s.host.route_limits dst src s4 k = ok from_ ∧
        IsLocal4 e4 from_ ∧
        (Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ src 0#u8 = ok none →
          ∀ e ∈ (s4.val.take s.host.v4_len.val).drop k.val,
            NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v4.source_for_error4_loop]
    have hge : ¬ (k < s.host.v4_len) := by show ¬ (k.val < s.host.v4_len.val); omega
    have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
    exact ⟨dst, by simp only [hge, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
  | succ n ih =>
    intro k hk
    rw [v4.source_for_error4_loop]
    by_cases hlt : k < s.host.v4_len
    · have hklt_v : k.val < s.host.v4_len.val := by scalar_tac
      have hklt_s : k.val < s4.length := by omega
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Slice.index_usize_spec s4 k hklt_s)
      have hdrop : (s4.val.take s.host.v4_len.val).drop k.val =
          c1 :: (s4.val.take s.host.v4_len.val).drop (k.val + 1) := by
        have hkl : k.val < (s4.val.take s.host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hs4le; omega
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take, hc1v]
      have hc1_mem : c1 ∈ e4 := by
        rw [← hs4eq]
        exact List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self)
      obtain ⟨sg, hlpm, hnh⟩ := ipConfiguredInv_next_hop4_for hinv c1.address src 0#u8
      cases hhop : hop4WithStatic c e4 (redirOf s.host) sg c1.address src 0#u8 with
      | some y =>
        rw [hhop, Option.map_some] at hnh
        refine ⟨c1.address, ?_, ⟨c1, hc1_mem, rfl⟩, fun hnone => ?_⟩
        · simp only [hlt, ↓reduceIte, hc1, bind_ok]; rw [hnh, bind_ok]; rfl
        · exfalso; cases Result.ok_injective (hnh.symm.trans hnone)
      | none =>
        rw [hhop, Option.map_none] at hnh
        obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        obtain ⟨from_, hrec, hloc_f, hall_rest⟩ := ih k1 (by rw [hk1v]; scalar_tac)
        refine ⟨from_, ?_, hloc_f, fun hnone e he => ?_⟩
        · simp only [hlt, ↓reduceIte, hc1, bind_ok]
          rw [hnh, bind_ok]
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hrec]
        · rw [hdrop, List.mem_cons] at he
          rcases he with rfl | htail
          · exact ⟨sg, hlpm, hhop⟩
          · exact hall_rest hnone e (by rw [hk1v]; simpa using htail)
    · have hge : s.host.v4_len.val ≤ k.val := by scalar_tac
      have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
      exact ⟨dst, by simp only [hlt, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩

/-- Live `v4.source_for_error4` on `IpConfiguredInv` with nonempty static routes `r4`. -/
theorem ipConfiguredInv_source_for_error4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∃ from_,
      v4.source_for_error4 (StackEffect.Tx.ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      (Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host from_ src 0#u8 = ok none →
        ∀ e ∈ e4, NoHop4Static c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨sg, _, hnh⟩ := ipConfiguredInv_next_hop4_for hinv dst src 0#u8
  cases hhop : hop4WithStatic c e4 (redirOf s.host) sg dst src 0#u8 with
  | some y =>
    rw [hhop, Option.map_some] at hnh
    refine ⟨dst, ?_, hloc_d, fun hnone => ?_⟩
    · unfold v4.source_for_error4; rw [hnh, bind_ok]; rfl
    · exfalso; cases Result.ok_injective (hnh.symm.trans hnone)
  | none =>
    rw [hhop, Option.map_none] at hnh
    obtain ⟨from_, hloop, hloc_f, hall⟩ :=
      source_for_error4_loop_configured hinv hs4le hs4eq dst src hloc_d
        s.host.v4_len.val 0#usize (by simp)
    refine ⟨from_, ?_, hloc_f, fun hnone e he => hall hnone e (by simpa [hs4eq] using he)⟩
    unfold v4.source_for_error4
    rw [hnh, bind_ok]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hs4' : Array.Insts.CoreConvertAsRefSlice.as_ref s.host.v4 = ok s4 := hs4
    rw [hs4', bind_ok, hloop]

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

/-- Weakening `cfg` in `SlotMatches` when timeouts match and `destined4` widens. -/
theorem slotMatches_weaken_cfg {cfg₁ cfg₂ : HostConfig} {life₁ life₂ : Key → Nat}
    {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : Key} {qr : FictionetSpec.Ip.Host.Reassembly}
    (hTo : life₁ k = life₂ k)
    (hDest : ∀ a, destined4 cfg₁ a = true → destined4 cfg₂ a = true)
    (h : SlotMatches (life := life₁) cfg₁ dataMax bs i sl k qr) :
    SlotMatches (life := life₂) cfg₂ dataMax bs i sl k qr where
  keyEq := h.keyEq
  keyCanon := h.keyCanon
  phaseMatch := h.phaseMatch
  deadlineEq := by rw [← hTo]; exact h.deadlineEq
  firstEq := h.firstEq
  timeoutEq := by rw [← hTo]; exact h.timeoutEq
  lastWitness := h.lastWitness
  gathering := fun hg => slotGathering_weaken_destined hDest (h.gathering hg)

/-- Weakening `cfg` across an entire `ReasmInv` table preserves all legacy and live slots. -/
theorem reasmInv_weaken_cfg {cfg₁ cfg₂ : HostConfig} {life₁ life₂ : Key → Nat}
    {r : reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {qr : List (Key × FictionetSpec.Ip.Host.Reassembly)}
    (hTo : ∀ k, life₁ k = life₂ k)
    (hDest : ∀ a, destined4 cfg₁ a = true → destined4 cfg₂ a = true)
    (h : ReasmInv (life := life₁) (StackEffect.Tx.ipMem R MB) cfg₁ r qr) :
    ReasmInv (life := life₂) (StackEffect.Tx.ipMem R MB) cfg₂ r qr where
  wf := h.wf
  pairwise := h.pairwise
  matchSlices := fun ss bs hss hbs => by
    obtain ⟨he, hact, hmem⟩ := h.matchSlices ss bs hss hbs
    refine ⟨he, fun i hi hl ha => ?_, fun k r' hk => ?_⟩
    · obtain ⟨r', hm, hsm⟩ := hact i hi hl ha
      exact ⟨r', hm, slotMatches_weaken_cfg (hTo _) hDest hsm⟩
    · obtain ⟨i, hi⟩ := hmem k r' hk
      exact ⟨i, { hi with slot_matches := slotMatches_weaken_cfg (hTo _) hDest hi.slot_matches }⟩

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
  obtain ⟨rCfg, hTo, hR⟩ := hinv.reasm
  let mCfg := mergeReasmCfg rCfg (hostOf c e4 e6 g4 g6)
  refine ⟨mCfg, mergeReasmCfg_timeout rCfg _, destined4_mergeReasmCfg_right rCfg _, ?_⟩
  exact reasmInv_weaken_cfg
    (fun k => (hTo k).trans (mergeReasmCfg_timeout rCfg _ k).symm)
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

/-- Push a new IPv4 owed frame (`nextHop.length = 4`, within `c.mtu`, `tos = 0`)
onto `q.owed`, preserving every retained legacy IPv4 and live IPv6 owed frame. -/
theorem with_owed_push4 (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    {icmp' : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {f : StackBoundary.Frame}
    (howes : Owes (StackEffect.Tx.ipMem R MB) icmp' (q.owed ++ [f]))
    (hcnt : icmp'.count = s.host.icmp.count) (hsz : icmp'.size = s.host.icmp.size)
    (hwire : f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) (hv4 : f.nextHop.length = 4) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := icmp' } } { q with owed := q.owed ++ [f] } :=
  { hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    owed := howes
    icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ icmp'.size.val; rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun g hg => by
      rcases List.mem_append.mp hg with hg | hg
      · exact hinv.owedWire g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact hwire
    owedOk6 := fun routes g hg hne => by
      rcases List.mem_append.mp hg with hg | hg
      · exact hinv.owedOk6 routes g hg hne
      · simp only [List.mem_singleton] at hg; subst hg; exact absurd hv4 hne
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
#print axioms ipConfiguredInv_next_hop4_for_at
#print axioms ipConfiguredInv_next_hop4_for
#print axioms ipConfiguredInv_next_hop6_at
#print axioms ipConfiguredInv_next_hop6
#print axioms ipConfiguredInv_source_for_error4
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
#print axioms IpConfiguredInv.with_owed_push4
#print axioms IpConfiguredInv.unreachable_configured

end StackGlue.Poll
