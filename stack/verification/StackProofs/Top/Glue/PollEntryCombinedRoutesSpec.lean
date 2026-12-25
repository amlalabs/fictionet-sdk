import StackProofs.Top.Glue.PollEntryLinkConfigReplay
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Top.Glue.PollEntryIpConfigReplay
import StackProofs.Top.Glue.PollEntryAddressedConfig
import LinkLayer.Top.Form.Ethernet.Pull

/-! # Combined Link and IP evolving route models on a single `Stack.configure` run (Lane 14a)

Composes Lane 10's evolving Link model (`LinkConfigRel`) and Lane 11's evolving
IP model (`IpConfigRel`) on the same native `Stack.configure` run:
1. Exact shared guard (`CombinedRoutesGuard`) combining the Link clock premise
   (`addrs6Len = 0#usize ∨ self.last_now = self.link.now`) and the IPv6/IP
   held-report premise (`routing.routes6_len = 0#usize ∨
   self.ip.host.route_limits.2 = 0#usize ∨ self.ip.host.icmp.len = 0#usize`).
2. Proof that preceding native stages establish both `configure_loop2`'s clock
   premise and `Ip.configure6`'s scope premise directly from `CombinedRoutesGuard`,
   unified guarded `CombinedIpCall` discharging `PollEntryRoutesSpec.IpRoutesStep`,
   and explicit embedding of guarded direct-call `Reach` into `chainRoutesApi` /
   `openPollAddressedConfigApi`.
3. Interleaved `configure_loop1` and full `Stack.configure` `true`/`false`
   theorems carrying both evolving models, both real pending report queues
   (`owed_up`, `failed_v6`, `host.icmp`), unchanged medium, unchanged transport
   projections, and explicit post-config report-path receipts. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerNdCore LinkLayerNdBridge LinkDriven
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls Machines.Storage
open IpLayerSix (installedSix)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

section CombinedModel

variable {R MB : Usize}

/-- Link clock guard for `Stack.configure`: pure IPv4 updates (`addrs6Len = 0`)
need zero clock premise; IPv6 installs (`configure_loop2`) need `last_now = link.now`. -/
def CombinedLinkClockGuard (self : Stack R MB) (addrs6Len : Usize) : Prop :=
  addrs6Len = 0#usize ∨ self.last_now = self.link.now

/-- IP IPv6/held-report guard for `Stack.configure`: establishes stage 9
`Ip.configure6`'s `routes6_len = 0 ∨ icmp.len = 0` premise via `install_routes`. -/
def CombinedIpScope6Guard (self : Stack R MB) (routing : fictionet_layer_ip.given.Routing) : Prop :=
  routing.routes6_len = 0#usize ∨ self.ip.host.route_limits.2 = 0#usize ∨ self.ip.host.icmp.len = 0#usize

/-- Exact shared guard for composing Lane 10 (`LinkConfigRel`) and Lane 11
(`IpConfigRel`) on the same successful `Stack.configure` run. -/
def CombinedRoutesGuard (self : Stack R MB) (addrs6Len : Usize) (routing : fictionet_layer_ip.given.Routing) : Prop :=
  CombinedLinkClockGuard self addrs6Len ∧ CombinedIpScope6Guard self routing

/-- Joint evolving Link + IP route/address relation on the same stack. -/
structure CombinedRoutesRel
    (c₀ : _root_.Link.Calls.Config) (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (g₁ : List LinkConfigEv) (h₁ : LinkCrossed)
    (g₂ : List IpConfigEv) (h₂ : List IpControlEv) : Prop where
  linkRel : LinkConfigRel c₀ link g₁ h₁
  ipRel : IpConfigRel hosts ctor ip g₂ h₂

/-- Zero-loss lift from pre-configuration `TopRel` and `IpRelHosts` into
`CombinedRoutesRel`, keeping both recorded boundary histories verbatim. -/
theorem CombinedRoutesRel.of_initial
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {base : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {l₁ : List _root_.Link.Calls.Ev} {h₁ : LinkCrossed}
    {l₂ : List Whole.Ev} {original : List IpLayerTop.IpEv}
    (hLink : LinkLayerTop.TopRel c₀ link l₁ h₁)
    (hIp : IpRelHosts (StackEffect.stackMem R MB) hosts base v4 g4 g6 ctor ip l₂ original)
    (off : ip.host.config.any_ip = false) (typed : TypedLog (l₁.map .normal)) :
    CombinedRoutesRel c₀ hosts ctor link ip (l₁.map .normal) h₁
      (l₂.map .normal) (original.map ipHostEvent) :=
  ⟨LinkConfigRel.of_topRel hLink typed, IpConfigRel.of_ipRelHosts hIp off⟩

/-- Simultaneously exposes Link's FIFO `owed_up` ring and IP's `host.icmp` `Owes` queue. -/
theorem CombinedRoutesRel.pending_reports_agree
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : CombinedRoutesRel c₀ hosts ctor link ip g₁ h₁ g₂ h₂) :
    (∃ cs, LinkConfigRelBody c₀ link g₁ h₁ cs ∧
      cs.state.nd.owedUp = (linkPendingReports link).map readOwedUp) ∧
    (∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed) := by
  obtain ⟨_, liveOwed, body⟩ := rel.ipRel
  exact ⟨linkConfigRel_pending_reports_agree rel.linkRel, ⟨liveOwed, body.live_owed⟩⟩

end CombinedModel

section PremiseAndSeam

variable {R MB : Usize}

/-- Preceding Link stages (`loop0`, `loop1`, `set_ipv4_broadcasts`) preserve
`link.now`, so `CombinedLinkClockGuard` establishes the exact clock premise seen
by `Stack.configure_loop2`. -/
theorem combined_configure_establishes_loop2_clock
    {self : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 len6 addrs6Len kept : Usize}
    {t0 : _} {host1 : StackHost R MB} {link1 link2 : StackDriven.LinkState}
    {bcasts1 : Array U32 4#usize} {cnt1 : Usize} {bcastSlice : Slice U32}
    (hLen6 : address_count addrs6Len = ok len6)
    (hLoop0 : Stack.configure_loop0 addrs4 len4 self.link 0#usize = ok t0)
    (hLoop1 : Stack.configure_loop1 addrs4 len4 { self.ip.host with v4_len := 0#usize }
      (unpackLoop0 t0) kept (Array.repeat 4#usize 0#u32) 0#usize 0#usize = ok (host1, link1, bcasts1, cnt1))
    (hBcast : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link1 bcastSlice = ok link2)
    (hClock : CombinedLinkClockGuard self addrs6Len) :
    len6.val ≤ (0#usize : Usize).val ∨ self.last_now = link2.now := by
  rcases hClock with rfl | hEq
  · left
    unfold address_count at hLen6
    obtain ⟨m, _, hLen6⟩ := Library.bind_ok_inv hLen6
    by_cases hlt : 0#usize < m
    · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6; exact Nat.le_refl 0
    · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6
      have : ¬ (0 < m.val) := hlt; omega
  · right
    have hnow0 : (unpackLoop0 t0).now = self.link.now := (configure_loop0_keeps hLoop0).1.2.1
    have hnow1 : link1.now = (unpackLoop0 t0).now := (configure_loop1_keeps hLoop1).1.2.1
    have hnow2 : link2.now = link1.now := (set_ipv4_broadcasts_keeps hBcast).1.2.1
    rw [hnow2, hnow1, hnow0]; exact hEq

/-- The reached state before native IPv6 configuration has the installed
routes and exactly the IPv4 recheck survivors. The legacy scope follows when
one of its original alternatives holds. -/
theorem combined_configure_establishes_configure6_scope
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hScope6 : CombinedIpScope6Guard self routing)
    (rel : IpConfigRel hosts ctor self.ip g₂ h₂) :
    ∃ (ip1 : StackDriven.IpState R MB) (s6Slice : Slice Cidr6) (es₂ : List IpConfigEv),
      Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 self.last_now s6Slice routing.gateway6 = ok out.ip ∧
      IpConfigRel hosts ctor ip1 (g₂ ++ es₂) h₂ ∧
      (ip1.host.routes6_len = 0#usize ∨ ip1.host.icmp.len = 0#usize) ∧
      ∀ frames, Owes (StackEffect.Tx.ipMem R MB) self.ip.host.icmp frames →
        Owes (StackEffect.Tx.ipMem R MB) ip1.host.icmp
          (IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB)
            { ip1.host with icmp := self.ip.host.icmp } .V4
            (core.cmp.impls.OrdU64.max self.last_now self.ip.host.now) frames) := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  have before := stack_configure_ip_before_six stages rel
  obtain ⟨events, atIp⟩ := before.rel
  refine ⟨beforeSix stages, stages.valid6, events, ?_, atIp, ?_, before.owed⟩
  · rw [stages.returned_layers.2.1]
    exact stages.configure6
  · rcases hScope6 with zero | limit | empty
    · left
      apply UScalar.eq_of_val_eq
      rw [before.routes6Len, zero]
      simp
    · left
      apply UScalar.eq_of_val_eq
      rw [before.routes6Len, limit]
      simp
    · right
      obtain ⟨_, frames, body⟩ := rel
      have none : frames = [] :=
        List.eq_nil_of_length_eq_zero (by rw [body.live_owed.frames_len, empty]; rfl)
      have reached := before.owed frames body.live_owed
      apply UScalar.eq_of_val_eq
      rw [← reached.frames_len, none]
      rfl

private def hold6RouteLimits
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize × U64 × U64 × U64 ×
      Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Array Cidr6 8#usize × Usize × Array Bool 8#usize × Array Bool 8#usize × U128 × U128 × U64 ×
      Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) : Usize × Usize :=
  match t with
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p4) => p4

private theorem add6_keeps_route_limits {h h1 : StackHost R MB} {c : Cidr6} {added : Bool}
    (run : Host.add6 (StackEffect.Tx.ipMem R MB) h c = ok (added, h1)) :
    h1.route_limits = h.route_limits := by
  unfold Host.add6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid, _, run⟩ := Library.bind_ok_inv run
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    rcases hal : h.address_limits with ⟨lim4, lim6⟩; simp only [hal] at run
    change ite _ _ _ = _ at run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run); rfl

private theorem hold6_keeps_route_limits {h h' : StackHost R MB} {dep : Bool}
    (run : Host.hold6 (StackEffect.Tx.ipMem R MB) h dep = ok h') :
    h'.route_limits = h.route_limits := by
  unfold Host.hold6 at run
  obtain ⟨t, hl, run⟩ := Library.bind_ok_inv run
  have hEq : h'.route_limits = hold6RouteLimits t := by
    cases t; cases Result.ok_injective run; rfl
  rw [hEq]; clear hEq run; revert hl
  refine Host.hold6_loop.fixpoint_induct (StackEffect.Tx.ipMem R MB) dep
    (motive := fun f => ∀ (cur : StackHost R MB) i res, f cur i = ok res →
      hold6RouteLimits res = cur.route_limits)
    (Loop.answers_admissible2 fun (cur : StackHost R MB) _ res =>
      hold6RouteLimits res = cur.route_limits) ?_ h 0#usize t
  intro rec ih cur i res hloop
  dsimp only at hloop
  split at hloop
  · obtain ⟨_, _, hloop⟩ := Library.bind_ok_inv hloop
    obtain ⟨_, _, hloop⟩ := Library.bind_ok_inv hloop
    obtain ⟨h1, hs1, hloop⟩ := Library.bind_ok_inv hloop
    obtain ⟨i1, _, hloop⟩ := Library.bind_ok_inv hloop
    have kh1 : h1.route_limits = cur.route_limits := by
      split at hs1
      · obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨⟨_, h2⟩, hadd6, hs1⟩ := Library.bind_ok_inv hs1
        cases Result.ok_injective hs1; exact add6_keeps_route_limits hadd6
      · cases Result.ok_injective hs1; rfl
    exact (ih h1 i1 res hloop).trans kh1
  · cases Result.ok_injective hloop; rfl

private theorem ip_configure6_keeps_route_limits {ip ip' : StackDriven.IpState R MB}
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (run : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6 = ok ip') :
    ip'.host.route_limits = ip.host.route_limits := by
  unfold Ip.configure6 at run; obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  unfold Ip.apply6 at run
  obtain ⟨h0, hh0, run⟩ := Library.bind_ok_inv run; obtain ⟨h1, hh1, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; obtain ⟨h2, hh2, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Result.ok_injective run
  have kh0 := hold6_keeps_route_limits hh0
  have kh1 := hold6_keeps_route_limits hh1
  have kh2 : h2.route_limits = h1.route_limits := by
    split at hh2
    · unfold Host.revalidate_owed at hh2
      obtain ⟨_, _, hh2⟩ := Library.bind_ok_inv hh2
      obtain ⟨⟨_, _, _, _, _, _⟩, _, hh2⟩ := Library.bind_ok_inv hh2
      cases Result.ok_injective hh2; rfl
    · cases Result.ok_injective hh2; rfl
  exact kh2.trans (kh1.trans kh0)

private theorem ip_install_routes_keeps_route_limits {ip ip' : StackDriven.IpState R MB}
    {routing : fictionet_layer_ip.given.Routing} (run : applyIpRoutesCall ip (.installRoutes routing) = ok ip') :
    ip'.host.route_limits = ip.host.route_limits := by
  obtain ⟨_, _, _, _, hinst, -, -, -, -⟩ := StackEffect.install_routes_readback ip.host routing
  simp only [applyIpRoutesCall, hinst, Std.bind_ok, ok.injEq] at run; subst run; rfl

private theorem ip_add4_keeps_route_limits {ip ip' : StackDriven.IpState R MB} {cidr : Cidr4}
    (run : applyIpRoutesCall ip (.add4 cidr) = ok ip') :
    ip'.host.route_limits = ip.host.route_limits := by
  simp only [applyIpRoutesCall] at run
  obtain ⟨⟨_, _⟩, hadd, hok⟩ := Library.bind_ok_inv run; cases Result.ok_injective hok
  rw [IpEffect.add4_eq] at hadd; obtain ⟨⟨_, _⟩, _, hadd⟩ := Library.bind_ok_inv hadd
  change ite _ _ _ = _ at hadd
  split at hadd
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hadd); rfl
  · obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd; obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
    obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd; obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
    obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
    split at hadd
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hadd); rfl
    · obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hadd); rfl

/-- Guarded direct IP configuration command family matching all three
disjuncts of `CombinedIpScope6Guard` for `PollEntryRoutesSpec.IpRoutesStep`. -/
inductive CombinedIpCall (allowNonemptyR6 : Bool) where
  | takeRedirect4 (now : U64)
  | clearAddrs4
  | add4 (cidr : Cidr4)
  | setRouter4 (router4 : U32)
  | installRoutes (routing : fictionet_layer_ip.given.Routing) (hr6 : allowNonemptyR6 = false → routing.routes6_len = 0#usize)
  | configured
  | keepRedirect4 (now : U64) (learned : Option Redirect4)
  | recheckOwedV4 (now : U64)
  | configure6 (now : U64) (addresses : Slice Cidr6) (router6 : U128)

/-- Forget the static `routes6_len` proof into the native `IpRoutesCall`. -/
def CombinedIpCall.toIpRoutesCall {allowNonemptyR6 : Bool} :
    CombinedIpCall allowNonemptyR6 → IpRoutesCall
  | .takeRedirect4 now => .takeRedirect4 now
  | .clearAddrs4 => .clearAddrs4
  | .add4 cidr => .add4 cidr
  | .setRouter4 gw4 => .setRouter4 gw4
  | .installRoutes routing _ => .installRoutes routing
  | .configured => .configured
  | .keepRedirect4 now learned => .keepRedirect4 now learned
  | .recheckOwedV4 now => .recheckOwedV4 now
  | .configure6 now addrs6 router6 => .configure6 now addrs6 router6

/-- Execute one guarded `CombinedIpCall` via the exact native `applyIpRoutesCall`. -/
def applyCombinedIpCall (allowNonemptyR6 : Bool) (ip : StackDriven.IpState R MB)
    (c : CombinedIpCall allowNonemptyR6) : Result (StackDriven.IpState R MB) :=
  applyIpRoutesCall ip c.toIpRoutesCall

/-- Exact IP-side invariant preserved by all constructors of `CombinedIpCall`. -/
def IpCombinedGuard (allowNonemptyR6 : Bool) (ip : StackDriven.IpState R MB) : Prop :=
  match allowNonemptyR6 with
  | false => ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize
  | true => (ip.host.routes6_len = 0#usize ∧ ip.host.route_limits.2 = 0#usize) ∨ ip.host.icmp.len = 0#usize

theorem IpCombinedGuard.to_scope6 {allowNonemptyR6 : Bool} {ip : StackDriven.IpState R MB}
    (hg : IpCombinedGuard allowNonemptyR6 ip) :
    ip.host.routes6_len = 0#usize ∨ ip.host.icmp.len = 0#usize := by
  cases allowNonemptyR6 with
  | false => exact hg
  | true =>
    rcases hg with ⟨hr6, -⟩ | hicmp
    · exact Or.inl hr6
    · exact Or.inr hicmp

theorem IpCombinedGuard.of_ipInv_false {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ip : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q) :
    IpCombinedGuard false ip :=
  Or.inl inv.routes6Empty

theorem IpCombinedGuard.of_ipInv_true {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {ip : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q)
    (hlim : ip.host.route_limits.2 = 0#usize ∨ ip.host.icmp.len = 0#usize) :
    IpCombinedGuard true ip := by
  rcases hlim with hl | hi
  · exact Or.inl ⟨inv.routes6Empty, hl⟩
  · exact Or.inr hi

private theorem IpCombinedGuard.keeps {allowNonemptyR6 : Bool} {ip ip' : StackDriven.IpState R MB}
    (guard : IpCombinedGuard allowNonemptyR6 ip)
    (routes : ip'.host.routes6_len = ip.host.routes6_len)
    (limit : ip'.host.route_limits.2 = ip.host.route_limits.2)
    (empty : ip.host.icmp.len = 0#usize → ip'.host.icmp.len = 0#usize) :
    IpCombinedGuard allowNonemptyR6 ip' := by
  cases allowNonemptyR6 with
  | false => exact guard.imp (routes.trans ·) empty
  | true => exact guard.imp (fun ⟨r, l⟩ => ⟨routes.trans r, limit.trans l⟩) empty

/-- Literally discharges `PollEntryRoutesSpec.IpRoutesStep` across the native
IP stages for `applyCombinedIpCall allowNonemptyR6` with zero synthesized
reports or control answers (`callOf := fun _ => none`). -/
theorem applyCombinedIpCall_ipRoutesStep
    (allowNonemptyR6 : Bool) (hosts : Whole.Hosts) (ctor : Whole.State → Prop) :
    IpRoutesStep (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6) (fun _ => none)
      (fun ip g₂ h₂ => IpConfigRel (R := R) (MB := MB) hosts ctor ip g₂ h₂ ∧
        IpCombinedGuard allowNonemptyR6 ip) := by
  intro ip g₂ h₂ ic ⟨rel, hg⟩
  cases ic with
  | takeRedirect4 now =>
    obtain ⟨ip', run, rfl, _, next⟩ := rel.takeRedirect4_step now
    exact ⟨_, [], run, by simpa only [List.append_nil, appendOptCall] using next, hg⟩
  | keepRedirect4 now learned =>
    obtain ⟨ip', run, _, next⟩ := rel.keepRedirect4_step now learned
    have bounds : IpLiveBounds ip := by obtain ⟨_, _, body⟩ := rel; exact body.bounds
    obtain ⟨host, kept, same⟩ := keep_redirect4_answers bounds now learned
    have out : ip' = { ip with host } := Result.ok_injective
      (run.symm.trans (by simp only [applyIpRoutesCall, kept, Std.bind_ok]))
    have guard : IpCombinedGuard allowNonemptyR6 ip' := by
      rw [out]
      rcases same with rfl | ⟨_, rfl⟩ <;> exact hg
    exact ⟨ip', [], run, by simpa only [List.append_nil, appendOptCall] using next, guard⟩
  | recheckOwedV4 now =>
    obtain ⟨ip', run, _, next⟩ := rel.recheckOwedV4_step now
    have ran := run
    simp only [applyIpRoutesCall] at ran
    obtain ⟨host, rechecked, returned⟩ := Library.bind_ok_inv ran
    have out : ip' = { ip with host } := (Library.ok_inj returned).symm
    have frame : host = { ip.host with icmp := host.icmp } := by
      have read := rechecked
      unfold Host.revalidate_owed at read
      obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
      obtain ⟨⟨_, _, _, _, _, _⟩, _, read⟩ := Library.bind_ok_inv read
      rw [← Library.ok_inj read]
    have guard : IpCombinedGuard allowNonemptyR6 ip' := by
      refine hg.keeps ?_ ?_ ?_
      · rw [out]
        change host.routes6_len = ip.host.routes6_len
        rw [frame]
      · rw [out]
        change host.route_limits.2 = ip.host.route_limits.2
        rw [frame]
      · intro empty
        rw [revalidate_empty_owed ip now .V4 empty] at rechecked
        have sameHost : host = ip.host := (Library.ok_inj rechecked).symm
        rw [out, sameHost]
        exact empty
    exact ⟨ip', [], run, by simpa only [List.append_nil, appendOptCall] using next, guard⟩
  | clearAddrs4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, rel'⟩ := rel.clearAddrs4_step
    have hEq : ip' = { ip with host := { ip.host with v4_len := 0#usize } } := Result.ok_injective hrun.symm
    subst hEq; exact ⟨_, [.clearAddrs4], hrun, rel', hg⟩
  | add4 cidr =>
    obtain ⟨q, liveOwed, body⟩ := rel
    obtain ⟨added, ip', _, hcall, hst, hb', hicmp, -, -, -, -, -, -, hr6l, -, -, -, -, -, -, -, -, -, -⟩ :=
      apply_add4_exact body.bounds cidr
    have hrl : ip'.host.route_limits = ip.host.route_limits := ip_add4_keeps_route_limits hcall
    have hg' : IpCombinedGuard allowNonemptyR6 ip' := by
      cases allowNonemptyR6 with
      | false => simpa [IpCombinedGuard, hr6l, hicmp] using hg
      | true => simpa [IpCombinedGuard, hr6l, hrl, hicmp] using hg
    exact ⟨ip', [.add4 cidr added], hcall,
      ⟨q, liveOwed, body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb'
        (by rw [hicmp]; exact body.live_owed)⟩, hg'⟩
  | setRouter4 gw4 =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, rel'⟩ := rel.setRouter4_step gw4
    have hEq : ip' = { ip with host := { ip.host with config := { ip.host.config with gateway4 := gw4 } } } :=
      Result.ok_injective hrun.symm
    subst hEq; exact ⟨_, [.setRouter4 gw4], hrun, rel', hg⟩
  | installRoutes routing hr6 =>
    obtain ⟨ip', hrun, -, hr6l, -, -, -, -, hicmp, -, rel'⟩ := rel.installRoutes_step routing
    have hrl : ip'.host.route_limits = ip.host.route_limits := ip_install_routes_keeps_route_limits hrun
    have hg' : IpCombinedGuard allowNonemptyR6 ip' := by
      cases allowNonemptyR6 with
      | false =>
        left; apply UScalar.eq_of_val_eq; rw [hr6l, hr6 rfl]; simp
      | true =>
        rcases hg with ⟨-, hlim0⟩ | hicmp0
        · left; refine ⟨?_, by rw [hrl, hlim0]⟩
          apply UScalar.eq_of_val_eq; rw [hr6l, hlim0]; simp
        · right; rw [hicmp, hicmp0]
    exact ⟨ip', [.installRoutes (liveRoutes4 ip') (liveRoutes6 ip')], hrun, rel', hg'⟩
  | configured =>
    obtain ⟨ip', hrun, -, -, -, -, -, -, hicmp, -, rel'⟩ := rel.configured_step
    have hk := ip_configured_keeps hrun
    obtain ⟨_, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip ip' hrun
    have hrl : ip'.host.route_limits = ip.host.route_limits := by rw [rC.outEq]; rfl
    have hg' : IpCombinedGuard allowNonemptyR6 ip' := by
      cases allowNonemptyR6 with
      | false => simpa [IpCombinedGuard, hk.2.2.2.2.2.2.1, hicmp] using hg
      | true => simpa [IpCombinedGuard, hk.2.2.2.2.2.2.1, hrl, hicmp] using hg
    exact ⟨ip', [.configured ip.host.redirect4_set ip.host.has_pmtu4], hrun, rel', hg'⟩
  | configure6 now addrs6 router6 =>
    obtain ⟨q, liveOwed, body⟩ := rel
    obtain ⟨ip', hrun, hst, hb', -, -, -, -, -, -, -, -, -, -, -, -, -, howed'⟩ :=
      apply_configure6_exact body.bounds body.live_owed now addrs6 router6
    have hk := ip_configure6_keeps hrun
    have hrl : ip'.host.route_limits = ip.host.route_limits := ip_configure6_keeps_route_limits hrun
    have hg' : IpCombinedGuard allowNonemptyR6 ip' := by
      cases allowNonemptyR6 with
      | false =>
        rcases hg with hr60 | hicmp0
        · exact Or.inl (hk.2.2.2.2.1.trans hr60)
        · right
          have hNil : liveOwed = [] :=
            List.eq_nil_of_length_eq_zero (by rw [body.live_owed.frames_len, hicmp0]; rfl)
          apply UScalar.eq_of_val_eq; rw [← howed'.frames_len, hNil]; rfl
      | true =>
        rcases hg with ⟨hr60, hlim0⟩ | hicmp0
        · exact Or.inl ⟨hk.2.2.2.2.1.trans hr60, by rw [hrl, hlim0]⟩
        · right
          have hNil : liveOwed = [] :=
            List.eq_nil_of_length_eq_zero (by rw [body.live_owed.frames_len, hicmp0]; rfl)
          apply UScalar.eq_of_val_eq; rw [← howed'.frames_len, hNil]; rfl
    exact ⟨ip', [.configure6 now (addrs6.val.take (min addrs6.length 8)) router6], hrun,
      ⟨q, IpLayerDropTo.nativeRechecked (StackEffect.Tx.ipMem R MB)
        { ip'.host with icmp := ip.host.icmp } .V6 (core.cmp.impls.OrdU64.max now ip.host.now) liveOwed,
        body.step_staged (fun _ h => IpConfigEv.noConfusion h) hst hb' howed'⟩, hg'⟩

/-- Embed a `DirectLinkConfigCall` at the link's own clock into `LinkRoutesCall`. -/
def DirectLinkConfigCall.toLinkRoutesCall (linkNow : U64) : DirectLinkConfigCall → LinkRoutesCall
  | .address4 rq => .address4 rq
  | .setIpv4Broadcasts bs => .setIpv4Broadcasts bs
  | .request6 rq => .request6 linkNow rq

theorem applyLinkRoutesCall_of_direct (link : StackDriven.LinkState) (dc : DirectLinkConfigCall) :
    applyLinkRoutesCall link (dc.toLinkRoutesCall link.now) = applyDirectLinkConfig link dc := by
  cases dc <;> rfl

/-- Explicit embedding theorem lifting any guarded `chainRoutesApiOf
applyDirectLinkConfig (applyCombinedIpCall allowNonemptyR6) baseApi` reach into
the standard `chainRoutesApi baseApi`. -/
theorem lift_combined_routes_api
    {TM UM TE UE B G C O U P Rows Addr Q A : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {baseApi : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {allowNonemptyR6 : Bool}
    {initial final : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6) baseApi)
      initial final) :
    PollReach tcp udp (chainRoutesApi baseApi) initial final := by
  refine run.oneCall (P := PollReach tcp udp (chainRoutesApi baseApi) initial) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do let (v, next) ← baseApi.call before tick q; ok (Sum.inl v, next)) =
        ok (answer, after) at returned
      obtain ⟨⟨v, next⟩, called, hok⟩ := Library.bind_ok_inv returned
      obtain ⟨-, hnext⟩ := Prod.mk.inj (Library.ok_inj hok)
      subst hnext
      refine .call (now := tick) (q := .inl q) (x := .inl v) reached admitted ?_
      simp [chainRoutesApi, chainRoutesApiOf, called]
    | inr rcall =>
      cases rcall with
      | inl dc =>
        change (do
          let link' ← applyDirectLinkConfig before.lower.lower dc
          ok (Sum.inr (), { before with lower := { before.lower with lower := link' } })) =
          ok (answer, after) at returned
        obtain ⟨link', hrun, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨-, hafter⟩ := Prod.mk.inj (Library.ok_inj hok)
        subst hafter
        exact link_routes_call_reaches (lc := dc.toLinkRoutesCall before.lower.lower.now) reached
          (by rw [applyLinkRoutesCall_of_direct]; exact hrun)
      | inr ic =>
        change (do
          let ip' ← applyCombinedIpCall allowNonemptyR6 before.lower.upper ic
          ok (Sum.inr (), { before with lower := { before.lower with upper := ip' } })) =
          ok (answer, after) at returned
        obtain ⟨ip', hrun, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨-, hafter⟩ := Prod.mk.inj (Library.ok_inj hok)
        subst hafter
        exact ip_routes_call_reaches (ic := ic.toIpRoutesCall) reached hrun
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Specialization lifting the guarded direct-call reach directly into
`openPollAddressedConfigApi` (`PollEntryAddressedConfig`). -/
theorem lift_combined_to_addressed_config_api
    {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {allowNonemptyR6 : Bool}
    {initial final : Joined R MB TM UM B G C O U P Rows Addr}
    (run : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6)
        (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
      initial final) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final :=
  with_addressed_transport_api (lift_combined_routes_api run)

end PremiseAndSeam

section JointConfigure

variable {R MB : Usize}

/-- Single-pass interleaved replay of `Stack.configure_loop1` advancing BOTH
`IpConfigRel` and `LinkConfigRel` in exact native order on the same loop run. -/
theorem configure_loop1_preserves_combinedRoutesRel
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (run : Stack.configure_loop1 addrs4 len4 host link kept bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host)
    (rel : CombinedRoutesRel c₀ hosts ctor link ip g₁ h₁ g₂ h₂) :
    let ip' : StackDriven.IpState R MB := { ip with host := host' }
    ∃ es₁ es₂,
      CombinedRoutesRel c₀ hosts ctor link' ip' (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      link'.now = link.now ∧ IpConfigStable ip ip' ∧
      ip'.host.icmp = ip.host.icmp ∧ ip'.host.route_limits = ip.host.route_limits := by
  obtain ⟨es₁, hLinkRel, hLinkNow⟩ := configure_loop1_preserves_linkConfigRel run rel.linkRel
  obtain ⟨es₂, hIpRel, hIpStable, hIcmp, hRL⟩ := configure_loop1_ip_preserves_ipConfigRel run hHost rel.ipRel
  exact ⟨es₁, es₂, ⟨hLinkRel, hIpRel⟩, hLinkNow, hIpStable, hIcmp, hRL⟩

/-- Joint single-run `Stack.configure ... = ok (true, out)` theorem under
`CombinedRoutesGuard`: carries BOTH evolving models (`LinkConfigRel` and
`IpConfigRel`), both real pending report queues, verbatim boundary histories
`h₁` and `h₂`, unchanged native medium and clocks, and effective post-config
IPv4/IPv6 routes and default routers. -/
theorem stack_configure_preserves_combinedRoutesRel
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hGuard : CombinedRoutesGuard self addrs6Len routing)
    (rel : CombinedRoutesRel c₀ hosts ctor self.link self.ip g₁ h₁ g₂ h₂) :
    ∃ es₁ es₂,
      CombinedRoutesRel c₀ hosts ctor out.link out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable self.link out.link ∧
      IpConfigStable self.ip out.ip ∧
      out.turn = self.turn ∧ out.last_now = self.last_now ∧
      liveGateway4 out.ip = routing.gateway4 ∧
      liveRoutes4 out.ip = routing.routes4.val.take (min routing.routes4_len.val (min 8 self.ip.host.route_limits.1.val)) ∧
      liveRoutes6 out.ip = routing.routes6.val.take (min routing.routes6_len.val (min 8 self.ip.host.route_limits.2.val)) ∧
      liveAddrs6 out.ip = installedSix out.ip.host.six (min 4 out.ip.host.address_limits.2.val) ∧
      out.ip.host.six.gateway = routing.gateway6 ∧
      (∃ cs', LinkConfigRelBody c₀ out.link (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports out.link).map readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp liveOwed') := by
  obtain ⟨-, hLinkStable, hIpStable, hTurn, hLastNow⟩ := stack_configure_factor hcfg
  obtain ⟨es₁, hLinkRel', -, -⟩ := stack_configure_link_preserves_linkConfigRel hcfg hGuard.1 rel.linkRel
  obtain ⟨es₂, hIpRel', -, hGw4, hR4, hR6, hV6, hGw6⟩ :=
    stack_configure_ip_preserves_ipConfigRel hcfg rel.ipRel
  have hComb : CombinedRoutesRel c₀ hosts ctor out.link out.ip (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ :=
    ⟨hLinkRel', hIpRel'⟩
  obtain ⟨hLinkRep, hIpRep⟩ := hComb.pending_reports_agree
  exact ⟨es₁, es₂, hComb, hLinkStable, hIpStable, hTurn, hLastNow,
    hGw4, hR4, hR6, hV6, hGw6, hLinkRep, hIpRep⟩

/-- Joint `Stack.configure ... = ok (true, next)` witness on a joined-stack state
under `RelatedByRows`: preserves `CombinedRoutesRel`, `next.link.medium`,
`next.turn`, and unchanged transport projections (`final.upper = joined.upper`). -/
theorem stack_configure_combined_true_witness
    {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {initial joined : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
    {s : iface.InterfaceOf R MB} {next : Stack R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {control : Control}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    ∃ final es₁ es₂,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧
      next.link.medium = s.stack.link.medium ∧
      next.turn = s.stack.turn ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable s.stack.link next.link ∧
      IpConfigStable s.stack.ip next.ip := by
  obtain ⟨final, hReach, hRelRows, hUpper, hMed⟩ :=
    routes_applied_reaches_in_addressed_config_by_rows prior related hcfg
  have hLink0 : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have hLinkF : final.lower.lower = next.link := by rw [hRelRows.2]; rfl
  have hIpF : final.lower.upper = next.ip := by rw [hRelRows.2]; rfl
  rw [hLink0, hIp0] at rel
  obtain ⟨es₁, es₂, hComb, hLSt, hISt, hTurn, -, -, -, -, -, -, -, -⟩ :=
    stack_configure_preserves_combinedRoutesRel hcfg hGuard rel
  rw [← hLinkF, ← hIpF] at hComb
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hTurn, hComb, hLSt, hISt⟩

/-- Explicit `applied = false` rejection witness: `next = s.stack`, keeping
`PollReach`, `RelatedByRows`, `CombinedRoutesRel`, native medium, and transport
projections unchanged with zero extra guard. -/
theorem stack_configure_combined_false_witness
    {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {initial joined : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
    {s : iface.InterfaceOf R MB} {next : Stack R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {control : Control}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (false, next))
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    next = s.stack ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        { s with stack := next, changed := false } ss control joined ∧
      CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂ := by
  let view : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
    { ss with tcp := { ss.tcp with host := { ss.tcp.host with rows := joined.upper.first.rows } } }
  have hRelView : Related s view control joined := related.2
  obtain ⟨hSame, _⟩ := routes_due_applied_false_reaches prior hRelView hcfg
  refine ⟨hSame, prior, ⟨related.1, ?_⟩, rel⟩
  rw [hSame]; exact related.2

/-- Explicit post-configuration report-path receipts under `CombinedRoutesRel`:
actual Link `linkTakes.pull` (quiet `.Nothing` vs `.Up x` with strict `pullsLeft`
drop and `linkTakes.refused`), actual IP `take_failed_v6`, and actual IP
`ipTakes.pull` preserving populated `ip.host.icmp` (`Owes`). -/
theorem combinedRoutesRel_report_paths
    {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : CombinedRoutesRel c₀ hosts ctor link ip g₁ h₁ g₂ h₂) (now : U64) :
    (∃ p link' es₁, StackDriven.Prepare.linkTakes.pull link now = ok (p, link') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      CombinedRoutesRel c₀ hosts ctor link' ip (g₁ ++ es₁) (h₁ ++ Machines.Calls.pulled p) g₂ h₂ ∧
      (∀ x, p = .Up x →
        pullsLeft now link' < pullsLeft now link ∧
        ∀ why, ∃ link'' es₁', StackDriven.Prepare.linkTakes.refused link' now why = ok link'' ∧
          CombinedRoutesRel c₀ hosts ctor link'' ip (g₁ ++ es₁ ++ es₁')
            (h₁ ++ [.up (.record x), .above (.refusal why)]) g₂ h₂)) ∧
    (let token := if ip.failed_v6 = 0#u64 then none else some ip.failed_v6
     Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
       (StackEffect.Tx.ipMem R MB) ip = ok (token, { ip with failed_v6 := 0#u64 }) ∧
     CombinedRoutesRel c₀ hosts ctor link { ip with failed_v6 := 0#u64 } g₁ h₁ g₂
       (h₂ ++ token.toList.map fun t => .failedUp t.val)) ∧
    ((StackDriven.Prepare.ipTakes R MB).pull ip now = ok (.Nothing, ip) ∧
      ∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed) := by
  obtain ⟨p, link', es₁, hpull, hcases, hrel1', href⟩ := linkConfigRel_pull_step now rel.linkRel
  have hTake := rel.ipRel.take_failed_v6_step
  have hIpPull := rel.ipRel.pull_step now
  refine ⟨⟨p, link', es₁, hpull, hcases, ⟨hrel1', rel.ipRel⟩, fun x hx => ?_⟩,
    ⟨hTake.1, ⟨rel.linkRel, hTake.2⟩⟩, hIpPull.1, hIpPull.2.2⟩
  obtain ⟨hDec, hRef⟩ := href x hx
  refine ⟨hDec, fun why => ?_⟩
  obtain ⟨link'', es₁', hrunRef, hrel1''⟩ := hRef why
  exact ⟨link'', es₁', hrunRef, ⟨hrel1'', rel.ipRel⟩⟩

end JointConfigure

#print axioms CombinedRoutesRel.of_initial
#print axioms CombinedRoutesRel.pending_reports_agree
#print axioms combined_configure_establishes_loop2_clock
#print axioms combined_configure_establishes_configure6_scope
#print axioms IpCombinedGuard.to_scope6
#print axioms IpCombinedGuard.of_ipInv_false
#print axioms IpCombinedGuard.of_ipInv_true
#print axioms applyCombinedIpCall_ipRoutesStep
#print axioms applyLinkRoutesCall_of_direct
#print axioms lift_combined_routes_api
#print axioms lift_combined_to_addressed_config_api
#print axioms configure_loop1_preserves_combinedRoutesRel
#print axioms stack_configure_preserves_combinedRoutesRel
#print axioms stack_configure_combined_true_witness
#print axioms stack_configure_combined_false_witness
#print axioms combinedRoutesRel_report_paths

end StackGlue.Poll
