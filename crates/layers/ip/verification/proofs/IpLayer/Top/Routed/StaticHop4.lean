import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routed.PathsHop

/-! # The IPv4 first hop with a chosen static route

The RFC first hop of the host whose router is the chosen static route is the native
`hop4Routed`, with a Redirect in force or not. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- Every cached IPv4 route entry in `st.routes` corresponds to the host's
active single-entry IPv4 Redirect (`redir`), with no stale non-redirect IPv4
entries. Holds initially (`routes = []`), after every `.commit`, and is
preserved by every arrival, refusal, expiry, and IPv6 reconfiguration step. -/
def NoStaleRoute4 (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) : Prop :=
  ∀ e ∈ st.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val

theorem noStaleRoute4_nil (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : st.routes = []) : NoStaleRoute4 redir st := by
  intro e he; rw [h] at he; cases he

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}

/-- Off the link, a router may be a first hop when it is no broadcast address. -/
private theorem gateway_iff {k : PathKey} (v4 : k.ipv6 = false)
    (off : direct (hostOf c e4 e6 g4 g6) false k.source k.destination = false) (gateway : U32) (hop : List UInt8) :
    hop = natBytes 4 gateway.val ∧ LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k hop ↔
      ∃ y, gatewayHop4 e4 gateway = some y ∧ hop = natBytes 4 y.val := by
  unfold gatewayHop4
  constructor
  · rintro ⟨rfl, legal⟩
    exact ⟨gateway, by simp [not_bcastHop4_of_legal c e4 e6 g4 g6 k v4 off gateway legal], rfl⟩
  · rintro ⟨y, gives, rfl⟩
    split_ifs at gives with broadcast
    cases gives
    exact ⟨rfl, legal_of_not_bcastHop4 c e4 e6 g4 g6 k v4 gateway (Bool.eq_false_iff.mpr broadcast)⟩

/-- The default router of the host with the static route `sg` that may be a first hop is the one the routes give. -/
private theorem default_iff {k : PathKey} (v4 : k.ipv6 = false)
    (off : direct (hostOf c e4 e6 g4 g6) false k.source k.destination = false) (sg : Option U32) (hop : List UInt8) :
    hop ∈ defaultGateways (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) false ∧
        LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k hop ↔
      ∃ y, staticOrDefault4 c e4 sg = some y ∧ hop = natBytes 4 y.val := by
  cases sg with
  | some gateway => simpa [defaultGateways, hostConfigWithStatic, staticOrDefault4] using gateway_iff v4 off gateway hop
  | none =>
    by_cases zero : c.gateway4 = 0#u32
    · simp [defaultGateways, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf, staticOrDefault4, zero]
    · simpa [defaultGateways, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf, staticOrDefault4, zero]
        using gateway_iff v4 off c.gateway4 hop

/-- The router the routes give is the only default router of the host with the chosen static route. -/
theorem defaultGateways_of_routed {sg : Option U32} {router : U32} (routed : staticOrDefault4 c e4 sg = some router) :
    defaultGateways (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) false = [natBytes 4 router.val] := by
  cases sg with
  | some gateway =>
    simp only [staticOrDefault4, gatewayHop4] at routed
    split_ifs at routed
    cases routed
    rfl
  | none =>
    obtain ⟨some_, -, rfl⟩ := staticOrDefault4_none_eq_some.mp routed
    simp [defaultGateways, hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf, some_]

variable {redir : Option (U32 × U32 × U8 × U32)} {router : U32} {st : HostPaths}

/-- An entry of an IPv4 path that no Redirect gave is one by the default router, and the host has no static routes. -/
theorem RoutedPaths.plain4 {r4 : List routes.Route4} (paths : RoutedPaths c redir router st)
    (fresh : r4 = [] ∨ NoStaleRoute4 redir st) {k : PathKey} (v4 : k.ipv6 = false) {e : RouteEntry}
    (found : st.route k = some e) (plain : e.insteadOf = none) :
    r4 = [] ∧ c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val := by
  have key : e.key = k := by simpa using List.find?_some found
  have member := List.mem_of_find?_eq_some found
  refine ⟨fresh.resolve_right fun fresh => ?_, ?_⟩
  · obtain ⟨rs, rd, rt, rg, held, ekey, _⟩ := fresh e member (by rw [key, v4])
    cases found.symm.trans (key.symm.trans ekey ▸ paths.inForce rs rd rt rg held)
    cases plain
  · rcases paths.entries4 e member (by rw [key, v4]) with ⟨_, _, _, _, _, _, _, instead⟩ | ⟨some_, goes, _⟩
    · cases plain.symm.trans instead
    · exact ⟨some_, goes⟩

/-- As `firstHop_hostConfigWithStatic_iff_hop4Routed`, from what it needs of the entries that no Redirect gave. -/
private theorem firstHop_iff_of_plain (paths : RoutedPaths c redir router st) (usable : RedirUnicast e4 redir router)
    {sg : Option U32} {src dst : U32} {tos : U8}
    (plain4 : ∀ e, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some e → e.insteadOf = none →
      sg = none) (hop : List UInt8) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) st
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    ∃ y, hop4Routed c e4 router redir sg src dst tos = some y ∧ hop = natBytes 4 y.val := by
  let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have link : direct cfg false k.source k.destination = direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) k.source k.destination :=
    direct4_indep c e4 e6 g4 g6 _ _
  have alive (g : List UInt8) : ¬ Replaceable cfg st false g := fun no => by
    have := no.2.1; rw [paths.failed] at this; cases this
  cases here : direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
  | true =>
    have on : direct cfg false k.source k.destination = true := link.trans here
    rw [hop4Routed_direct here]
    refine ⟨fun first => ?_, by rintro ⟨_, same, rfl⟩; cases same; exact .onLink on⟩
    cases first with
    | onLink => exact ⟨dst, rfl, rfl⟩
    | cached _ off => cases on.symm.trans off
    | byDefault _ off => cases on.symm.trans off
  | false =>
    have off : direct cfg false k.source k.destination = false := link.trans here
    -- an entry that stands is the only first hop
    have stood {e : RouteEntry} (found : st.route k = some e) (stands : e.Stands cfg) :
        FirstHop cfg st k hop ↔ hop = e.gateway ∧ LinkBroadcastLegal cfg k hop := by
      refine ⟨fun first => ?_, by rintro ⟨rfl, legal⟩; exact .cached e off found stands (alive _) legal⟩
      cases first with
      | onLink on => cases off.symm.trans on
      | cached _ _ found' _ _ legal => cases found.symm.trans found'; exact ⟨rfl, legal⟩
      | byDefault _ _ noEntry => exact absurd (noEntry e found stands) (alive _)
    -- and without one the default router is
    have fallen (none_ : ∀ e, st.route k = some e → ¬ e.Stands cfg)
        (other : ∀ rg, redir = some (src, dst, tos, rg) → staticOrDefault4 c e4 sg ≠ some router) :
        FirstHop cfg st k hop ↔ ∃ y, hop4Routed c e4 router redir sg src dst tos = some y ∧ hop = natBytes 4 y.val := by
      rw [hop4Routed_routes here other, ← default_iff (k := k) rfl off]
      refine ⟨fun first => ?_, fun ⟨listed, legal⟩ =>
        .byDefault _ off (fun e found stands => absurd stands (none_ e found)) listed (alive _) legal⟩
      cases first with
      | onLink on => cases off.symm.trans on
      | cached e _ found stands => exact absurd stands (none_ e found)
      | byDefault _ _ _ listed _ legal => exact ⟨listed, legal⟩
    cases found : st.route k with
    | none => exact fallen (by simp [found]) fun rg held => by cases found.symm.trans (paths.inForce _ _ _ _ held)
    | some e =>
      have key : e.key = k := by simpa using List.find?_some found
      have member := List.mem_of_find?_eq_some found
      rcases paths.entries4 e member (by rw [key]) with ⟨rs, rd, rt, rg, held, ekey, goes, instead⟩ | ⟨some_, goes, plain⟩
      · obtain ⟨rfl, rfl, rfl⟩ : rs = src ∧ rd = dst ∧ rt = tos := by
          have same := ekey.symm.trans key
          exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source same)),
            UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination same)),
            UScalar.eq_of_val_eq (congrArg PathKey.tos same)⟩
        have stands : e.Stands cfg ↔ staticOrDefault4 c e4 sg = some router := by
          have listed := default_iff (c := c) (e6 := e6) (g4 := g4) (g6 := g6) (k := k) rfl off sg (natBytes 4 router.val)
          unfold RouteEntry.Stands
          rw [instead, key]
          constructor
          · intro stands
            obtain ⟨y, gives, same⟩ := listed.mp
              ⟨stands _ rfl, legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl router (usable _ _ _ _ held).2⟩
            rw [gives, UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) same)]
          · rintro gives _ ⟨⟩
            exact (listed.mpr ⟨router, gives, rfl⟩).1
        by_cases routed : staticOrDefault4 c e4 sg = some router
        · rw [stood found (stands.mpr routed), held, hop4Routed_redirect here routed, goes]
          exact gateway_iff (c := c) (g4 := g4) (g6 := g6) (k := k) rfl off rg hop
        · exact fallen (fun _ found' => by cases found.symm.trans found'; exact mt stands.mp routed) fun _ _ => routed
      · obtain rfl := plain4 e found plain
        rw [stood found (fun _ is => by rw [plain] at is; cases is), goes,
          hop4Routed_routes here fun rg held => (by cases found.symm.trans (paths.inForce _ _ _ _ held); cases plain),
          show staticOrDefault4 c e4 none = gatewayHop4 e4 c.gateway4 from ite_eq_right some_]
        exact gateway_iff (c := c) (g4 := g4) (g6 := g6) (k := k) rfl off c.gateway4 hop

/-- The first hops of an IPv4 path by the rules, at the host with the static route `sg`, are the native `hop4Routed`. -/
theorem firstHop_hostConfigWithStatic_iff_hop4Routed {r4 : List routes.Route4}
    (paths : RoutedPaths c redir router st) (usable : RedirUnicast e4 redir router)
    (fresh : r4 = [] ∨ NoStaleRoute4 redir st) (sg : Option U32) (none_ : r4 = [] → sg = none)
    (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) st
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
    ∃ y, hop4Routed c e4 router redir sg src dst tos = some y ∧ hop = natBytes 4 y.val :=
  firstHop_iff_of_plain paths usable (fun _ found plain => none_ (paths.plain4 fresh rfl found plain).1) hop

/-- Where the native lookup gives no hop there is none by the rules, unless an entry by the default router is left
on the path of a static route. -/
theorem no_firstHop_of_hop4Routed_none (paths : RoutedPaths c redir router st) (usable : RedirUnicast e4 redir router)
    {sg : Option U32} {src dst : U32} {tos : U8} (missing : hop4Routed c e4 router redir sg src dst tos = none)
    (left_ : sg ≠ none →
      (∀ e, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some e → e.insteadOf ≠ none) ∨
        c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true) :
    ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) st
      ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  rintro ⟨hop, first⟩
  by_cases plain4 : ∀ e, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some e →
      e.insteadOf = none → sg = none
  · obtain ⟨_, gives, _⟩ := (firstHop_iff_of_plain paths usable plain4 hop).mp first
    cases missing.symm.trans gives
  push Not at plain4
  obtain ⟨e, found, plain, given⟩ := plain4
  obtain ⟨-, some_, goes⟩ := paths.plain4 (.inl rfl) rfl found plain
  have broadcast := ((left_ given).resolve_left fun no => no e found plain).resolve_left some_
  have stands : e.Stands (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) := fun _ is => by cases plain.symm.trans is
  cases first with
  | onLink on => cases (hop4Routed_direct ((direct4_indep c e4 e6 g4 g6 _ _).symm.trans on)).symm.trans missing
  | cached _ off found' _ _ legal =>
    cases found.symm.trans found'
    exact illegal_of_bcastHop4 c e4 e6 g4 g6 _ rfl off _ broadcast (goes ▸ legal)
  | byDefault _ _ noEntry =>
    have failed := (noEntry e found stands).2.1
    rw [paths.failed] at failed
    cases failed

end IpLayerTop
