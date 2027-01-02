import IpLayer.Top.Inside.SelfRest
import IpLayer.Top.RoutesRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.RecordHops4

/-! # First hops stay the same at rest

While a stack rests up to a later clock `u` before `U64.max`, no live static route
expires between the start of the rest and `u`, so every path keeps the same first
hops across the rest (`goesTo_at_rest_iff`). -/

open Aeneas Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State}
  {m : PublicModel p} {g : Program} {r : Records}

private theorem routeMatches4_iff_of_expires {t₁ t₂ : Nat} {dst : BitVec 32} {route : routes.Route4}
    (exp : t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val) :
    routeMatches4 t₁ dst (toSpecRoute4 route) ↔ routeMatches4 t₂ dst (toSpecRoute4 route) :=
  ⟨fun ⟨h, rest⟩ => ⟨exp.mp h, rest⟩, fun ⟨h, rest⟩ => ⟨exp.mpr h, rest⟩⟩

private theorem routeMatches6_iff_of_expires {t₁ t₂ : Nat} {dst : BitVec 128} {route : routes.Route6}
    (exp : t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val) :
    routeMatches6 t₁ dst (toSpecRoute6 route) ↔ routeMatches6 t₂ dst (toSpecRoute6 route) :=
  ⟨fun ⟨h, rest⟩ => ⟨exp.mp h, rest⟩, fun ⟨h, rest⟩ => ⟨exp.mpr h, rest⟩⟩

private theorem orderedRoute4Match_iff_of_expires {r4 : List routes.Route4} {dst : BitVec 32}
    {t₁ t₂ : Nat} {sel : Option U32}
    (exp : ∀ route ∈ r4, t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val) :
    OrderedRoute4Match r4 dst t₁ sel ↔ OrderedRoute4Match r4 dst t₂ sel := by
  have move {a b : Nat} (h : ∀ route ∈ r4, a < route.expires_at.val ↔ b < route.expires_at.val) :
      OrderedRoute4Match r4 dst a sel → OrderedRoute4Match r4 dst b sel := by
    cases sel with
    | none =>
      intro none_ route mem matchB
      exact none_ route mem ((routeMatches4_iff_of_expires (h route mem)).mpr matchB)
    | some _ =>
      rintro ⟨idx, row, win, gw⟩
      refine ⟨idx, row, ⟨win.idx_lt, win.row_eq, ?_, ?_, ?_⟩, gw⟩
      · exact (routeMatches4_iff_of_expires (h row (win.row_eq ▸ List.getElem_mem win.idx_lt))).mp
          win.matches_at
      · intro j hj matchB
        exact win.longest j hj
          ((routeMatches4_iff_of_expires (h _ (List.getElem_mem hj))).mpr matchB)
      · intro j hj matchB
        exact win.earliest j hj
          ((routeMatches4_iff_of_expires (h _ (List.getElem_mem (Nat.lt_trans hj win.idx_lt)))).mpr
            matchB)
  exact ⟨move exp, move fun route mem => (exp route mem).symm⟩

private theorem longestPrefixRoute6_iff_of_expires {r6 : List routes.Route6} {dst : BitVec 128}
    {t₁ t₂ : Nat} {sel : Option (BitVec 128)}
    (exp : ∀ route ∈ r6, t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val) :
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst t₁ sel ↔
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst t₂ sel := by
  have move {a b : Nat} (h : ∀ route ∈ r6, a < route.expires_at.val ↔ b < route.expires_at.val) :
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst a sel →
        LongestPrefixRoute6 (r6.map toSpecRoute6) dst b sel := by
    cases sel with
    | none =>
      intro none_ sr mem matchB
      obtain ⟨route, inR6, rfl⟩ := List.mem_map.mp mem
      exact none_ _ (List.mem_map_of_mem inR6)
        ((routeMatches6_iff_of_expires (h route inR6)).mpr matchB)
    | some _ =>
      rintro ⟨sr, mem, matchA, eqGw, maxLen⟩
      obtain ⟨route, inR6, rfl⟩ := List.mem_map.mp mem
      refine ⟨toSpecRoute6 route, List.mem_map_of_mem inR6,
        (routeMatches6_iff_of_expires (h route inR6)).mp matchA, eqGw, ?_⟩
      intro sr' mem' matchB'
      obtain ⟨route', inR6', rfl⟩ := List.mem_map.mp mem'
      exact maxLen _ (List.mem_map_of_mem inR6')
        ((routeMatches6_iff_of_expires (h route' inR6')).mpr matchB')
  exact ⟨move exp, move fun route mem => (exp route mem).symm⟩

private theorem orderedFirstHopWithStatic_iff_of_expires {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {st : HostPaths} {t₁ t₂ : Nat}
    {k : PathKey} {hop : List UInt8}
    (exp4 : ∀ route ∈ r4, t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val)
    (exp6 : ∀ route ∈ r6, t₁ < route.expires_at.val ↔ t₂ < route.expires_at.val) :
    OrderedFirstHopWithStatic cfg r4 r6 st t₁ k hop ↔
      OrderedFirstHopWithStatic cfg r4 r6 st t₂ k hop := by
  have move {a b : Nat}
      (h4 : ∀ route ∈ r4, a < route.expires_at.val ↔ b < route.expires_at.val)
      (h6 : ∀ route ∈ r6, a < route.expires_at.val ↔ b < route.expires_at.val) :
      OrderedFirstHopWithStatic cfg r4 r6 st a k hop →
        OrderedFirstHopWithStatic cfg r4 r6 st b k hop := by
    intro first
    have same (e : RouteEntry) : OrderedStandsAt cfg r4 r6 a e ↔ OrderedStandsAt cfg r4 r6 b e := by
      simp only [OrderedStandsAt, StandsUnder, orderedRoute4Match_iff_of_expires h4, longestPrefixRoute6_iff_of_expires h6]
    cases first with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal => exact .cached e remote found ((same e).mp stands) usable legal
    | static4 nh v4 remote noEntry matched legal =>
      exact .static4 nh v4 remote (fun e found stands => noEntry e found ((same e).mpr stands))
        ((orderedRoute4Match_iff_of_expires h4).mp matched) legal
    | static6 nh v6 remote noEntry matched legal =>
      exact .static6 nh v6 remote (fun e found stands => noEntry e found ((same e).mpr stands))
        ((longestPrefixRoute6_iff_of_expires h6).mp matched) legal
    | byDefault _ remote noEntry noStatic listed usable legal =>
      refine .byDefault _ remote (fun e found stands => noEntry e found ((same e).mpr stands)) ?_ listed usable legal
      revert noStatic
      cases k.ipv6
      · simpa using (orderedRoute4Match_iff_of_expires h4).mp
      · simpa using (longestPrefixRoute6_iff_of_expires h6).mp
  exact ⟨move exp4 exp6, move (fun route mem => (exp4 route mem).symm)
    (fun route mem => (exp6 route mem).symm)⟩

/-- At rest up to `u` before `U64.max`, a path has the same first hops at `u` as at any earlier
clock `start` not before the stack's clock. -/
theorem goesTo_at_rest_iff (stood : Stood o s n state m g r)
    {start u : U64} (clock : state.ifaceState.stack.last_now.val ≤ start.val)
    (later : start.val ≤ u.val) (rest : AtRest state u.val) (small : u.val < U64.max)
    {path : PathKey} {hop : List UInt8} :
    GoesTo s r u.val path hop ↔ GoesTo s r start.val path hop := by
  obtain ⟨_, _, _, _, ipRun, ipPast⟩ := (rest.lower stood.with_.reached stood.with_.table.ready).layers stood.with_.reached
  have routes := RoutesRest.of_wake ipRun (ipPast.elim (small.trans_eq ·.symm) id)
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨rest4, rest6⟩ := routes view reads
  rw [reads.stored] at rest4 rest6
  have ipClock : state.ifaceState.stack.ip.host.now.val ≤ start.val :=
    stood.with_.reached.lower.ready.ipClock.trans clock
  obtain ⟨_, _, _, _, _, _, at_⟩ := stood.with_.reached.ipRel.1
  have sameRoutes {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) :
      st.tried4 = view.tried4 ∧ st.tried6 = view.tried6 := by
    have runs := IpLayerTop.runs_any_start run.runs
    rw [stood.with_.holds.ip, stood.with_.records.ipLog] at runs
    obtain ⟨r4Eq, r6Eq⟩ := ipNativeRoutedRuns_tried_det runs at_.runsInit
    exact ⟨r4Eq.trans (at_.routes4Eq.trans (at_.inv.routed.reads4 reads).2.2.symm),
      r6Eq.trans (at_.routes6Eq.trans (at_.inv.routed.reads6 reads).2.2.symm)⟩
  have exp4 {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) :
      ∀ route ∈ st.tried4, u.val < route.expires_at.val ↔ start.val < route.expires_at.val := by
    intro route mem
    have held := mem_triedOrder.mp ((sameRoutes run).1 ▸ mem)
    exact ⟨later.trans_lt, fun after => rest4 route held (ipClock.trans_lt after)⟩
  have exp6 {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) :
      ∀ route ∈ st.routes6, u.val < route.expires_at.val ↔ start.val < route.expires_at.val := by
    intro route mem
    have held : route ∈ st.tried6 := mem_triedOrder.mpr mem
    rw [(sameRoutes run).2] at held
    exact ⟨later.trans_lt, fun after => rest6 route (mem_triedOrder.mp held) (ipClock.trans_lt after)⟩
  have inside {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) r.ipLog st) (address : List UInt8) :
      st.ToSelf s.ip u.val address ↔ st.ToSelf s.ip start.val address :=
    st.toSelf_same (fun route listed => exp4 run route listed) (fun route listed => exp6 run route (mem_triedOrder.mp listed))
        address
  exact ⟨fun ⟨st, run, leaves, first⟩ =>
      ⟨st, run, fun keeps => leaves (keeps.imp_right (inside run _).mpr), (orderedFirstHopWithStatic_iff_of_expires (exp4 run)
          (exp6 run)).mp first⟩,
    fun ⟨st, run, leaves, first⟩ =>
      ⟨st, run, fun keeps => leaves (keeps.imp_right (inside run _).mp), (orderedFirstHopWithStatic_iff_of_expires (exp4 run) (exp6 run)).mpr first⟩⟩

end StackAccept
