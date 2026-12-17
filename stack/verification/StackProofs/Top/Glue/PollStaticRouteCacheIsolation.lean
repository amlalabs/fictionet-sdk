import StackProofs.Top.Glue.PollEntryIpConfiguredState
import StackProofs.Top.Glue.PollIpv4StaticCacheObligations

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

private def redirectEntry (rs rd : U32) (rt : U8) (rg : U32) : RouteEntry :=
  ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩

def activeRedirect (redir : Option (U32 × U32 × U8 × U32)) : Option RouteEntry :=
  redir.map fun (rs, rd, rt, rg) => redirectEntry rs rd rt rg

/-- Provisional lookup view for a static route. Keep the active Redirect and
all entries of the other address family. -/
def staticRoutePathView (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32))
    (family : Bool) : HostPaths :=
  { st with routes := st.routes.filter (fun entry =>
      decide (entry.key.ipv6 ≠ family ∨ activeRedirect redir = some entry)) }

private theorem findKey_after_filter_of_kept {rows : List RouteEntry} {keep : RouteEntry → Bool}
    {k : PathKey} {entry : RouteEntry}
    (hFind : rows.find? (fun row => decide (row.key = k)) = some entry)
    (hKeep : keep entry = true) :
    (rows.filter keep).find? (fun row => decide (row.key = k)) = some entry := by
  induction rows with
  | nil => simp at hFind
  | cons row rest ih =>
      by_cases same : row.key = k
      · simp [same] at hFind
        subst row
        simp [hKeep, same]
      · simp [same] at hFind
        cases kept : keep row <;> simp [kept, same, ih hFind]

theorem staticRoutePathView_pathsInv {c : Config} {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} (family : Bool)
    (valid : ConfiguredPaths c redir st) : ConfiguredPaths c redir (staticRoutePathView st redir family) := by
  exact {
    failed := valid.failed, learned := valid.learned
    entries6 := fun entry member => valid.entries6 entry (List.mem_filter.mp member).1
    entries4 := fun entry member => valid.entries4 entry (List.mem_filter.mp member).1
    inForce := fun rs rd rt rg hRedirect =>
      findKey_after_filter_of_kept (valid.inForce rs rd rt rg hRedirect) (by
        change decide (_ ≠ family ∨ activeRedirect redir = some (redirectEntry rs rd rt rg)) = true
        simp [hRedirect, activeRedirect]) }

theorem staticRoutePathView_lookup_miss {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {k : PathKey}
    (noRedirect : ∀ entry, activeRedirect redir = some entry → entry.key ≠ k) :
    (staticRoutePathView st redir k.ipv6).route k = none := by
  rw [HostPaths.route, List.find?_eq_none]
  intro entry member
  obtain ⟨_, kept⟩ := List.mem_filter.mp member
  have eligible : entry.key.ipv6 ≠ k.ipv6 ∨ activeRedirect redir = some entry :=
    of_decide_eq_true kept
  intro matched
  have same : entry.key = k := of_decide_eq_true matched
  exact eligible.elim (fun distinct => distinct (congrArg PathKey.ipv6 same))
    (fun redirect => noRedirect entry redirect same)

theorem staticRoutePathView_lookup_other_family {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {k : PathKey} {family : Bool}
    (other : k.ipv6 ≠ family) :
    (staticRoutePathView st redir family).route k = st.route k := by
  cases found : st.route k with
  | none =>
      rw [HostPaths.route, List.find?_eq_none]
      have miss := List.find?_eq_none.mp found
      intro entry member
      exact miss entry (List.mem_filter.mp member).1
  | some entry =>
      have key : entry.key = k :=
        of_decide_eq_true (List.find?_some (p := fun row : RouteEntry => decide (row.key = k)) found)
      refine findKey_after_filter_of_kept found ?_
      simp [key, other]

/-- The active Redirect continues to fix the first hop for its own off-link
path in the provisional view. -/
theorem staticRoutePathView_redirect_firstHop {c : Config} {cfg : HostConfig} {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {rs rd : U32} {rt : U8} {rg : U32}
    {family : Bool} {hop : List UInt8}
    (valid : ConfiguredPaths c redir st) (hRedirect : redir = some (rs, rd, rt, rg))
    (remote : direct cfg false (natBytes 4 rs.val) (natBytes 4 rd.val) = false)
    (first : FirstHop cfg (staticRoutePathView st redir family)
      ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ hop) :
    hop = natBytes 4 rg.val := by
  have viewValid := staticRoutePathView_pathsInv family valid
  have found := (viewValid.inForce rs rd rt rg hRedirect)
  exact ipv4_firstHop_eq_cached_of_paths viewValid remote found first

/-- Off link, a selected static router is exactly the first hop in the
provisional view when there is no active Redirect for the path. -/
theorem staticRoutePathView_firstHop_iff {c : Config} {cfg : HostConfig} {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {k : PathKey} {router hop : List UInt8}
    (valid : ConfiguredPaths c redir st)
    (noRedirect : ∀ entry, activeRedirect redir = some entry → entry.key ≠ k)
    (remote : direct cfg k.ipv6 k.source k.destination = false)
    (routers : defaultGateways cfg k.ipv6 = [router]) :
    FirstHop cfg (staticRoutePathView st redir k.ipv6) k hop ↔
      hop = router ∧ LinkBroadcastLegal cfg k hop := by
  have miss := staticRoutePathView_lookup_miss (st := st) noRedirect
  constructor
  · intro first
    cases first with
    | onLink direct => rw [remote] at direct; cases direct
    | cached entry _ found _ _ => rw [miss] at found; cases found
    | byDefault gateway _ _ listed _ legal =>
        exact ⟨by simpa [routers] using listed, legal⟩
  · rintro ⟨same, legal⟩
    subst hop
    refine .byDefault router remote (fun entry found => ?_) (by simp [routers]) ?_ legal
    · rw [miss] at found
      cases found
    · intro failed
      have member := failed.2.1
      change router ∈ st.failed at member
      rw [valid.failed] at member
      exact List.not_mem_nil member

/-- The provisional send still creates the RFC cache entry. Restoring the
persistent routes preserves `ConfiguredPaths` and the send's other path fields. -/
theorem staticRoutePathView_restore {c : Config} {cfg : HostConfig} {st after : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {k : PathKey} {hop : List UInt8}
    (valid : ConfiguredPaths c redir st)
    (sent : CacheAfterSend cfg (staticRoutePathView st redir k.ipv6) k hop after) :
    ConfiguredPaths c redir { after with routes := st.routes } ∧
      ({ after with routes := st.routes } : HostPaths) = st := by
  have failed : after.failed = st.failed := sent.1
  have positive : after.positive = st.positive := sent.2.1
  have paths : after.paths = st.paths := sent.2.2.1
  have restored : ({ after with routes := st.routes } : HostPaths) = st := by
    cases st
    cases after
    simp_all
  exact ⟨restored.symm ▸ valid, restored⟩

#print axioms staticRoutePathView_pathsInv
#print axioms staticRoutePathView_lookup_miss
#print axioms staticRoutePathView_lookup_other_family
#print axioms staticRoutePathView_redirect_firstHop
#print axioms staticRoutePathView_firstHop_iff
#print axioms staticRoutePathView_restore

end StackGlue.Poll
