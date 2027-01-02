import LinkLayer.Lemmas.Nd.InOrder
import LinkLayer.Lemmas.Nd.ToldListed
import LinkLayer.Top.RestsAt
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.ParametersTold

/-! # The router that Link named to IP last is on its Default Router List

A router whose lifetime ends, or that says it is no router, leaves the list, and IP is told of the next one, or of none, in the
link's parameters. While no timer of Link runs out and no parameters wait for IP (`RestsAt`), the router in the last parameters
that Link handed up is on the list with lifetime left (`LinkConfigRel.router_listed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkLayerNdRecv LinkLayerReady LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory} {c₀ : _root_.Link.Calls.Config} {s start : lm.State} {l : List LinkConfigEv}
  {h : LinkCrossed} {cs : LinkConfigState} {t now : U64} {router : List UInt8}

/-- The router in the last parameters that the log hands up. -/
def routerNamed (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) : Option (List UInt8) :=
  ((l.flatMap (linkConfigRfc c₀).up).filterMap parametersUp).getLast?.bind (·.router)

/-- On Ethernet the router IP was told of last is listed, when the parameters wait for no place. -/
private theorem told_listed (ethernet : c₀.bareIp = false)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) : ToldListed c₀.maxOwedUp cs.state.nd := by
  induction runs with
  | nil start => subst start; exact nofun
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal | directAddress4 | directRequest6 => exact ih.step (c := effectiveConfig c₀ _) ethernet step.1
    | directSetIpv4Broadcasts | directSetAddress => obtain rfl := step; exact ih
    | directLearn4 => obtain ⟨-, rfl⟩ := step; exact ih

/-- The last parameters that the log hands up, or that Link still owes IP, name the router that it holds IP to be told of. -/
private theorem told_in_order (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    InOrder (l.flatMap (linkConfigRfc c₀).up) cs.state.nd := by
  induction runs with
  | nil start => subst start; exact .inr rfl
  | @snoc _ q _ e _ step ih =>
    rw [List.flatMap_append, List.flatMap_singleton]
    cases e with
    | normal => exact ih.step (c := effectiveConfig c₀ q) step.1
    | directAddress4 | directRequest6 =>
      exact (List.append_nil _).symm ▸ ih.tells (step_moves (c := effectiveConfig c₀ q) step.1 nofun).tells
    | directSetIpv4Broadcasts | directSetAddress => obtain rfl := step; exact (List.append_nil _).symm ▸ ih
    | directLearn4 => obtain ⟨-, rfl⟩ := step; exact (List.append_nil _).symm ▸ ih

/-- Of a settled link IP waits for no parameters, and one more notice has a place. -/
private theorem settled_owes (settled : LinkSettled t start (LinkEffect.advancedLink s t))
    {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (inv : StateInv c { s with now } q) : parametersIn q.nd.owedUp = [] ∧ c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
  have few : (toldUp s).length + _ ≤ 2 := settled.cache.few
  have room := settled.start.room
  have places : s.upward_notices = start.upward_notices := congrArg (·.2.2.1) settled.host.held
  have owed : q.nd.owedUp = (toldUp s).map readOwedUp := inv.owed_up_eq
  rw [owed, inv.maxOwedUp_eq]
  refine ⟨List.filterMap_eq_nil_iff.mpr fun u there => ?_, by simp [places]; omega⟩
  obtain ⟨item, inside, rfl⟩ := List.mem_map.mp there
  obtain ⟨_, rfl⟩ := settled.cache.told item inside
  rfl

/-- **The router in the last parameters that Link handed up is on its Default Router List**, with lifetime left at `t`. -/
theorem LinkConfigRel.router_listed (rel : LinkConfigRel c₀ { s with now } l h) (bound : c₀.configuredMtuBound = true)
    (rests : RestsAt t s) (early : t.val < U64.max)
    (named : routerNamed c₀ l = some router) :
    ∃ cs a till, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ a.toList = router ∧
      cs.state.nd.routers a = some till ∧ t.val < till := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨_, settled⟩ := rests
  obtain ⟨silent, room⟩ := settled_owes settled body.inv
  have local_ := (linkConfigRuns_parameters bound body.runs).1
  have listed := told_listed (c₀ := c₀) body.inv.bareIp_false body.runs
  obtain ⟨a, told, is⟩ : ∃ a, cs.state.nd.routerTold = some a ∧ a.toList = router := by
    rcases told_in_order body.runs with waits | last
    · rcases listed _ waits with there | ⟨-, full⟩
      · exact absurd (local_.listed _ there) (by decide)
      · exact absurd (room.symm.trans full) (by simp)
    · refine Option.map_eq_some_iff.mp (last.symm.trans (.trans ?_ named))
      rw [lastRouter, parametersIn, List.filterMap_append, ← parametersIn, ← parametersIn, silent, List.append_nil]; rfl
  obtain ⟨till, there⟩ := Option.isSome_iff_exists.mp
    ((listed a told).resolve_right fun full => absurd (room.symm.trans full.2) (by simp))
  refine ⟨cs, a, till, body.runs, is, there, ?_⟩
  rw [body.inv.routers_eq] at there
  obtain ⟨r, found, rfl⟩ := Option.map_eq_some_iff.mp there
  have lives := settled.cache.lives r (List.mem_of_find?_eq_some found)
  have some_ := List.find?_some found
  have reached := settled.reached
  simp only [Bool.and_eq_true] at some_
  simp only [lifetimeOver, some_.1, Bool.true_and, decide_eq_false_iff_not] at lives
  omega

/-- The router that Link named last is no group. -/
theorem LinkConfigRel.last_router_single (rel : LinkConfigRel c₀ s l h) (bound : c₀.configuredMtuBound = true) {hop : U128}
    (last : routerNamed c₀ l = some (ip6Of hop).toList) : hop.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨p, told, named⟩ := Option.bind_eq_some_iff.mp last
  obtain ⟨u, there, is⟩ := List.mem_filterMap.mp (List.mem_of_getLast? told)
  cases u <;> cases is
  obtain ⟨a, same, linkLocal⟩ := linkConfigRuns_router bound body.runs there named
  cases Vector.toList_inj.mp same
  exact (isLinkLocal_props linkLocal).2.2

end LinkLayerForm
