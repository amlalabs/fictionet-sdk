import RfcFormLinkCalls.Step

/-! # A host that remembers fewer of its ARP requests may do all that one that remembers more may

Two rules read the request times: the second between two requests for one address (RFC 1122 2.3.2.1), and
that an answer from an address the station asked for is added to its table (`Arp.OptionalChecks.adds`). Both
ask less when fewer requests are remembered. -/

open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

/-- The rule's state with `asked` for the requests it remembers. -/
def remembering (asked : List (_root_.Link.Bytes × Nat)) (q : State) : State :=
  { q with arp := { q.arp with asked } }

private theorem station_fewer {c : _root_.Link.Station.Config} {q q' : _root_.Link.Station.State}
    {e : _root_.Link.Station.Ev} {asked : List (_root_.Link.Bytes × Nat)} (fewer : asked.Sublist q.asked)
    (step : _root_.Link.Station.Step c q e q') : ∃ asked', asked'.Sublist q'.asked ∧
      _root_.Link.Station.Step c { q with asked } e { q' with asked := asked' } := by
  cases e with
  | arp b f t chk p =>
    obtain ⟨a, b, c, d, e, may, f, rfl⟩ := step
    exact ⟨asked, fewer, a, b, c, d, e, may.imp id fun none_ x member => none_ x (fewer.subset member), f, rfl⟩
  | request t target p r w =>
    obtain ⟨a, b, c, d, spaced, rfl⟩ := step
    refine ⟨asked ++ [(target, t)], fewer.append (.refl _), a, b, c, d, ?_, rfl⟩
    exact spaced.sublist (((fewer.filter _).map _).append (.refl _))
  | bad _ _ => obtain ⟨a, rfl⟩ := step; exact ⟨asked, fewer, a, rfl⟩
  | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ => obtain ⟨a, b, c, rfl⟩ := step; exact ⟨asked, fewer, a, b, c, rfl⟩
  | reply _ _ => obtain ⟨o, rest, a, b, rfl⟩ := step; exact ⟨asked, fewer, o, rest, a, b, rfl⟩
  | send _ _ => obtain ⟨a, rfl⟩ := step; exact ⟨asked, fewer, a, rfl⟩
  | flush _ _ _ => obtain ⟨a, b, c, rfl⟩ := step; exact ⟨asked, fewer, a, b, c, rfl⟩
  | forget _ _ => obtain ⟨a, rfl⟩ := step; exact ⟨asked, fewer, a, rfl⟩
  | taken => cases step; exact ⟨asked, fewer, rfl⟩

/-- Go through a rule that reads no request time, part by part. -/
local syntax "same_rule " term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| same_rule $asked $h) => `(tactic| first
      | exact $h
      | exact congrArg (remembering $asked) $h
      | exact ⟨by same_rule $asked (And.left $h), by same_rule $asked (And.right $h)⟩
      | exact Exists.elim $h fun x held => ⟨x, by same_rule $asked held⟩
      | exact Or.elim $h (fun held => .inl (by same_rule $asked held)) (fun held => .inr (by same_rule $asked held)))

/-- Such a rule leaves the requests as they are. -/
local syntax "same_asked " term:max : tactic
macro_rules
  | `(tactic| same_asked $h) => `(tactic| first
      | exact (congrArg (fun q : State => q.arp.asked) $h :)
      | exact And.elim (fun left right => by first | same_asked right | same_asked left) $h
      | exact Exists.elim $h fun x held => by same_asked held
      | exact Or.elim $h (fun held => by same_asked held) (fun held => by same_asked held))

private theorem send6_fewer {c : Config} {q q' : State} {asked : List (_root_.Link.Bytes × Nat)} {t : Nat}
    {f : StackBoundary.Frame} {hop : Ip6} {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (fewer : asked.Sublist q.arp.asked) (step : Step c q (.send6 t f hop r w) q') :
    ∃ asked', asked'.Sublist q'.arp.asked ∧
      Step c (remembering asked q) (.send6 t f hop r w) (remembering asked' q') := by
  obtain ⟨a, b, c, d, e, g, i, j, m, k, next⟩ := step
  dsimp only at next
  by_cases group : isMulticast hop = true
  · have plain : (isMulticast hop || isMulticast (ip6At f.bytes 24) || isUnspecified (ip6At f.bytes 24)) = true := by
      rw [group]; rfl
    rw [ite_eq_left group, ite_eq_left plain] at next
    cases next
    refine ⟨asked, fewer, a, b, c, d, e, g, i, j, m, k, ?_⟩
    dsimp only
    rw [ite_eq_left group, ite_eq_left plain]
    rfl
  · rw [ite_eq_right group] at next
    obtain ⟨en, mac, held, ready, known, sent, rfl⟩ := next
    by_cases plain : (isMulticast hop || isMulticast (ip6At f.bytes 24) || isUnspecified (ip6At f.bytes 24)) = true
    · refine ⟨asked, by rw [ite_eq_left plain]; exact fewer, a, b, c, d, e, g, i, j, m, k, ?_⟩
      dsimp only
      rw [ite_eq_right group, ite_eq_left plain, ite_eq_left plain]
      exact ⟨en, mac, held, ready, known, sent, rfl⟩
    · refine ⟨asked, by rw [ite_eq_right plain]; exact fewer, a, b, c, d, e, g, i, j, m, k, ?_⟩
      dsimp only
      rw [ite_eq_right group, ite_eq_right plain, ite_eq_right plain]
      exact ⟨en, mac, held, ready, known, sent, rfl⟩

theorem step_fewer {c : Config} {q q' : State} {e : Ev} {asked : List (_root_.Link.Bytes × Nat)}
    (fewer : asked.Sublist q.arp.asked) (step : Step c q e q') :
    ∃ asked', asked'.Sublist q'.arp.asked ∧ Step c (remembering asked q) e (remembering asked' q') := by
  cases e with
  | station e =>
    obtain ⟨arp', m, took, missed, rfl, rest⟩ := step
    obtain ⟨asked', fewer', took'⟩ := station_fewer fewer took
    exact ⟨asked', fewer', _, m, took', missed, rfl, rest⟩
  | address4 rq =>
    cases rq with
    | withdraw _ => cases step; exact ⟨asked, fewer, rfl⟩
    | install a =>
      have next : q'.arp = q.arp := by rw [step]; split <;> rfl
      refine ⟨asked, by rw [next]; exact fewer, ?_⟩
      refine (congrArg (remembering asked) step).trans ?_
      exact apply_ite (remembering asked) _ _ _
  | nd b f t ip icmp out disableIpv6 declined router =>
    obtain ⟨a, b, c, d, e, m, g, next⟩ := step
    cases out with
    | routerRedirect => cases next
    | discard =>
      cases declined with
      | true => cases next
      | false => obtain ⟨off, rfl⟩ := next; exact ⟨asked, fewer, a, b, c, d, e, m, g, off, rfl⟩
    | accept body os =>
      obtain ⟨n', took, off, rfl⟩ := next
      exact ⟨asked, fewer, a, b, c, d, e, m, g, n', took, off, rfl⟩
  | send6 t f hop r w => exact send6_fewer fewer step
  | up u selected =>
    obtain ⟨pre, post, a, next⟩ := step
    dsimp only at next
    split at next
    · next full =>
      obtain ⟨told, rfl⟩ := next
      refine ⟨asked, fewer, pre, post, a, ?_⟩
      exact (ite_eq_left full).mpr ⟨told, rfl⟩
    · next full =>
      cases next
      refine ⟨asked, fewer, pre, post, a, ?_⟩
      exact (ite_eq_right full).mpr rfl
  | evict t claim a =>
    obtain ⟨a, b, c, d, m, e, next⟩ := step
    refine ⟨asked, (?_ : q'.arp.asked = q.arp.asked) ▸ fewer, a, b, c, d, m, e, ?_⟩ <;> cases claim
    all_goals first | same_asked next | same_rule asked next
  | deviceRefusedOwn f dropped =>
    cases dropped with
    | reply _ _ | request _ _ _ _ _ =>
      obtain ⟨arp', m, took, missed, rfl, bare⟩ := step
      obtain ⟨asked', fewer', took'⟩ := station_fewer fewer took
      exact ⟨asked', fewer', _, m, took', missed, rfl, bare⟩
    | _ =>
      refine ⟨asked, (?_ : q'.arp.asked = q.arp.asked) ▸ fewer, ?_⟩
      · same_asked step
      · same_rule asked step
  | _ =>
    refine ⟨asked, (?_ : q'.arp.asked = q.arp.asked) ▸ fewer, ?_⟩
    · same_asked step
    · same_rule asked step

end LinkLayerForm
