import LinkLayer.Top.Form.Ethernet.Recover
import LinkLayer.Top.Form.SettingAt

/-! # Places given away for a neighbor heard of, over any number of receives

`LinkPlacesForHeard` is about one receive. `LinkPlacesHeard` says the same of each event that gives a place away, so it holds
over receives one after the other (`LinkPlacesHeard.append`). -/

open LinkLayerState
open _root_.Link.Calls _root_.Link.Nd

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : Config} {l es more : List LinkConfigEv} {a x : Ip6}

/-- After the record `l`, the neighbor `x` has no entry. -/
def NoEntry (c₀ : Config) (l : List LinkConfigEv) (x : Ip6) : Prop :=
  ∃ cs, Machines.Rfc.Runs (fun y => y = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ cs.state.nd.cache x = none

/-- A message in `es` is from `x`, or a Redirect that names it. -/
def Heard (es : List LinkConfigEv) (x : Ip6) : Prop :=
  ∃ b f t ip icmp body os disable declined router,
    .normal (.nd b f t ip icmp (.accept body os) disable declined router) ∈ es ∧
      (ip.src = x ∨ ∃ destination, body = .redirect x destination)

/-- The event is a Redirect from `a` that names `x`. -/
def Redirects (e : LinkConfigEv) (a x : Ip6) : Prop :=
  ∃ b f t ip icmp destination os disable declined router,
    e = .normal (.nd b f t ip icmp (.accept (.redirect x destination) os) disable declined router) ∧ ip.src = a

/-- Where `es` gives a place away after `l`, it goes to a neighbor that a message of `es` names, and that had no entry then, or
none right before the Redirect that names it. -/
def LinkPlacesHeard (c₀ : Config) (l es : List LinkConfigEv) : Prop :=
  ∀ before e after, es = before ++ .normal e :: after → ¬ KeepsPlaces e → ∃ t claim a x, e = .evict t claim a ∧
    (claim = .peer x ∨ claim = .router x) ∧ Heard es x ∧
    (NoEntry c₀ (l ++ before) x ∨ ∃ earlier last, before = earlier ++ [last] ∧ Redirects last a x ∧ NoEntry c₀ (l ++ earlier) x)

theorem Heard.mono (heard : Heard es x) (sub : es ⊆ more) : Heard more x := by
  obtain ⟨b, f, t, ip, icmp, body, os, disable, declined, router, member, named⟩ := heard
  exact ⟨b, f, t, ip, icmp, body, os, disable, declined, router, sub member, named⟩

namespace LinkPlacesHeard

/-- Events that keep every place give none away. -/
theorem quiet (keep : ∀ e, .normal e ∈ es → KeepsPlaces e) : LinkPlacesHeard c₀ l es :=
  fun _ e _ split gives => absurd (keep e (by simp [split])) gives

/-- Settings and the clock give no place away. -/
theorem settings {t : Nat} (at_ : ∀ e ∈ es, SettingAt t e) : LinkPlacesHeard c₀ l es :=
  .quiet fun e here => by obtain rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := at_ _ here <;> trivial

/-- The device's "later" gives no place away. -/
theorem deferral {t : Nat} : LinkPlacesHeard c₀ l [.normal (.deferred t)] :=
  .quiet fun _ here => by obtain rfl := LinkConfigEv.normal.inj (List.mem_singleton.mp here); trivial

theorem append (first : LinkPlacesHeard c₀ l es) (next : LinkPlacesHeard c₀ (l ++ es) more) :
    LinkPlacesHeard c₀ l (es ++ more) := by
  intro before e after whole gives
  obtain ⟨rest, rfl, split⟩ | ⟨rest, rfl, split⟩ := List.append_eq_append_iff.mp whole
  · obtain ⟨t, claim, a, x, is, claims, heard, none_⟩ := next rest e after split gives
    refine ⟨t, claim, a, x, is, claims, heard.mono (List.subset_append_right ..), ?_⟩
    refine none_.imp (by rw [← List.append_assoc]; exact id) fun ⟨earlier, last, ends, redirects, none_⟩ => ?_
    exact ⟨es ++ earlier, last, by rw [ends, List.append_assoc], redirects, by rwa [← List.append_assoc]⟩
  · cases rest with
    | nil =>
      obtain ⟨t, claim, a, x, is, claims, heard, none_⟩ := next [] e after split.symm gives
      refine ⟨t, claim, a, x, is, claims, heard.mono (List.subset_append_right ..), .inl ?_⟩
      obtain none_ | ⟨earlier, last, ends, -⟩ := none_
      · simpa using none_
      · simp at ends
    | cons head tail =>
      obtain ⟨rfl, -⟩ := List.cons.inj split
      obtain ⟨t, claim, a, x, is, claims, heard, none_⟩ := first before e tail rfl gives
      exact ⟨t, claim, a, x, is, claims, heard.mono (List.subset_append_left ..), none_⟩

/-- One receive. -/
theorem of_receive (places : LinkPlacesForHeard c₀ l es) : LinkPlacesHeard c₀ l es := by
  obtain ⟨events, rfl, keep | ⟨pre, taken, post, claim, a, x, rfl, keep, none_, claims, takes⟩⟩ := places
  · exact quiet (by simpa using keep)
  · obtain ⟨before, after⟩ := List.forall_mem_append.mp keep
    rw [List.map_append, List.map_append]
    replace none_ : NoEntry c₀ (l ++ pre.map .normal ++ []) x := by rwa [List.append_nil]
    refine ((quiet (by simpa using before)).append ?_).append (quiet (by simpa using after))
    cases takes with
    | @before t t' b f ip icmp body os disable declined router named =>
      refine fun before e after split gives => ?_
      cases before with
      | nil =>
        cases split
        exact ⟨t, claim, a, x, rfl, claims, ⟨b, f, t', ip, icmp, body, os, disable, declined, router, by simp, named⟩,
          .inl none_⟩
      | cons _ rest =>
        obtain ⟨-, split⟩ := List.cons.inj split
        cases rest <;> simp at split
        obtain ⟨rfl, -⟩ := split
        exact absurd trivial gives
    | @redirected t t' b f ip icmp destination os disable declined router sender =>
      refine fun before e after split gives => ?_
      cases before with
      | nil => cases split; exact absurd trivial gives
      | cons _ rest =>
        obtain ⟨rfl, split⟩ := List.cons.inj split
        cases rest <;> simp at split
        obtain ⟨rfl, -⟩ := split
        exact ⟨t, claim, a, x, rfl, claims,
          ⟨b, f, t', ip, icmp, _, os, disable, declined, router, by simp, .inr ⟨destination, rfl⟩⟩,
          .inr ⟨[], _, rfl, ⟨b, f, t', ip, icmp, destination, os, disable, declined, router, rfl, sender⟩, none_⟩⟩

end LinkPlacesHeard

end LinkLayerForm
