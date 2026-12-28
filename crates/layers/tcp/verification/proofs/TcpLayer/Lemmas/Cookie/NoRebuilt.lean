import RfcFormTcpHost

import RfcFormTcpHost.Facts4
/-! # No rebuilt entry without a cookie tag

`Inc.Ok` reads a connection log's endpoint rules with the cookie flag
`c.own.any Ev.isRebuilt` (RFC 4987 3.6: a connection opened from a SYN cookie
rebuilds its <SYN> and <SYN,ACK>). The host rules allow a rebuilt entry only
with a cookie tag (`cookieOpensOk_none_iff`), so under `HostReads` with no tag
every record's own events have none and the flag is `false`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

/-- Closes `∀ x ∈ xs, ∀ en, x.ev ≠ .rebuilt en` for a list of tags written out
or mapped from entries: none of them is rebuilt. -/
macro "no_rebuilt_tags" : tactic =>
  `(tactic| (intro x hx en h
             first
             | (simp only [List.mem_map] at hx
                obtain ⟨_, -, rfl⟩ := hx
                first | cases h | exact Ev.noConfusion h)
             | (simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | cases h | exact Ev.noConfusion h)
             | (simp only [List.mem_cons, List.mem_map] at hx
                rcases hx with rfl | ⟨_, -, rfl⟩ <;> first | cases h | exact Ev.noConfusion h)))

/-- Closes `∀ e ∈ es, ∀ en, e ≠ .rebuilt en` for events written out or mapped
from entries: none of them is rebuilt. -/
macro "no_rebuilt_evs" : tactic =>
  `(tactic| (intro _ he _ h; subst h; simp at he))

namespace TcpProtoSpec

/-- The cookie flag only relaxes the pending RTT rule: a log with no
obligation pending without it has none pending with it. -/
theorem NoPendingEndpointObligations.withCookie {Message : Type} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (h : NoPendingEndpointObligations cfg a tr reopened) (cookie : Bool) :
    NoPendingEndpointObligations cfg a tr reopened cookie := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun i j s n x m hij hs hx _ => h11 i j s n x m hij hs hx (Or.inl rfl), h12, h13⟩

/-- No obligation pending, read with one cookie flag, read with an equal one. -/
theorem NoPendingEndpointObligations.cookie_eq {Message : Type} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened c₁ c₂ : Bool}
    (h : NoPendingEndpointObligations cfg a tr reopened c₁) (same : c₁ = c₂) :
    NoPendingEndpointObligations cfg a tr reopened c₂ :=
  same ▸ h

end TcpProtoSpec

namespace TcpLayerCookie

variable {Message : Type}

theorem conn_mem_of_mem_subLog {nm : Nat} {x : Tagged Message}
    {log : List (HostEv Message)} (h : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => cases h
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at h
      split at h
      · rename_i same
        subst same
        rcases List.mem_cons.mp h with rfl | later
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih later)
      · exact List.mem_cons_of_mem _ (ih h)
    | _ => exact List.mem_cons_of_mem _ (ih (by simpa only [subLog] using h))

/-- Under `HostReads` with no cookie tag, no record's own events hold a
rebuilt entry: the cookie flag of `Inc.Ok` is `false`. -/
theorem own_rebuilt_false {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs) {nm : Nat} (named : nm ∈ names log)
    {c : Inc Message} (mem : c ∈ cs nm) : c.own.any Ev.isRebuilt = false := by
  have noneRebuilt := (cookieOpensOk_none_iff log cs).mp reads.2.cookieOpensOk
  rw [List.any_eq_false]
  intro e inOwn isRebuilt
  have flat : e ∈ ((cs nm).map fun d => d.own).flatten :=
    List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, mem, rfl⟩, inOwn⟩
  rw [← (reads.1 nm named).ownEvents] at flat
  obtain ⟨x, inSub, rfl⟩ := List.mem_map.mp flat
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog inSub)
  cases hx : x.ev with
  | rebuilt en => exact noneRebuilt i nm x en at_i hx
  | _ => rw [hx] at isRebuilt; cases isRebuilt

/-- Under `HostReads` with no cookie tag, no event of a record is rebuilt. -/
theorem not_rebuilt_of_reads {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs) {nm : Nat} {x : Tagged Message}
    (member : x ∈ subLog nm log) (en : Entry Message) : x.ev ≠ .rebuilt en := by
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp (conn_mem_of_mem_subLog member)
  exact (cookieOpensOk_none_iff log cs).mp reads.2.cookieOpensOk i nm x en at_i

/-- Without a tag, `CookieOpensOk` reads no connection log: it holds for any. -/
theorem cookieOpensOk_none_congr {log : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : CookieOpensOk none log cs) : CookieOpensOk none log cs' :=
  (cookieOpensOk_none_iff log cs').mpr ((cookieOpensOk_none_iff log cs).mp h)

/-- Without a tag, `CookieOpensOk` holds of a log extended by events none of
which is rebuilt. -/
theorem cookieOpensOk_none_append {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} (h : CookieOpensOk none log cs)
    (fresh : ∀ e ∈ suf, ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en) :
    CookieOpensOk none (log ++ suf) cs' := by
  have old := (cookieOpensOk_none_iff log cs).mp h
  refine (cookieOpensOk_none_iff (log ++ suf) cs').mpr fun i nm x en at_i => ?_
  by_cases before : i < log.length
  · rw [List.getElem?_append_left before] at at_i
    exact old i nm x en at_i
  · rw [List.getElem?_append_right (by omega)] at at_i
    exact fresh _ (List.mem_of_getElem? at_i) nm x en rfl

/-- Without a tag, `CookieOpensOk` holds of a log with one more event that is
not rebuilt. -/
theorem cookieOpensOk_none_snoc {log : List (HostEv Message)} {e : HostEv Message}
    {cs cs' : Nat → List (Inc Message)} (h : CookieOpensOk none log cs)
    (fresh : ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en) :
    CookieOpensOk none (log ++ [e]) cs' :=
  cookieOpensOk_none_append h fun e' member => by
    rw [List.mem_singleton] at member
    subst member
    exact fresh

/-- Without a tag, `CookieOpensOk` says no event of the log is rebuilt. -/
theorem cookieOpensOk_none_iff_mem (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) :
    CookieOpensOk none log cs ↔ ∀ e ∈ log, ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en := by
  rw [cookieOpensOk_none_iff]
  constructor
  · intro h e he nm x en same
    subst same
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact h i nm x en hi
  · intro h i nm x en hi
    exact h _ (List.mem_of_getElem? hi) nm x en rfl

/-- Without a tag, inserting an event that is not a connection's keeps `CookieOpensOk`. -/
theorem cookieOpensOk_none_insert_iff {pre post : List (HostEv Message)} {he : HostEv Message}
    {cs cs' : Nat → List (Inc Message)} (hnc : ∀ n x, he ≠ .conn n x) :
    CookieOpensOk none (pre ++ [he] ++ post) cs ↔ CookieOpensOk none (pre ++ post) cs' := by
  rw [cookieOpensOk_none_iff_mem, cookieOpensOk_none_iff_mem]
  constructor
  · intro h e he' nm x en same
    refine h e ?_ nm x en same
    simp only [List.mem_append, List.mem_singleton] at he' ⊢
    rcases he' with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  · intro h e he' nm x en same
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with (h1 | h1) | h1
    · exact h e (List.mem_append_left _ h1) nm x en same
    · subst h1; exact absurd same (hnc nm x)
    · exact h e (List.mem_append_right _ h1) nm x en same

/-- Events none of which is rebuilt keep the cookie flag of `Inc.Ok`. -/
theorem any_isRebuilt_append {own es : List (Ev Message)}
    (fresh : ∀ e ∈ es, e.isRebuilt = false) :
    (own ++ es).any Ev.isRebuilt = own.any Ev.isRebuilt := by
  rw [List.any_append]
  have : es.any Ev.isRebuilt = false := List.any_eq_false.mpr fun e member h => by
    rw [fresh e member] at h; cases h
  rw [this, Bool.or_false]

/-- Entries logged as such hold no rebuilt event. -/
@[simp] theorem any_isRebuilt_map_entry (es : List (Entry Message)) :
    (es.map Ev.entry).any Ev.isRebuilt = false :=
  List.any_eq_false.mpr fun e member h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    cases h

/-- An entry logged as such keeps the cookie flag of `Inc.Ok`. -/
theorem any_isRebuilt_snoc_entry (own : List (Ev Message)) (e : Entry Message) :
    (own ++ [Ev.entry e]).any Ev.isRebuilt = own.any Ev.isRebuilt :=
  any_isRebuilt_append fun _ member => by
    rw [List.mem_singleton] at member
    subst member
    rfl

end TcpLayerCookie

/-- The endpoint rules read with one cookie flag are read with an equal one. -/
theorem TcpProtoSpec.EndpointTraceUntimed.cookie_eq {Secret Message : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {net : TcpProtoSpec.Network}
    {tolPpm : Nat} {cfg : TcpProtoSpec.EndpointConfig} {a : TcpProtoSpec.Agreed}
    {tr : List (TcpProtoSpec.Entry Message)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff c₁ c₂ : Bool}
    (trace : TcpProtoSpec.EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer
      handedOff c₁) (same : c₁ = c₂) :
    TcpProtoSpec.EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff c₂ :=
  same ▸ trace

set_option hygiene false in
/-- Closes `c.own.any Ev.isRebuilt = c'.own.any Ev.isRebuilt` for a log `c'` that is `c` with
entries of its own appended (one, two or three snocs, or a mapped list). -/
macro "cookie_flag" : tactic => `(tactic| first
  | rfl
  | exact (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  | exact ((TcpLayerCookie.any_isRebuilt_snoc_entry _ _).trans
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _)).symm
  | exact (((TcpLayerCookie.any_isRebuilt_snoc_entry _ _).trans
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _)).trans
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _)).symm
  | (refine (TcpLayerCookie.any_isRebuilt_append ?_).symm
     intro _ m
     obtain ⟨_, _, rfl⟩ := List.mem_map.mp m
     rfl)
  | (refine (TcpLayerCookie.any_isRebuilt_append ?_).symm
     intro _ m
     simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at m
     rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  | (set_option linter.unusedSimpArgs false in simp (config := { zetaDelta := true }) [List.any_append, Ev.isRebuilt]; done)
  | (set_option linter.unusedSimpArgs false in simp (config := { zetaDelta := true }) [TcpLayerTopFrame.Inc.appendOwn, List.any_append, Ev.isRebuilt]; done)
  | (set_option linter.unusedSimpArgs false in simp (config := { zetaDelta := true }) [TcpLayerTopRecoverable.extendLast, List.any_append, Ev.isRebuilt]; done)
  | (set_option linter.unusedSimpArgs false in simp (config := { zetaDelta := true }) [TcpLayerTopTimersTickReads.extendMany, List.any_append, Ev.isRebuilt]; done)
  | (set_option linter.unusedSimpArgs false in simp (config := { zetaDelta := true }) [TcpLayerTopDataGeneralGoLog.procInc, List.any_append, Ev.isRebuilt]; done))

/-- `exact_flag t` closes an endpoint-trace goal from `t` read with the log's cookie flag:
`t` without the flag (`withCookie`) or with the flag of a log the goal's extends by entries. -/
syntax "exact_flag " term : tactic
macro_rules
  | `(tactic| exact_flag $t) => `(tactic| first
      | exact $t
      | exact ($t).withCookie _
      | exact TcpProtoSpec.NoPendingEndpointObligations.withCookie $t _
      | (refine ($t).cookie_eq ?_; cookie_flag)
      | (refine TcpProtoSpec.NoPendingEndpointObligations.cookie_eq $t ?_; cookie_flag)
      | (refine TcpProtoSpec.NoPendingEndpointObligations.cookie_eq
          (TcpProtoSpec.NoPendingEndpointObligations.withCookie $t _) ?_; cookie_flag))

