import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen

/-! # `CookieOpensOk` across an event that is not a connection's

A cookie open is three connection events in a row: the rebuilt <SYN>, the
rebuilt <SYN,ACK> and the <ACK> (`CookieOpensOk`, RFC 4987 §3.6). An event
that is not a connection's moves the later positions by one and leaves the
records the earlier prefix reads as they were (`held_insert_non_conn`,
`holds_insert_non_conn`).

* `cookieOpensOk_drop_non_conn`: dropping such an event keeps the rule.
* `cookieOpensOk_insert_non_conn`: inserting one keeps it, when the prefix
  before it ends no open halfway (`OpensClosed`, what the rule gives for the
  prefix alone: `opensClosed_of`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv (Msg)

set_option autoImplicit false

namespace TcpLayerCookieOpens

open TcpLayerTopHandshakeHostSpecs (held_insert_non_conn holds_insert_non_conn
  take_after_host_insert)

/-- Every rebuilt <SYN> of `pre` has its two partners inside `pre`. -/
def OpensClosed (pre : List (HostEv Msg)) : Prop :=
  ∀ i nm x r m, pre[i]? = some (.conn nm x) → x.ev = .rebuilt (.received r m) →
    i + 2 < pre.length

/-- A log that meets `CookieOpensOk` ends no open halfway. -/
theorem opensClosed_of {cookies : Option Cookie.Tag} {pre : List (HostEv Msg)}
    {cs : Nat → List (Inc Msg)} (h : CookieOpensOk cookies pre cs) : OpensClosed pre := by
  intro i nm x r m hi hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, two, _⟩ := h.1 i nm x r m hi hx
  exact (List.getElem?_eq_some_iff.mp two).1

section Positions

variable (pre post : List (HostEv Msg)) (he : HostEv Msg)

theorem ins_get_lt {j : Nat} (hj : j < pre.length) :
    (pre ++ [he] ++ post)[j]? = (pre ++ post)[j]? := by
  rw [List.append_assoc, List.getElem?_append_left hj, List.getElem?_append_left hj]

theorem ins_get_at : (pre ++ [he] ++ post)[pre.length]? = some he := by
  simp

theorem ins_get_ge {j : Nat} (hj : pre.length ≤ j) :
    (pre ++ [he] ++ post)[j + 1]? = (pre ++ post)[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right hj,
    show j + 1 - pre.length = (j - pre.length) + 1 by omega]
  simp

theorem ins_take_le {i : Nat} (hi : i ≤ pre.length) :
    (pre ++ [he] ++ post).take i = (pre ++ post).take i := by
  rw [List.append_assoc, List.take_append_of_le_length hi, List.take_append_of_le_length hi]

end Positions

variable {pre post : List (HostEv Msg)} {he : HostEv Msg} {cs : Nat → List (Inc Msg)}

/-- The records a prefix past the inserted event reads, with the event or without. -/
theorem held_take_ins (hnc : ∀ n x, he ≠ .conn n x) {i : Nat} (hi : pre.length ≤ i) :
    held cs ((pre ++ [he] ++ post).take (i + 1)) = held cs ((pre ++ post).take i) := by
  obtain ⟨t1, t2⟩ := take_after_host_insert pre post he hi
  rw [t1, t2, held_insert_non_conn cs pre _ he hnc]

theorem holds_take_ins (hnc : ∀ n x, he ≠ .conn n x) {i : Nat} (hi : pre.length ≤ i)
    (nm : Nat) (w : Lookup.Went AddressesRoutes.Address) :
    Holds cs ((pre ++ [he] ++ post).take (i + 1)) nm w ↔ Holds cs ((pre ++ post).take i) nm w := by
  obtain ⟨t1, t2⟩ := take_after_host_insert pre post he hi
  rw [t1, t2]
  exact holds_insert_non_conn cs pre _ he hnc nm w

/-- Dropping an event that is not a connection's keeps `CookieOpensOk`. -/
theorem cookieOpensOk_drop_non_conn {cookies : Option Cookie.Tag} (hnc : ∀ n x, he ≠ .conn n x)
    (h : CookieOpensOk cookies (pre ++ [he] ++ post) cs) :
    CookieOpensOk cookies (pre ++ post) cs := by
  obtain ⟨opens, rebuilt⟩ := h
  have notConn : ∀ nm x, (pre ++ [he] ++ post)[pre.length]? ≠ some (.conn nm x) := by
    intro nm x same
    rw [ins_get_at] at same
    exact hnc nm x (Option.some.inj same)
  refine ⟨?_, ?_⟩
  · intro i nm x r m hi hx
    by_cases hlt : i < pre.length
    · obtain ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩ :=
        opens i nm x r m ((ins_get_lt pre post he hlt).trans hi) hx
      have h1 : i + 1 < pre.length := by
        by_contra hc
        exact notConn nm _ (by rw [show pre.length = i + 1 by omega]; exact one)
      have h2 : i + 2 < pre.length := by
        by_contra hc
        exact notConn nm _ (by rw [show pre.length = i + 2 by omega]; exact two)
      rw [ins_get_lt pre post he h1] at one
      rw [ins_get_lt pre post he h2] at two
      rw [ins_take_le pre post he (Nat.le_of_lt hlt)] at noTcb listens
      exact ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩
    · have hge : pre.length ≤ i := Nat.le_of_not_lt hlt
      obtain ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩ :=
        opens (i + 1) nm x r m ((ins_get_ge pre post he hge).trans hi) hx
      rw [show i + 1 + 1 = (i + 1) + 1 from rfl, ins_get_ge pre post he (by omega)] at one
      rw [show i + 1 + 2 = (i + 2) + 1 by omega, ins_get_ge pre post he (by omega)] at two
      rw [held_take_ins hnc hge] at noTcb
      rw [holds_take_ins hnc hge] at listens
      exact ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩
  · intro i nm x e hi hx
    by_cases hlt : i < pre.length
    · rcases rebuilt i nm x e ((ins_get_lt pre post he hlt).trans hi) hx with
        received | ⟨s, sm, sent, pos, x', r, m, prev, prevEv⟩
      · exact Or.inl received
      · rw [ins_get_lt pre post he (by omega)] at prev
        exact Or.inr ⟨s, sm, sent, pos, x', r, m, prev, prevEv⟩
    · have hge : pre.length ≤ i := Nat.le_of_not_lt hlt
      rcases rebuilt (i + 1) nm x e ((ins_get_ge pre post he hge).trans hi) hx with
        received | ⟨s, sm, sent, -, x', r, m, prev, prevEv⟩
      · exact Or.inl received
      · rw [show i + 1 - 1 = i by omega] at prev
        rcases Nat.lt_or_ge pre.length i with hgt | hle
        · have back : (pre ++ [he] ++ post)[i]? = (pre ++ post)[i - 1]? := by
            rw [show i = (i - 1) + 1 by omega, ins_get_ge pre post he (by omega)]
            simp
          rw [back] at prev
          exact Or.inr ⟨s, sm, sent, by omega, x', r, m, prev, prevEv⟩
        · rw [show i = pre.length by omega] at prev
          exact absurd prev (notConn nm x')

/-- Inserting an event that is not a connection's after a prefix that ends no
open halfway keeps `CookieOpensOk`. -/
theorem cookieOpensOk_insert_non_conn {cookies : Option Cookie.Tag} (hnc : ∀ n x, he ≠ .conn n x)
    (closed : OpensClosed pre) (h : CookieOpensOk cookies (pre ++ post) cs) :
    CookieOpensOk cookies (pre ++ [he] ++ post) cs := by
  obtain ⟨opens, rebuilt⟩ := h
  have notConn : ∀ nm x, (pre ++ [he] ++ post)[pre.length]? ≠ some (.conn nm x) := by
    intro nm x same
    rw [ins_get_at] at same
    exact hnc nm x (Option.some.inj same)
  refine ⟨?_, ?_⟩
  · intro j nm x r m hj hx
    rcases Nat.lt_trichotomy j pre.length with hlt | heq | hgt
    · rw [ins_get_lt pre post he hlt] at hj
      have inPre : pre[j]? = some (.conn nm x) := by
        rwa [List.getElem?_append_left hlt] at hj
      have h2 := closed j nm x r m inPre hx
      obtain ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩ :=
        opens j nm x r m hj hx
      rw [← ins_get_lt pre post he (show j + 1 < pre.length by omega)] at one
      rw [← ins_get_lt pre post he h2] at two
      rw [← ins_take_le pre post he (Nat.le_of_lt hlt)] at noTcb listens
      exact ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩
    · rw [heq] at hj
      exact absurd hj (notConn nm x)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hge : pre.length ≤ i := by omega
      rw [ins_get_ge pre post he hge] at hj
      obtain ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩ :=
        opens i nm x r m hj hx
      rw [← ins_get_ge pre post he (show pre.length ≤ i + 1 by omega)] at one
      rw [← ins_get_ge pre post he (show pre.length ≤ i + 2 by omega),
        show i + 2 + 1 = i + 1 + 2 by omega] at two
      rw [← held_take_ins hnc hge] at noTcb
      rw [← holds_take_ins hnc hge] at listens
      exact ⟨p, tag, net, s, sm, y, my, peerMss, irs, localMss, l, keyed, network, pair, one, two,
        rt, st, confirms, noTcb, listens, takes, synSeg, action, listenOk, synAckSeg⟩
  · intro j nm x e hj hx
    rcases Nat.lt_trichotomy j pre.length with hlt | heq | hgt
    · rw [ins_get_lt pre post he hlt] at hj
      rcases rebuilt j nm x e hj hx with received | ⟨s, sm, sent, pos, x', r, m, prev, prevEv⟩
      · exact Or.inl received
      · rw [← ins_get_lt pre post he (show j - 1 < pre.length by omega)] at prev
        exact Or.inr ⟨s, sm, sent, pos, x', r, m, prev, prevEv⟩
    · rw [heq] at hj
      exact absurd hj (notConn nm x)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hge : pre.length ≤ i := by omega
      rw [ins_get_ge pre post he hge] at hj
      rcases rebuilt i nm x e hj hx with received | ⟨s, sm, sent, pos, x', r, m, prev, prevEv⟩
      · exact Or.inl received
      · rcases Nat.lt_or_ge pre.length i with g | g
        · have back : (pre ++ [he] ++ post)[i]? = (pre ++ post)[i - 1]? := by
            rw [show i = (i - 1) + 1 by omega, ins_get_ge pre post he (by omega)]
            simp
          rw [show i + 1 - 1 = i by omega, back]
          exact Or.inr ⟨s, sm, sent, by omega, x', r, m, prev, prevEv⟩
        · have same : i = pre.length := by omega
          subst same
          have last : pre[pre.length - 1]? = some (.conn nm x') := by
            rwa [List.getElem?_append_left (by omega)] at prev
          have := closed (pre.length - 1) nm x' r m last prevEv
          exact absurd this (by omega)

end TcpLayerCookieOpens
