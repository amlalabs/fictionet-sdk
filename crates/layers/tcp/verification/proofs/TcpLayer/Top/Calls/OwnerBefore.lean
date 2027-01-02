import TcpLayer.Lemmas.Late.HalfOpenStays
import TcpLayer.Lemmas.Recoverable.ListenStart
import TcpLayer.Top.Form.OwedAtOpening

/-! # The connection that opened before a call was there before it

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. Where the last connection of `ys` lives and opened in `tl₁`,
it is
the last one of `xs`, and lived there (`owner_before`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerReceiveGives TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {tl₁ tl₂ : List (Tagged Message)}
  {xs ys : List (Inc Message)} {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}

/-- An event that opens a connection is an active OPEN or a segment. -/
theorem dials_or_shows {nm : Nat} {y : Tagged Message} (opened : opens nm (.host (.conn nm y)) = true) :
    (∃ t here b route, y.ev = .entry (.user t (.openActive here b route))) ∨ proj (entries [y.ev]) ≠ [] := by
  obtain ⟨_, _, ev⟩ := y
  unfold opens at opened
  split at opened
  · next is => cases is; exact .inl ⟨_, _, _, _, rfl⟩
  · next is => cases is; exact .inr (List.cons_ne_nil _ _)
  · next is => cases is; exact .inr (List.cons_ne_nil _ _)
  · cases opened

/-- **The connection that opened before was the last one then**, for the same pair, with a part of its events. -/
theorem owner_before (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁) (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂)
    {front : List (Inc Message)} {c : Inc Message} (whole : ys = front ++ [c]) (live : ended c.proto = false)
    {nm : Nat} {a b : List (Tagged Message)} {y : Tagged Message} (split : tl₁ = a ++ y :: b)
    (opened : opens nm (.host (.conn nm y)) = true) {u w : List (Ev Message)}
    (before : a.map Tagged.ev = (front.map fun z => z.own).flatten ++ u) (own : c.own = u ++ y.ev :: w) :
    ∃ c₀, xs.getLast? = some c₀ ∧ ended c₀.proto = false ∧ c₀.proto <+: c.proto ∧ TagOk c₀.pair y ∧ y.ev ∈ c₀.own := by
  subst whole
  obtain ⟨⟨x₀, others, first, -, carried₀⟩, -⟩ := id one.reads
  -- Where it is for sure the owner of the event.
  have owner {init : List (Inc Message)} {c₀ : Inc Message} (parts : xs = init ++ [c₀])
      (early : TcpLayerTopRecoverable.total init ≤ a.length) : TagOk c₀.pair y ∧ y.ev ∈ c₀.own := by
    subst parts
    obtain ⟨d, inside, tag⟩ := one.reads.2.2.2.2.2.2.2.1 a.length y (by rw [split]; simp)
    have there : (((init.map fun z => z.own).flatten) ++ c₀.own)[a.length]? = some y.ev := by
      have := one.reads.2.2.2.2.2.1
      rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at this
      rw [← this, split]; simp
    rw [List.getElem?_append_right early] at there
    rw [TcpLayerTopRecoverable.incAt_append, ite_eq_right (Nat.not_lt.mpr early), incAt,
      ite_eq_left (show a.length - TcpLayerTopRecoverable.total init < _ from (List.getElem?_eq_some_iff.mp there).1)] at inside
    exact ⟨Option.some.inj inside ▸ tag, List.mem_of_getElem? there⟩
  have parts : tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ (u ++ y.ev :: b.map Tagged.ev) := by
    rw [split, List.map_append, before]; simp
  have ownC : c.own = (u ++ y.ev :: b.map Tagged.ev) ++ tl₂.map Tagged.ev := by
    have := two.reads.2.2.2.2.2.1
    rw [List.map_append, parts, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        List.append_assoc] at this
    exact (List.append_cancel_left this).symm
  rcases dials_or_shows opened with ⟨t, here, bc, route, is⟩ | shows
  · -- An active OPEN is the first event of the record.
    obtain ⟨d, -, -, -, -, opens⟩ := two.reads.2.2.2.2.2.2.2.1 a.length y (by rw [split]; simp)
    obtain ⟨op, asks⟩ : ∃ op, y.opens = some op := by
      cases asks : y.opens with
      | none => rw [asks, is] at opens; exact opens.elim
      | some op => exact ⟨op, rfl⟩
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (two.openFirst _ y t here bc route op (by rw [split]; simp) is asks)
    obtain ⟨none_, rfl⟩ := List.append_eq_nil_iff.mp before.symm
    obtain rfl : front = [] := by
      cases front with
      | nil => rfl
      | cons z rest =>
        have over := ended_of_lt_pred two.reads.2.1 (k := 0) (z := z) (by simp) (by simp)
        have quiet : z.own = [] := List.flatten_eq_nil_iff.mp none_ _ (by simp)
        rw [Conn.proto, Conn.log, (first_of_recReads two.reads (z := z) (by simp)).2, quiet] at over
        cases over
    have protoC : c.proto = proj (entries (tl₁.map Tagged.ev)) ++ proj (entries (tl₂.map Tagged.ev)) := by
      rw [Conn.proto, Conn.log, (first_of_recReads two.reads (z := c) (by simp)).2, List.nil_append, ownC, entries_append,
          proj_append,
        parts]; rfl
    have events := one.reads.2.2.2.2.2.1
    rw [first, List.map_cons, List.flatten_cons] at events
    have on : x₀.proto <+: c.proto := by
      rw [protoC, events, entries_append, proj_append, Conn.proto, Conn.log, carried₀, List.append_assoc]
      exact List.prefix_append _ _
    have live₀ : ended x₀.proto = false := by
      obtain ⟨more, grown⟩ := on
      exact TcpLayerTopTimersTickReads.ended_of_ended_append_false (grown ▸ live)
    obtain rfl : others = [] := by
      by_contra more
      exact Bool.false_ne_true (live₀.symm.trans (ended_of_lt_pred one.reads.2.1 (k := 0) (by rw [first]; rfl) (by
        rw [first]; have := List.length_pos_iff.mpr more; simpa using this)))
    exact ⟨x₀, by rw [first]; rfl, live₀, on, owner (init := []) first (Nat.zero_le _)⟩
  · have now_ : current (front ++ [c]) tl₁.length = some (c, c.carried ++ (u ++ y.ev :: b.map Tagged.ev)) := by
      rw [show tl₁.length = (tl₁.map Tagged.ev).length from (List.length_map _).symm, parts, List.length_append, current_in_last,
        ownC, List.take_left' rfl]
    obtain ⟨c₀, last₀, proto, ⟨rest, whole⟩, size⟩ := events_before one.reads two.reads two.stays one.cleanReopen one.cleanListen
      two.cleanListen (by simp) live now_ fun none_ => shows (by
        rw [← List.singleton_append (l := b.map Tagged.ev)] at none_
        simp only [entries_append, proj_append, List.append_eq_nil_iff] at none_
        exact none_.2.2.1)
    have more : c.proto = c₀.proto ++ proj (entries rest) := by rw [proto, ← proj_append, ← entries_append, whole]; rfl
    obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last₀
    refine ⟨c₀, last₀, TcpLayerTopTimersTickReads.ended_of_ended_append_false (more ▸ live), ⟨_, more.symm⟩, owner rfl ?_⟩
    have size : init.length = front.length := by simpa using size
    have same := front_events one.reads two.reads one.cleanReopen one.cleanListen front.length (by simp [size])
    rw [List.take_left' size, List.take_left' rfl, ← proj_entries_flatten, ← proj_entries_flatten] at same
    by_contra past
    -- The connections before `c₀` have the events of those before `c`, and no more.
    have events := one.reads.2.2.2.2.2.1
    rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, split, List.append_cons,
        List.map_append] at events
    obtain ⟨extra, within⟩ := List.prefix_of_prefix_length_le ⟨_, events⟩ (List.prefix_append _ _) (by
      rw [List.length_map, List.length_append]; exact Nat.lt_of_not_le past)
    rw [← within, List.map_append, before] at same
    have := congrArg List.length same
    simp only [List.map_singleton, entries_append, proj_append, List.length_append] at this
    exact shows (List.length_eq_zero_iff.mp (by omega))

end TcpTop
