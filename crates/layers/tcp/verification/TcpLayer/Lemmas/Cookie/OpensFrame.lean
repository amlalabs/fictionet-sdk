import RfcFormTcpHost

import RfcFormTcpHost.Facts4
/-! # The cookie opens of a log, read at any cookie tag

`CookieOpensOk tag log cs` says a rebuilt entry occurs only as the open of a
record in LISTEN from a cookie: the rebuilt <SYN>, the rebuilt <SYN,ACK> and
the <ACK>, in a row (RFC 4987 3.6). A step that appends events none of which
is rebuilt, and reads every earlier prefix of the log as before, keeps it:
the opens are where they were, and what each read (the pair's TCB, the
record in LISTEN) is read the same. With no tag this is
`cookieOpensOk_none_append`; these hold at every tag.

* `cookieOpensOk_append`, `cookieOpensOk_snoc`, `cookieOpensOk_congr`.
* `kept_eq_of_current`: the ports kept (`kept`) read the same when every
  record's current log reads the same.
* `rebuilt_received_or_sent`: a rebuilt event is a received or a sent
  segment.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookie

variable {Message : Type}

theorem mem_names_of_subLog_ne_nil' {nm : Nat} {log : List (HostEv Message)}
    (h : subLog nm log ≠ []) : nm ∈ names log := by
  induction log with
  | nil => exact absurd rfl h
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [subLog] at h
      by_cases same : n = nm
      · subst same; simp [names]
      · simp only [same, ↓reduceIte] at h
        simp only [names, List.mem_cons]
        exact Or.inr (ih h)
    | _ =>
      simp only [subLog] at h
      simpa only [names] using ih h

/-- With nothing awaited, a record's state lists no LISTEN. -/
theorem stateOf_none_listening (cs : List (Inc Message)) (k : Nat) :
    (stateOf cs k none).listening = [] := by
  unfold stateOf
  cases current cs k with
  | none => rfl
  | some p =>
    obtain ⟨c, l⟩ := p
    dsimp only
    split_ifs <;> rfl

/-- A record in LISTEN after `pre` is named in `pre`. -/
theorem mem_names_of_holds_listen {cs : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    {nm : Nat} {l : Lookup.Awaits AddressesRoutes.Address} (h : Holds cs pre nm (.listen l)) :
    nm ∈ names pre := by
  have aw : awaitsAt nm pre ≠ none := by
    intro none_eq
    unfold Holds recordAt at h
    rw [none_eq, stateOf_none_listening] at h
    cases h
  apply mem_names_of_subLog_ne_nil'
  intro nil
  apply aw
  simp [awaitsAt, nil]

/-- Readings of the records named in `pre` that agree give the same held records. -/
theorem held_eq_of_named {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    (same : ∀ n ∈ names pre, recordAt cs' pre n = recordAt cs pre n) :
    held cs' pre = held cs pre :=
  held_eq_of_recordAt same

/-- Readings of the records named in `pre` that agree give the same `Holds`. -/
theorem holds_of_named {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    (same : ∀ n ∈ names pre, recordAt cs' pre n = recordAt cs pre n) {nm : Nat}
    {l : Lookup.Awaits AddressesRoutes.Address} (h : Holds cs pre nm (.listen l)) : Holds cs' pre nm (.listen l) := by
  have named := mem_names_of_holds_listen h
  unfold Holds at h ⊢
  rw [same nm named]
  exact h

/-- **The cookie opens of a log, extended.** Events none of which is rebuilt,
appended to a log whose earlier prefixes read the same records, keep
`CookieOpensOk` at every tag. -/
theorem cookieOpensOk_append {tag : Option Cookie.Tag} {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} (h : CookieOpensOk tag log cs)
    (same : ∀ i < log.length, ∀ n ∈ names (log.take i),
      recordAt cs' (log.take i) n = recordAt cs (log.take i) n)
    (fresh : ∀ e ∈ suf, ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en) :
    CookieOpensOk tag (log ++ suf) cs' := by
  obtain ⟨opens, elsewhere⟩ := h
  have inLog : ∀ i nm (x : Tagged Message) (en : Entry Message), (log ++ suf)[i]? = some (.conn nm x) →
      x.ev = .rebuilt en → i < log.length ∧ log[i]? = some (.conn nm x) := by
    intro i nm x en at_i rebuilt
    by_cases hi : i < log.length
    · exact ⟨hi, by rwa [List.getElem?_append_left hi] at at_i⟩
    · rw [List.getElem?_append_right (by omega)] at at_i
      exact absurd rebuilt (fresh _ (List.mem_of_getElem? at_i) nm x en rfl)
  have keep : ∀ (j : Nat) (e : HostEv Message), log[j]? = some e → (log ++ suf)[j]? = some e := by
    intro j e at_j
    have hj : j < log.length := (List.getElem?_eq_some_iff.mp at_j).1
    rw [List.getElem?_append_left hj]
    exact at_j
  refine ⟨fun i nm x r m at_i rebuilt => ?_, fun i nm x e at_i rebuilt => ?_⟩
  · obtain ⟨hi, at_i⟩ := inLog i nm x _ at_i rebuilt
    obtain ⟨p, tg, net, s, sm, y, my, peerMss, irs, localMss, l, htag, hnet, hpair, h1, h2, hrt, hst,
      hconf, hnot, hholds, htakes, hrseg, hact, hlisten, hsseg⟩ := opens i nm x r m at_i rebuilt
    have take_eq : (log ++ suf).take i = log.take i := List.take_append_of_le_length (by omega)
    refine ⟨p, tg, net, s, sm, y, my, peerMss, irs, localMss, l, htag, hnet, hpair, keep _ _ h1,
      keep _ _ h2, hrt, hst, hconf, ?_, ?_, htakes, hrseg, hact, hlisten, hsseg⟩
    · rw [take_eq, held_eq_of_named (same i hi)]
      exact hnot
    · rw [take_eq]
      exact holds_of_named (same i hi) hholds
  · obtain ⟨hi, at_i⟩ := inLog i nm x e at_i rebuilt
    rcases elsewhere i nm x e at_i rebuilt with recv | ⟨s, sm, rfl, pos, x', r, m, before, isRecv⟩
    · exact Or.inl recv
    · exact Or.inr ⟨s, sm, rfl, pos, x', r, m, keep _ _ before, isRecv⟩

/-- `cookieOpensOk_append` for one event. -/
theorem cookieOpensOk_snoc {tag : Option Cookie.Tag} {log : List (HostEv Message)}
    {e : HostEv Message} {cs cs' : Nat → List (Inc Message)} (h : CookieOpensOk tag log cs)
    (same : ∀ i < log.length, ∀ n ∈ names (log.take i),
      recordAt cs' (log.take i) n = recordAt cs (log.take i) n)
    (fresh : ∀ nm x en, e = .conn nm x → x.ev ≠ .rebuilt en) :
    CookieOpensOk tag (log ++ [e]) cs' :=
  cookieOpensOk_append h same fun e' member => by
    rw [List.mem_singleton] at member
    subst member
    exact fresh

/-- `CookieOpensOk` of the same log read as other records that agree on every prefix. -/
theorem cookieOpensOk_congr {tag : Option Cookie.Tag} {log : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} (h : CookieOpensOk tag log cs)
    (same : ∀ i < log.length, ∀ n ∈ names (log.take i),
      recordAt cs' (log.take i) n = recordAt cs (log.take i) n) :
    CookieOpensOk tag log cs' := by
  have := cookieOpensOk_append (suf := []) h same (fun _ member => by cases member)
  rwa [List.append_nil] at this

/-- The ports kept read the same when each named record's current log reads
the same (its `Agreed`, pair and events so far). -/
theorem kept_eq_of_current {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}
    (same : ∀ n ∈ names pre,
      (current (cs' n) (subLog n pre).length).map (fun p => (p.1.agreed, p.1.pair, p.2)) =
        (current (cs n) (subLog n pre).length).map (fun p => (p.1.agreed, p.1.pair, p.2))) :
    kept cs' pre = kept cs pre := by
  unfold kept
  apply List.flatMap_congr
  intro n member
  have named : n ∈ names pre := (List.mem_eraseDups.mp member)
  have hn := same n named
  unfold keptAt
  cases h' : current (cs' n) (subLog n pre).length with
  | none =>
    cases h : current (cs n) (subLog n pre).length with
    | none => rfl
    | some q => simp [h', h] at hn
  | some p' =>
    cases h : current (cs n) (subLog n pre).length with
    | none => simp [h', h] at hn
    | some q =>
      simp only [h', h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨ha, -, hl⟩ := hn
      rcases p' with ⟨c', l'⟩
      rcases q with ⟨c, l⟩
      dsimp only at ha hl
      cases awaitsAt n pre with
      | none => rfl
      | some w =>
        dsimp only
        rw [ha, hl]

/-- A rebuilt event of a log meeting `CookieOpensOk` is a received or a sent
segment. -/
theorem rebuilt_received_or_sent {tag : Option Cookie.Tag} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} (h : CookieOpensOk tag log cs) {i nm : Nat}
    {x : Tagged Message} {e : Entry Message} (at_i : log[i]? = some (.conn nm x))
    (rebuilt : x.ev = .rebuilt e) :
    (∃ r m, e = .received r m) ∨ ∃ s sm, e = .sent s sm := by
  rcases h.2 i nm x e at_i rebuilt with recv | ⟨s, sm, rfl, -⟩
  · exact Or.inl recv
  · exact Or.inr ⟨s, sm, rfl⟩

end TcpLayerCookie
