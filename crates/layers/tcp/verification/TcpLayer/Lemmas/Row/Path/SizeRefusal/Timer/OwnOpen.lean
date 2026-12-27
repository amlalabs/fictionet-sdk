import TcpLayer.Lemmas.Recoverable.ListenStart
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists

/-! # A live log whose latest OPEN is active has protocol events or owns its OPEN

The premise `started` of `lowersPath_hostReads_eq_any`. A connection log
with no protocol event starts fresh or in LISTEN: a reopened log carries the
processed SYN. A fresh log carries nothing, and a log in LISTEN carries the
`Phase.start` prefix of the log before it, whose latest OPEN call is not an
active OPEN (`listen_start_facts`), plus settings, which are no OPEN calls.
So when the log's latest OPEN call is an active OPEN and the log has no
protocol event, that OPEN is one of the log's own events.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {Message : Type}

/-- The log after the second to last of a linked list follows it. -/
private theorem follows_last :
    ∀ (b : Option (Conn Message)) (init : List (Inc Message)) (prev c : Inc Message),
      Linked b ((init ++ [prev, c]).map Inc.toConn) →
      ∃ b', Follows b' prev.toConn c.toConn
  | b, [], _, _, h => by
    simp only [List.nil_append, List.map_cons, List.map_nil, Linked] at h
    exact ⟨b, h.1⟩
  | _, a :: rest, prev, c, h => by
    have h' : Linked (some a.toConn) ((rest ++ [prev, c]).map Inc.toConn) := by
      cases rest <;> simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at h ⊢ <;>
        exact h.2
    exact follows_last _ rest prev c h'

/-- The latest OPEN call of `l ++ es` is that of `l` when `es` holds no OPEN
event and no rebuilt OPEN call. -/
private theorem activeOpen_append_noOpen (l es : List (Ev Message))
    (hno : ∀ e ∈ es, e.isOpen = false) (hnoR : TcpLayerTopTimersTickReads.NoRebuiltOpen es) :
    activeOpen (l ++ es) = activeOpen l := by
  unfold activeOpen
  rw [TcpLayerTopTimersTickReads.lastCall_append_noOpen l es _ _ hno hnoR]
  intro t c hc
  cases c <;> simp_all [Ev.isOpen]

/-- Settings carried into a log hold no OPEN call. -/
private theorem activeOpen_append_settings (l rest : List (Ev Message)) :
    activeOpen (l ++ settingsCarried rest) = activeOpen l := by
  apply activeOpen_append_noOpen
  · intro e he
    have hset : e.setting = true := (List.mem_filter.mp he).2
    cases hopen : e.isOpen with
    | false => rfl
    | true =>
      rw [Uniq.not_setting_of_isOpen hopen] at hset
      cases hset
  · intro e he t c heq
    subst heq
    have hset : (Ev.rebuilt (Message := Message) (.user t c)).setting = true := (List.mem_filter.mp he).2
    cases c <;> simp_all [Ev.isOpen, Ev.setting, Entry.setting, UserCall.isSetting]

/-- A live log whose latest OPEN call is an active OPEN either has protocol
events or owns an OPEN event. -/
theorem opened_of_activeOpen {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg pre cs cookies) (named : nm ∈ names pre)
    {c : Inc Message} (last : (cs nm).getLast? = some c)
    (active : activeOpen c.log = true) :
    c.proto ≠ [] ∨ ∃ e ∈ c.own, e.isOpen = true := by
  by_cases busy : c.proto = []
  swap
  · exact Or.inl busy
  refine Or.inr ?_
  apply Classical.byContradiction
  intro noOwn
  have hno : ∀ e ∈ c.own, e.isOpen = false := by
    intro e he
    cases hopen : e.isOpen with
    | false => rfl
    | true => exact (noOwn ⟨e, he, hopen⟩).elim
  obtain ⟨init, split⟩ := List.getLast?_eq_some_iff.mp last
  have member : c ∈ cs nm := by rw [split]; simp
  have hnoR : TcpLayerTopTimersTickReads.NoRebuiltOpen c.own := by
    intro e he t call heq
    subst heq
    rcases TcpLayerCookie.own_rebuilt_shape reads named member he with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      cases h
  -- the latest OPEN call of the log is that of its carried prefix
  have carriedActive : activeOpen c.carried = true := by
    rw [← activeOpen_append_noOpen c.carried c.own hno hnoR]
    exact active
  obtain ⟨⟨c0, r0, hcs, _, hcar0⟩, hL, -⟩ := reads.1 nm named
  rcases List.eq_nil_or_concat init with rfl | ⟨init', prev, rfl⟩
  · -- the first log carries nothing
    rw [split, List.nil_append] at hcs
    cases hcs
    rw [hcar0] at carriedActive
    cases carriedActive
  · rw [List.concat_eq_append] at split
    have split' : cs nm = init' ++ prev :: [c] := by rw [split]; simp
    have linked : Linked none ((init' ++ [prev, c]).map Inc.toConn) := by
      have whole : init' ++ [prev, c] = cs nm := by rw [split']
      rw [whole]
      exact hL
    obtain ⟨b, follows⟩ := follows_last none init' prev c linked
    have hfol := follows.2.2
    rw [show c.toConn.start = c.start from rfl] at hfol
    cases hds : c.start with
    | fresh =>
      rw [hds] at hfol
      rw [show c.carried = c.toConn.carried from rfl, hfol] at carriedActive
      cases carriedActive
    | listen =>
      rw [hds] at hfol
      have hns : nextStart prev.toConn b = .listen := by
        rcases follows.2.1 with h | ⟨_, hf⟩
        · rw [show c.toConn.start = c.start from rfl, hds] at h
          exact h.symm
        · rw [show c.toConn.start = c.start from rfl, hds] at hf
          cases hf
      have prevMember : prev ∈ cs nm := by rw [split']; simp
      obtain ⟨-, startNoActive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads named split'
        (TcpLayerTopRecoverable.carried_not_ended reads named prev prevMember) hns
      rw [show c.carried = c.toConn.carried from rfl, hfol, listenCarried_eq,
        activeOpen_append_settings] at carriedActive
      have same : startPrefix prev.agreed prev.log =
          prev.log.take (((List.range (prev.log.length + 1)).filter fun n =>
            phase prev.agreed (proj (entries (prev.log.take n))) == .start).getLast?.getD 0) := rfl
      rw [same, startNoActive] at carriedActive
      cases carriedActive
    | reopened =>
      rw [hds] at hfol
      obtain ⟨_, y, m, _, _, hcar⟩ := hfol
      have nonempty : c.proto ≠ [] := by
        rw [Conn.proto_eq, Conn.log_eq, show c.toConn.carried = c.carried from rfl,
          show c.toConn.own = c.own from rfl]
        rw [show c.carried = c.toConn.carried from rfl, hcar, Uniq.entries_append,
          Uniq.proj_append, reopenCarried_proj]
        simp
      exact nonempty busy
    | resumed _ =>
      rw [hds] at hfol
      exact hfol.elim

end TcpLayerSizeRefusal
