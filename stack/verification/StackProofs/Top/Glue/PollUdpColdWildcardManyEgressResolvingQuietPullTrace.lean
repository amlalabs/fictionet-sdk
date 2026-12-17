import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # The pulls of a drain with no SEND error owed, and what they keep

`ColdWildcardResolvingPullMove` is one pull, `ColdWildcardResolvingPullTrace` the
pulls of one drain in order, and `ColdWildcardResolvingPullKeeps` what they leave
of the lookups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section QuietPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "ManyAt" => ColdWildcardManyAt UM U P Rows Addr

/-- One native pull from `a`, with no SEND error owed, gave the answer `p`. The
second state and lookups are what it left. `lookups` names what the wildcard
first on each row waits for. -/
inductive ColdWildcardResolvingPullMove (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (n : Usize)
    (a : ManyAt) (lookups : ColdWildcardLookups) (p : layer.Pulled Ab) :
    ManyAt → ColdWildcardLookups → ColdWildcardPullSource → Prop
  /-- Every entry and every lookup stays. -/
  | quiet (u' : UdpState) (answer : p = .Nothing) (frame : UdpPullFrame a.u u')
      (rows : ∀ i, i.val < n.val → UdpRowKept mem a.u.rows u'.rows i) :
      ColdWildcardResolvingPullMove mem c₀ n a lookups p
        { a with u := u', tracked := a.tracked.map (·.settled) } lookups .silent
  /-- The ordinary `packet`, first on row `i`, can never go. Every lookup stays. -/
  | ordinaryRefused (u' : UdpState) (i : Usize) (earlier later : List (Usize × Udp.Host.PendingSend))
      (packet : Udp.Host.PendingSend) (why : Udp.Host.SendRefusal) (q' : RunWithConfig)
      (answer : (p = .Up (.Sent (.Refused .DoesNotFit)) ∧ why = .doesNotFit) ∨
        (p = .Up (.Sent (.Refused .SourceNotLocal)) ∧ why = .sourceNotLocal))
      (split : a.tagged = earlier ++ (i, packet) :: later) (first : pendingAtRow i earlier = [])
      (behind : ∀ t ∈ a.tracked, t.occ.slot = i → 0 < t.pos)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ a.q.live) a.u u' n i fun pay m =>
        RetainedSendOf (cfgWithLive c₀ a.q.live) a.q.res.udp.host.ports a.q.res.udp.host.bootstrap
          pay m packet)
      (live : q'.live = a.q.live) (host : q'.res.udp.host = a.q.res.udp.host) :
      ColdWildcardResolvingPullMove mem c₀ n a lookups p
        { a with
          u := u', q := q', tagged := earlier ++ later
          l := a.l ++ [coldWildcardOrdinaryRefusal c₀ a.q packet why], h := a.h ++ pulled p
          tracked := a.tracked.map fun t => t.settled.afterHead (cfgWithLive c₀ a.q.live) i }
        lookups .ordinary
  /-- The wildcard `t`, first on its row, does not fit. Its lookup leaves with
  it, and every other lookup stays. -/
  | wildcardRefused (u' : UdpState) (t : ColdWildcardTracked) (before after : List ColdWildcardTracked)
      (answer : p = .Up (.Sent (.Refused .DoesNotFit)))
      (split : a.tracked = before ++ t :: after) (head : t.pos = 0)
      (others : ∀ w ∈ before, w.occ.slot ≠ t.occ.slot)
      (behind : ∀ w ∈ after, w.occ.slot = t.occ.slot → 0 < w.pos)
      (unfit : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family t.occ.remote len a.u.size4_max a.u.size6_max = ok false)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ a.q.live) a.u u' n t.occ.slot
        fun pay m => ∃ check, t.settled.phase.queuedCheck = some check ∧
          ColdWildcardEntryMatch t.occ check pay m) :
      ColdWildcardResolvingPullMove mem c₀ n a lookups p
        { a with
          u := u'
          tracked := (before ++ after).map fun w =>
            w.settled.afterHead (cfgWithLive c₀ a.q.live) t.occ.slot }
        (lookups.set t.occ.slot .none) (.queued t.occ)

/-- `a` is a state of the table with the lookups `lookups`. -/
abbrev ColdWildcardManyAt.Resolving (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (a : ManyAt) (lookups : ColdWildcardLookups) : Prop :=
  ColdWildcardManyResolvingState mem c₀ facts₀ n a.u a.l a.h a.q a.tagged a.tracked lookups a.refusal

/-- The native pulls of one drain in order, with their answers. No SEND error is
owed at any state of it. -/
inductive ColdWildcardResolvingPullTrace (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (now : U64) :
    ManyAt → ColdWildcardLookups → ManyAt → ColdWildcardLookups →
    List (layer.Pulled Ab × ColdWildcardPullSource) → Prop
  | last {a b : ManyAt} {lookups lookups' : ColdWildcardLookups} {p : layer.Pulled Ab}
      {source : ColdWildcardPullSource}
      (run : (udpLayerTakes mem).pull a.u now = ok (p, b.u))
      (move : ColdWildcardResolvingPullMove mem c₀ n a lookups p b lookups' source)
      (state : b.Resolving mem c₀ facts₀ n lookups') (free : b.u.send_error = none) :
      ColdWildcardResolvingPullTrace mem c₀ facts₀ n now a lookups b lookups' [(p, source)]
  | step {a mid b : ManyAt} {lookups lookups' lookups'' : ColdWildcardLookups} {p : layer.Pulled Ab}
      {source : ColdWildcardPullSource} {rest : List (layer.Pulled Ab × ColdWildcardPullSource)}
      (run : (udpLayerTakes mem).pull a.u now = ok (p, mid.u))
      (move : ColdWildcardResolvingPullMove mem c₀ n a lookups p mid lookups' source)
      (state : mid.Resolving mem c₀ facts₀ n lookups') (free : mid.u.send_error = none)
      (tail : ColdWildcardResolvingPullTrace mem c₀ facts₀ n now mid lookups' b lookups'' rest) :
      ColdWildcardResolvingPullTrace mem c₀ facts₀ n now a lookups b lookups'' ((p, source) :: rest)

/-- What the answers `obs` of a drain from `a` to `b` say about the lookups. -/
structure ColdWildcardResolvingPullKeeps (a : ManyAt) (lookups : ColdWildcardLookups) (b : ManyAt)
    (lookups' : ColdWildcardLookups) (obs : List (layer.Pulled Ab × ColdWildcardPullSource)) : Prop where
  /-- A row keeps its lookup, or its first wildcard was reported as `DoesNotFit`. -/
  waits : ∀ i, lookups' i = lookups i ∨ lookups' i = .none ∧ ∃ t ∈ a.tracked, t.occ.slot = i ∧
    (.Up (.Sent (.Refused .DoesNotFit)), .queued t.occ) ∈ obs
  /-- The wildcard that waits first on a row stays first on it, as the same occurrence. -/
  heads : ColdWildcardHeadsKept a.tracked b.tracked lookups'
  /-- With no report, nothing but the native state and a source `prepare` chose
  earlier is different. -/
  quiet : (∀ o ∈ obs, o.1 = .Nothing) → lookups' = lookups ∧
    b = { a with u := b.u, tracked := a.tracked.map (·.settled) }

/-! ### What one pull and a drain keep -/

@[simp] theorem ColdWildcardTracked.settled_settled (t : ColdWildcardTracked) : t.settled.settled = t.settled := by
  obtain ⟨_, _, phase⟩ := t
  cases phase <;> rfl

theorem ColdWildcardTracked.settled_twice (tracked : List ColdWildcardTracked) :
    (tracked.map (·.settled)).map (·.settled) = tracked.map (·.settled) := by simp

private theorem afterHead_other {c : Cfg} {i : Usize} {t : ColdWildcardTracked} (other : t.occ.slot ≠ i) :
    t.settled.afterHead c i = t.settled := ite_eq_right other

theorem ColdWildcardResolvingPullMove.keeps {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {n : Usize}
    {a b : ManyAt} {lookups lookups' : ColdWildcardLookups} {p : layer.Pulled Ab} {source : ColdWildcardPullSource}
    (move : ColdWildcardResolvingPullMove mem c₀ n a lookups p b lookups' source) :
    ColdWildcardResolvingPullKeeps a lookups b lookups' [(p, source)] := by
  cases move with
  | quiet u' answer => exact ⟨fun _ => .inl rfl, .settled _ _, fun _ => ⟨rfl, rfl⟩⟩
  | ordinaryRefused u' i _ _ _ _ _ answer _ _ behind =>
    refine ⟨fun _ => .inl rfl, fun j _ t ht slot pos => ⟨_, List.mem_map_of_mem ht, ?_⟩, fun none_ => ?_⟩
    · rw [afterHead_other fun h => by have := behind t ht h; omega]; exact ⟨rfl, pos⟩
    · have := none_ _ (List.mem_singleton_self _)
      rcases answer with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this <;> cases this
  | wildcardRefused u' t before after answer split head =>
    refine ⟨fun j => ?_, fun j some_ w hw slot pos => ?_, fun none_ => ?_⟩
    · by_cases eq : j = t.occ.slot
      · subst eq
        exact .inr ⟨ColdWildcardLookups.set_same .., t, by rw [split]; simp, rfl, by rw [answer]; simp⟩
      · exact .inl (ColdWildcardLookups.set_other _ eq)
    · have other := (ColdWildcardLookups.set_none_some some_).1
      rw [← slot] at other
      rw [split] at hw
      have keep : w ∈ before ++ after := by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_cons.mp h with rfl | h
          · exact (other rfl).elim
          · exact List.mem_append_right _ h
      refine ⟨_, List.mem_map.mpr ⟨w, keep, rfl⟩, ?_⟩
      rw [afterHead_other other]; exact ⟨rfl, pos⟩
    · have := none_ _ (List.mem_singleton_self _); rw [answer] at this; cases this

theorem ColdWildcardResolvingPullKeeps.lookup {a b : ManyAt} {lookups lookups' : ColdWildcardLookups}
    {obs : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (keeps : ColdWildcardResolvingPullKeeps a lookups b lookups' obs) {i : Usize} (some_ : lookups' i ≠ .none) :
    lookups' i = lookups i :=
  (keeps.waits i).resolve_right fun h => some_ h.1

theorem ColdWildcardResolvingPullKeeps.trans {a mid b : ManyAt}
    {lookups lookups' lookups'' : ColdWildcardLookups} {first rest : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (sub : ∀ t ∈ mid.tracked, ∃ t' ∈ a.tracked, t'.occ = t.occ)
    (one : ColdWildcardResolvingPullKeeps a lookups mid lookups' first)
    (more : ColdWildcardResolvingPullKeeps mid lookups' b lookups'' rest) :
    ColdWildcardResolvingPullKeeps a lookups b lookups'' (first ++ rest) := by
  refine ⟨fun i => ?_, fun i some_ t ht slot pos => ?_, fun none_ => ?_⟩
  · rcases more.waits i with eq | ⟨gone, t, ht, slot, report⟩
    · rw [eq]
      exact (one.waits i).imp id fun ⟨gone, t, ht, slot, report⟩ =>
        ⟨gone, t, ht, slot, List.mem_append_left _ report⟩
    · obtain ⟨t', ht', occ⟩ := sub t ht
      exact .inr ⟨gone, t', ht', by rw [occ]; exact slot, by rw [occ]; exact List.mem_append_right _ report⟩
  · obtain ⟨t', ht', occ, pos'⟩ := one.heads i (by rw [← more.lookup some_]; exact some_) t ht slot pos
    obtain ⟨t'', ht'', occ', pos''⟩ := more.heads i some_ t' ht' (by rw [occ]; exact slot) pos'
    exact ⟨t'', ht'', occ'.trans occ, pos''⟩
  · obtain ⟨l1, b1⟩ := one.quiet fun o ho => none_ o (List.mem_append_left _ ho)
    obtain ⟨l2, b2⟩ := more.quiet fun o ho => none_ o (List.mem_append_right _ ho)
    refine ⟨l2.trans l1, ?_⟩
    rw [b2, b1]
    simp

theorem ColdWildcardResolvingPullMove.totals {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {n : Usize}
    {a b : ManyAt} {lookups lookups' : ColdWildcardLookups} {p : layer.Pulled Ab} {source : ColdWildcardPullSource}
    (move : ColdWildcardResolvingPullMove mem c₀ n a lookups p b lookups' source) (noRefusal : a.refusal = none) :
    ColdWildcardManyPullTotals a b [(p, source)] := by
  cases move with
  | quiet u' answer =>
    exact { events := ⟨[], by simp⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems], answers := by simpa [ColdWildcardPullSource.Answers] using answer
            wildcards := by simp [ColdWildcardPullSource.leaves, Function.comp_def]
            order := by simp [Function.comp_def], owed := by simp [noRefusal] }
  | ordinaryRefused u' i earlier later packet why q' answer =>
    exact { events := ⟨_, rfl⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems]
            answers := by
              simp only [List.mem_singleton, forall_eq, ColdWildcardPullSource.Answers]
              rcases answer with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ⟨_, h⟩
            wildcards := by simp [ColdWildcardPullSource.leaves, Function.comp_def]
            order := by simp [Function.comp_def], owed := by simp [noRefusal] }
  | wildcardRefused u' t before after answer split =>
    exact { events := ⟨[], by simp⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems], answers := by simpa [ColdWildcardPullSource.Answers] using answer
            wildcards := by
              simp only [split, ColdWildcardPullSource.leaves, List.map_append, List.map_cons, List.map_map,
                Function.comp_def, ColdWildcardTracked.afterHead_occ, ColdWildcardTracked.settled_occ,
                List.filterMap_cons, List.filterMap_nil, List.singleton_append]
              exact List.perm_middle
            order := by
              simp only [split, List.map_append, List.map_cons, List.map_map, Function.comp_def,
                ColdWildcardTracked.afterHead_occ, ColdWildcardTracked.settled_occ]
              exact List.Sublist.append_left (List.sublist_cons_self _ _) _
            owed := by simp [noRefusal] }

theorem ColdWildcardManyPullTotals.trans {a mid b : ManyAt} {first rest : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (one : ColdWildcardManyPullTotals a mid first) (noRefusal : mid.refusal = none) (some_ : first ≠ [])
    (more : ColdWildcardManyPullTotals mid b rest) : ColdWildcardManyPullTotals a b (first ++ rest) := by
  obtain ⟨el, events⟩ := one.events
  obtain ⟨el', events'⟩ := more.events
  have owed := more.owed
  rw [noRefusal] at owed
  exact { events := ⟨el ++ el', by rw [events', events, List.append_assoc]⟩
          history := by rw [more.history, one.history, List.flatMap_append, List.append_assoc]
          log := by rw [more.log, one.log, List.flatMap_append, List.append_assoc]
          answers := fun o ho => (List.mem_append.mp ho).elim (one.answers o) (more.answers o)
          wildcards := by
            refine one.wildcards.trans ?_
            rw [List.filterMap_append, List.append_assoc]
            exact more.wildcards.append_left _
          order := more.order.trans one.order
          owed := by rw [List.filterMap_append, one.owed, owed]; simp [some_] }

end QuietPull

#print axioms ColdWildcardResolvingPullMove.keeps
#print axioms ColdWildcardResolvingPullKeeps.trans
#print axioms ColdWildcardResolvingPullMove.totals
#print axioms ColdWildcardManyPullTotals.trans

end StackGlue.Poll
