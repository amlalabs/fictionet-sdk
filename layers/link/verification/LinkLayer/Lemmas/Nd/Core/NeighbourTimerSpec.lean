import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.TimersLoop1
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec.Single
import LinkLayer.Lemmas.Nd.Core.TimerRow
import LinkLayer.Lemmas.Nd.Core.Unsendable6
import LinkLayer.Effect.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What the timers do at one place of the Neighbor Cache. -/
theorem row_timers_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {place : Usize} {row : nd.Neighbour6} (inside : place.val < 8)
    (read : s.nd.cache.val[place.val]? = some row) :
    ∃ s' es q', LinkEffect.rowTimers s s.now place row = ok s' ∧ NeighboursTimed c s q s' es q' := by
  by_cases held : row.address = 0#u128
  · exact ⟨s, [], q, ite_eq_left held, .refl inv⟩
  obtain ⟨s₁, es₁, q₁, first, timed, new, there, named⟩ : ∃ s₁ es₁ q₁,
      (if row.want_ns = .Nothing ∧ row.deadline.val ≤ s.now.val then discovery.Link.neighbour_timer Mem s s.now row
        else ok s) = ok s₁ ∧ NeighboursTimed c s q s₁ es₁ q₁ ∧
      ∃ new, s₁.nd.cache.val[place.val]? = some new ∧ (new.address = row.address ∨ new = nd.NO_NEIGHBOUR6) := by
    split
    · rename_i out
      obtain ⟨s₁, es₁, q₁, post⟩ := neighbour_timer_spec inv place inside row read held out.1 fun _ => out.2
      exact ⟨s₁, es₁, q₁, post.run, post.toNeighboursTimed, neighbour_timer_row inv.cache_nodup read held post.run⟩
    · exact ⟨s, [], q, rfl, .refl inv, row, read, .inl rfl⟩
  have wanted : new.want_ns ≠ .Nothing → new.address ≠ 0#u128 := by
    rcases named with same | rfl
    · exact fun _ => same ▸ held
    · simp [LinkEffect.no_neighbour6_eq]
  obtain ⟨s₂, es₂, q₂, post⟩ := unsendable6_spec timed.inv inside there wanted
  refine ⟨s₂, es₁ ++ es₂, q₂, ?_, timed.trans ⟨post.runs, post.silent, by rw [post.frame], by rw [post.frame], post.inv⟩⟩
  rw [LinkEffect.rowTimers, ite_eq_right held, first, Std.bind_ok, ← timed.now_eq]
  exact post.run

/-- What `timers_loop1_spec` gives about `s'`, `es`, `q'`. -/
structure TimersLoop1SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop
    extends NeighboursTimed c s q s' es q' where
  run : discovery.Link.timers_loop1 Mem s s.now place = ok (LinkMarkFree.rowOf s')

/-- The timers of the Neighbor Cache from `place` on. -/
theorem timers_loop1_spec {c : _root_.Link.Calls.Config} (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (left : 8 - place.val = k) :
    ∃ s' es q', TimersLoop1SpecPost c s q place s' es q' := by
  induction k generalizing s q place with
  | zero => exact ⟨s, [], q, .refl inv, LinkEffect.timers_loop1_end (by omega)⟩
  | succ k ih =>
    have inside : place.val < 8 := by omega
    obtain ⟨s₁, es₁, q₁, pass, timed⟩ := row_timers_spec inv inside
      (List.getElem?_eq_getElem (by simpa using inside))
    obtain ⟨next, -, after⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have after : next.val = place.val + 1 := by simpa using after
    obtain ⟨s', es, q', rest⟩ := ih timed.inv next (by omega)
    exact ⟨s', es₁ ++ es, q', timed.trans rest.toNeighboursTimed,
      (LinkEffect.timers_loop1_next inside (List.getElem?_eq_getElem _) pass after).trans (timed.now_eq ▸ rest.run)⟩

/-- What `timers_spec` gives about `s'`, `es`, `q'`. -/
structure TimersSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  routers_live : (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧
      s'.arp_due = s.arp_due ∧ s'.nd.own_len = s.nd.own_len ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'
  deferred_eq : s'.deferred = s.deferred
  serial_eq : s'.resolution_serial = s.resolution_serial

/-- Full spec for `discovery.Link.timers` (when `s.due ≤ s.now`):
runs DAD timers, neighbor timers (and `nsEnds`) and router expirations, and recomputes `due := next_due`, preserving `StateInv` and leaving all
remaining routers strictly live. -/
theorem timers_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q', TimersSpecPost c s q s' es q' := by
  obtain ⟨s1, es0, q1, timers_loop0_post⟩ :=
    timers_loop0_spec s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_post.run
  have hruns0 := timers_loop0_post.runs
  have hsil0 := timers_loop0_post.silent
  have hs1_eq := timers_loop0_post.frame
  have hinv1 := timers_loop0_post.inv
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, es1, q2, timers_loop1_post⟩ :=
    timers_loop1_spec 8 hinv1 0#usize rfl
  have hl1 := timers_loop1_post.run
  have hruns1 := timers_loop1_post.runs
  have hsil1 := timers_loop1_post.silent
  have hs2_eq := timers_loop1_post.frame
  have hinv2 := timers_loop1_post.inv
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, es2, q3, timers_loop2_post⟩ :=
    timers_loop2_spec 2 hinv2 0#usize (by decide) rfl
  have hl2 := timers_loop2_post.run
  have hruns2 := timers_loop2_post.runs
  have hsil2 := timers_loop2_post.silent
  have hn3_eq := timers_loop2_post.frame
  have hs3_now : n3.now = s.now := by rw [hn3_eq, hs2_now]
  have hlive3 := timers_loop2_post.routers_live
  have hinv3 := timers_loop2_post.inv
  obtain ⟨d4, hd4, hd4_bound, _⟩ := next_due_spec n3 hinv3.own_len_le
  let s' : ArrayLink := { n3 with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s' :=
    LinkEffect.timers_of_steps Mem hl0 (hs1_now ▸ hl1) (hs2_now ▸ hl2) hd4
  have hs'_live : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz; change r ∈ n3.nd.routers.val at hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [n3.nd.routers.property] at hj; exact hj
    exact hs2_now ▸ hlive3 j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
  have hruns_all := runs_append hruns0 (runs_append hruns1 hruns2)
  have hsil_all : ∀ e ∈ es0 ++ (es1 ++ es2), SilentAt c s.now.val e :=
    fun e he => (List.mem_append.mp he).elim (hsil0 e)
      (fun h => (List.mem_append.mp h).elim (fun h1 => hs1_now ▸ hsil1 e h1) (fun h2 => hs2_now ▸ hsil2 e h2))
  have hinv' : StateInv c s' q3 :=
    (LinkStateFrame.inv_frame hinv3 [.due] []
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case dueBoundFld =>
          exact hd4_bound))
  refine ⟨s', es0 ++ (es1 ++ es2), q3, ht_exec, hruns_all, hsil_all, hs3_now, hs'_live,
    ⟨by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
     owed_up_len_le_of_silent_runs inv hinv' hruns_all hsil_all,
     ⟨by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
      .inl (by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq])⟩⟩,
    hinv', by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq],
    by dsimp only [s']; rw [hn3_eq, hs2_eq, hs1_eq]⟩

end LinkLayerNdCore
