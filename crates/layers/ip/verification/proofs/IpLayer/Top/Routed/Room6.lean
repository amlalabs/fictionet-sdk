import IpLayer.Lemmas.Expire
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Answers6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Routed.Takes6

/-! # Room in the ring of owed messages

A call that asks for a place in a full ring first drops the messages at its head that no longer fit their paths. When it
is full still, the call ends. Otherwise it goes on at its own time (`RoutedAt.makes_room`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerFrontFitting IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}

/-- Events at `now` that show nothing lead from `st` to the records `q`, which are those of the host `host`, as its
counters are. -/
structure Quiet6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) : Prop where
  left : RoutedAt mem c₀ h { s with host } { st with q }
  first : ∃ before, ReasonedRun c₀ st (hostIds s.host) before { st with q } (hostIds host) ∧
    (∀ e ∈ before, Between now.val e) ∧ (before = [] ∨ host.now = now)
  redirect : redirOf host = redirOf s.host
  idle : (hostIds s.host).Idle (hostIds host)
  same : q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm

/-- **The call goes on with room for its message**, or the ring is full, though every frame at its head that is too long
for its path has gone, and the call ends. `next` is the rest of the call, `full` its end. -/
theorem RoutedAt.makes_room {β : Type} (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now)
    (reached : s.host.now.val ≤ now.val) (asks : Prop) [Decidable asks]
    (full : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) (next : U64 → Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    let run := if asks ∧ s.host.icmp.count.val ≤ s.host.icmp.len.val then (do
        let host1 ← Host.settle_owed mem s.host now
        if host1.icmp.count.val ≤ host1.icmp.len.val then full host1
        else do
          let (now1, host2) ← Host.tick mem host1 now
          next now1 host2)
      else (do
        let (now1, host1) ← Host.tick mem s.host now
        next now1 host1)
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧ (asks → q.messages < q.ring) ∧
        run = next now host) ∨
      ∃ host q, Quiet6 mem c₀ h now s st host q ∧ asks ∧ q.ring ≤ q.messages ∧ LeftOwed mem s.host now ∧
        (host.now = s.host.now ∨ host.now = now) ∧ run = full host := by
  dsimp only
  -- From a ring with room the clock goes on, and the estimates age.
  have goes : ∀ {host1 left before}, RoutedAt mem c₀ h { s with host := host1 } { st with q := { st.q with owed := left } } →
      ReasonedRun c₀ st (hostIds s.host) before { st with q := { st.q with owed := left } } (hostIds host1) →
      (∀ e ∈ before, Between now.val e) →
      (asks → host1.icmp.len.val < host1.icmp.count.val) →
      redirOf host1 = redirOf s.host → (hostIds s.host).Idle (hostIds host1) → host1.now.val ≤ now.val →
      ∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧ (asks → q.messages < q.ring) ∧
        (do let (now1, host2) ← Host.tick mem host1 now
            next now1 host2) = next now host := by
    intro host1 left before here run between room redirect idle reached
    obtain ⟨eff, host2, tick⟩ := host_tick_val mem host1 now
    obtain ⟨ticked, moved, time⟩ := here.ticked tick.run
    obtain rfl : eff = now := UScalar.eq_of_val_eq (by rw [time, again]; exact max_eq_left reached)
    dsimp only at moved
    subst moved
    obtain ⟨e, q, ages, still, at_now, aged, same⟩ := ticked.ages
    have moved : (hostIds host1).Idle (hostIds { host1 with now := eff }) := hostIds_idle rfl reached
    refine ⟨_, q, ⟨aged, ⟨before ++ [e], (run.idle moved).snoc ages (still _), fun e member => ?_, .inr rfl⟩, redirect,
      idle.trans moved, by rw [same]; exact ⟨rfl, rfl, rfl⟩⟩, rfl, by rw [same], fun wanted => ?_,
      by rw [tick.run, bind_ok]; rfl⟩
    · rcases List.mem_append.mp member with member | member
      · exact between e member
      · cases List.mem_singleton.mp member; exact at_now
    · have length := here.inv.messages
      have ring := here.inv.ringFrozen
      rw [same]
      exact length.trans_lt ((room wanted).trans_eq ring.symm)
  split
  · rename_i full
    obtain ⟨host, left, before, run, drops, between, -, settled, redirect, idle, count, still, -, clock, -⟩ :=
      at_.settles now now.val
    replace clock := clock.imp_right fun late => show host.now = now from
      UScalar.eq_of_val_eq (by rw [late, again]; exact max_eq_left reached)
    rw [run, bind_ok]
    split
    · rename_i stays
      have positive := settled.inv.owed.count_pos
      exact .inr ⟨host, _, ⟨settled, ⟨before, drops, between, clock.imp_left And.left⟩, redirect, idle, rfl, rfl, rfl⟩,
        full.1, by rw [settled.inv.ringFrozen, settled.inv.messages]; exact stays, still.mp (positive.trans_le stays),
        clock.imp_left And.right, rfl⟩
    · rename_i room
      exact .inl (goes settled drops between (fun _ => by omega) redirect idle
        (clock.elim (fun same => same.2 ▸ reached) fun late => late ▸ le_rfl))
  · rename_i room
    exact .inl (goes (left := st.q.owed) (before := []) at_ .nil (by simp)
      (fun wanted => by by_contra no; exact room ⟨wanted, by omega⟩) rfl (.refl _) reached)

/-- When the ring is full still, the packet stays unanswered. -/
theorem Quiet6.waits {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (quiet : Quiet6 mem c₀ h now s st host q)
    (redirect : redirOf s.host = redirOf s0.host) (idle : (hostIds s0.host).Idle (hostIds s.host))
    (clock : h.routes6 = [] ∧ host.now = s0.host.now ∨ host.now = now) (full : q.ring ≤ q.messages)
    (waits : LeftOwed mem s0.host now) {asks : Prop} (asked : asks) :
    Unanswered6 mem c₀ h now s0 st { s with host } { st with q } asks := by
  obtain ⟨before, run, between, still⟩ := quiet.first
  exact {
    first := ⟨before, run.after idle, between, still⟩
    left := quiet.left
    same := ⟨rfl, quiet.same⟩
    redirect := quiet.redirect.trans redirect
    idle := idle.trans quiet.idle
    clock, full, waits
    asks := asked }

/-- Such events do not change what the host takes in. -/
theorem Quiet6.taken {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st) (at_now : U64) (packet : List UInt8) :
    ({ st with q } : IpEvolvedState).takenFor6 c₀ at_now packet = st.takenFor6 c₀ at_now packet :=
  takenFor6_same (quiet.left.host.trans at_.host.symm) rfl rfl quiet.same.2.1 rfl at_now

end IpLayerTop
