import IpLayer.Lemmas.Expire
import IpLayer.Top.Routed.Aged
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
    ∀ e ∈ before, Between now.val e
  redirect : redirOf host = redirOf s.host
  idle : (hostIds s.host).Idle (hostIds host)
  same : q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm

/-- **The call goes on with room for its message**, or the ring is full, nothing is left to drop from it, and the
call ends. `next` is the rest of the call, `full` its end. -/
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
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧ (asks → q.owed.length < q.ring) ∧
        run = next now host) ∨
      ∃ host, Quiet6 mem c₀ h now s st host st.q ∧ asks ∧ st.q.ring ≤ st.q.owed.length ∧ LeftOwed mem s.host now ∧
        (host.now = s.host.now ∨ host.now = now) ∧ run = full host := by
  dsimp only
  -- From a ring with room the clock goes on, and the estimates age.
  have goes : ∀ {host1 left before}, RoutedAt mem c₀ h { s with host := host1 } { st with q := { st.q with owed := left } } →
      ReasonedRun c₀ st (hostIds s.host) before { st with q := { st.q with owed := left } } (hostIds host1) →
      (∀ e ∈ before, Between now.val e) →
      (asks → host1.icmp.len.val < host1.icmp.count.val) →
      redirOf host1 = redirOf s.host → (hostIds s.host).Idle (hostIds host1) → host1.now.val ≤ now.val →
      ∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧ (asks → q.owed.length < q.ring) ∧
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
    refine ⟨_, q, ⟨aged, ⟨before ++ [e], (run.idle moved).snoc ages (still _), fun e member => ?_⟩, redirect,
      idle.trans moved, by rw [same]; exact ⟨rfl, rfl, rfl⟩⟩, rfl, by rw [same], fun wanted => ?_,
      by rw [tick.run, bind_ok]; rfl⟩
    · rcases List.mem_append.mp member with member | member
      · exact between e member
      · cases List.mem_singleton.mp member; exact at_now
    · have length := here.inv.owed.frames_len
      have ring := here.inv.ringFrozen
      have := room wanted
      rw [same]
      dsimp only at length ring ⊢
      omega
  split
  · rename_i full
    obtain ⟨host, left, before, run, drops, between, suffix, settled, redirect, idle, count, still, -, clock⟩ :=
      at_.settles now now.val
    replace clock : host.now = s.host.now ∨ host.now = now := clock.imp_right fun late =>
      UScalar.eq_of_val_eq (by rw [late, again]; exact max_eq_left reached)
    rw [run, bind_ok]
    split
    · rename_i stays
      have length := settled.inv.owed.frames_len
      have old := at_.inv.owed.frames_len
      have most := at_.inv.owed.len_le
      have ring := at_.inv.ringFrozen
      have positive := at_.inv.owed.count_pos
      dsimp only at length
      rw [count] at stays
      obtain rfl : left = st.q.owed := suffix.eq_of_length_le (by omega)
      exact .inr ⟨host, ⟨settled, ⟨before, drops, between⟩, redirect, idle, rfl, rfl, rfl⟩, full.1, by omega,
        still (by omega), clock, rfl⟩
    · rename_i room
      exact .inl (goes settled drops between (fun _ => by omega) redirect idle
        (clock.elim (fun same => same ▸ reached) fun late => late ▸ le_rfl))
  · rename_i room
    exact .inl (goes (left := st.q.owed) (before := []) at_ .nil (by simp)
      (fun wanted => by by_contra no; exact room ⟨wanted, by omega⟩) rfl (.refl _) reached)

/-- Such events do not change what the host takes in. -/
theorem Quiet6.taken {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st) (at_now : U64) (packet : List UInt8) :
    ({ st with q } : IpEvolvedState).takenFor6 c₀ at_now packet = st.takenFor6 c₀ at_now packet :=
  takenFor6_same (quiet.left.host.trans at_.host.symm) rfl rfl quiet.same.2.1 rfl at_now

end IpLayerTop
