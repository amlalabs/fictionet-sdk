import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.Expire
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Answers6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Routed.Takes6

/-! # Room in the ring of owed messages

A call that asks for a place in a full ring first drops the messages at its head that no longer fit their paths
(`RoutedAt.makes_place`). When it is full still, the call ends. Otherwise it goes on at its own time (`RoutedAt.makes_room`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerFrontFitting IpLayerId4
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

variable {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- No event is one. -/
theorem RoutedAt.quiet (at_ : RoutedAt mem c₀ h s st) : Quiet6 mem c₀ h now s st s.host st.q :=
  ⟨at_, ⟨[], .nil, List.forall_mem_nil _, .inl rfl⟩, rfl, .refl _, rfl, rfl, rfl⟩

/-- **A call asks for a place in the ring.** There is none only when a message is left that its path takes. -/
theorem RoutedAt.makes_place (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now) (reached : s.host.now.val ≤ now.val) :
    ∃ place host q, Host.place_for_answer mem s.host now = ok (place, host) ∧ Quiet6 mem c₀ h now s st host q ∧
      place = decide (q.messages < q.ring) ∧ q.aged = st.q.aged ∧ (place = false → LeftOwed mem s.host now) ∧
      (host.now = s.host.now ∨ host.now = now) := by
  by_cases full : s.host.icmp.len >= s.host.icmp.most
  · obtain ⟨host, left, before, run, drops, between, -, settled, redirect, idle, -, still, -, clock, -⟩ := at_.settles now now.val
    replace clock := clock.imp_right fun late => show host.now = now from
      UScalar.eq_of_val_eq (by rw [late, again]; exact max_eq_left reached)
    exact ⟨_, host, _, IpEffect.place_for_answer_full full run,
      ⟨settled, ⟨before, drops, between, clock.imp_left And.left⟩, redirect, idle, rfl, rfl, rfl⟩,
      decide_eq_decide.mpr settled.inv.room_iff.symm, rfl,
      fun none_ => still.mp ((settled.inv.ringFrozen ▸ settled.inv.ringPos).trans_le (not_lt.mp (of_decide_eq_false none_))),
      clock.imp_left And.right⟩
  · have free := not_le.mp full
    exact ⟨true, s.host, st.q, IpEffect.place_for_answer_free free, at_.quiet,
      (decide_eq_true (at_.inv.room_iff.mpr free)).symm, rfl, nofun, .inl rfl⟩

/-- The clock goes on, and the estimates age. -/
theorem Quiet6.ticks (quiet : Quiet6 mem c₀ h now s st host q) (again : callNow now = now) (reached : host.now.val ≤ now.val) :
    ∃ q', Host.tick mem host now = ok (now, { host with now }) ∧ Quiet6 mem c₀ h now s st { host with now } q' ∧
      OnlyAged q q' ∧ q'.aged = now.val := by
  obtain ⟨eff, _, tick⟩ := host_tick_val mem host now
  obtain ⟨ticked, rfl, time⟩ := quiet.left.ticked tick.run
  obtain rfl : eff = now := UScalar.eq_of_val_eq (by rw [time, again]; exact max_eq_left reached)
  obtain ⟨e, q', ages, still, at_now, aged, same⟩ := ticked.ages
  have moved : (hostIds host).Idle (hostIds { host with now := eff }) := hostIds_idle rfl reached
  obtain ⟨before, run, between, -⟩ := quiet.first
  refine ⟨q', tick.run, ⟨aged, ⟨before ++ [e], (run.idle moved).snoc ages (still _), fun e member => ?_, .inr rfl⟩,
    quiet.redirect, quiet.idle.trans moved, ?_⟩, by rw [same], by rw [same]⟩
  · rcases List.mem_append.mp member with member | member
    · exact between e member
    · cases List.mem_singleton.mp member; exact at_now
  · rw [same]; exact quiet.same

/-- There is room for a reply. -/
theorem Quiet6.asked {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {len : Nat} (quiet : Quiet6 mem c₀ h now s st host q)
    (asked : Asked mem host.icmp q false len true ring []) : Quiet6 mem c₀ h now s st { host with icmp := ring } q := by
  have inv := quiet.left.inv.asked (s := { s with host }) asked
  rw [List.append_nil] at inv
  exact { quiet with left := { quiet.left with inv } }

/-- **An answer asks for its room**, after its place: the ring is full, or there is room, or the memory refused the octets. -/
theorem Quiet6.asks_room (quiet : Quiet6 mem c₀ h now s st host q) {asked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {place : Bool}
    (places : Host.place_for_answer mem asked now = ok (place, host)) (decided : place = decide (q.messages < q.ring)) {len : Usize}
    (short : len.val ≤ s.reasm.data_max.val + 40) :
    (q.ring ≤ q.messages ∧ Host.room_for_answer mem asked now len = ok (false, host)) ∨
      (∃ ring, Quiet6 mem c₀ h now s st { host with icmp := ring } q ∧ q.messages < q.ring ∧ HasRoom mem ring q.owed len.val ∧
        Host.room_for_answer mem asked now len = ok (true, { host with icmp := ring })) ∨
      ∃ host' no, MessageLost mem h.host host q now now.val false len.val host' no host.icmp q [] ∧
        Host.room_for_answer mem asked now len = ok (false, host') := by
  rcases RoutedInv.answer_room places quiet.left.inv short decided with full | ⟨free, _, ring, _, run, asked⟩
  · exact .inl full
  cases asked with
  | room same room => exact .inr (.inl ⟨ring, quiet.asked (.room same room), free, room, run⟩)
  | refused same owes refused => exact .inr (.inr ⟨{ host with icmp := ring }, _, {
      prefix_ := .unneeded, whole := nofun, same := rfl, asked := .refused same owes refused
      free := fun _ => quiet.left.inv.room_iff.mp free }, run⟩)

/-- **The call goes on with a place for its message**, or the ring is full, though every frame at its head that is too long
for its path has gone, and the call ends. `next` is the rest of the call, `full` its end. -/
theorem RoutedAt.makes_room {β : Type} (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now)
    (reached : s.host.now.val ≤ now.val)
    (full : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) (next : U64 → Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    let run := do
      let (place, host1) ← Host.place_for_answer mem s.host now
      if place then do
        let (now1, host2) ← Host.tick mem host1 now
        next now1 host2
      else full host1
    (∃ host q, Quiet6 mem c₀ h now s st host q ∧ host.now = now ∧ q.aged = now.val ∧ q.messages < q.ring ∧ run = next now host) ∨
      ∃ host q, Quiet6 mem c₀ h now s st host q ∧ q.ring ≤ q.messages ∧ LeftOwed mem s.host now ∧
        (host.now = s.host.now ∨ host.now = now) ∧ run = full host := by
  dsimp only
  obtain ⟨place, host, q, run, quiet, rfl, -, waits, clock⟩ := at_.makes_place again reached
  rw [run, bind_ok]
  by_cases free : q.messages < q.ring
  · obtain ⟨q', tick, quiet', same, aged⟩ := quiet.ticks again (clock.elim (· ▸ reached) (·.le))
    refine .inl ⟨_, q', quiet', rfl, aged, by rw [same]; exact free, ?_⟩
    simp only [decide_eq_true free, ↓reduceIte, tick, bind_ok, Std.uncurry_apply_pair]
  · refine .inr ⟨host, q, quiet, Nat.le_of_not_lt free, waits (decide_eq_false free), clock, ?_⟩
    simp only [decide_eq_false free, Bool.false_eq_true, ↓reduceIte, Std.uncurry_apply_pair]

/-- When the ring is full still, the packet stays unanswered. -/
theorem Quiet6.waits {s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (quiet : Quiet6 mem c₀ h now s st host q)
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
theorem Quiet6.taken (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st) (at_now : U64) (packet : List UInt8) :
    ({ st with q } : IpEvolvedState).takenFor6 c₀ at_now packet = st.takenFor6 c₀ at_now packet :=
  takenFor6_same (quiet.left.host.trans at_.host.symm) rfl rfl quiet.same.2.1 rfl at_now

end IpLayerTop
