import StackProofs.Acceptance.WrongRuns

/-! # A stack that does not tell its sockets of new addresses

On bare IP a program dials, sets an empty list of addresses, polls, and sets its address again, all at 0. In the poll the
SYN cannot go, since the host does not hold its source; with the address back it can, and the next poll is needed now.
`untold` is the stack that runs, but it takes every list, sends no frame, and `poll_at` answers a second later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def sleepsOn : ProgramCall → ProgramCall
  | .wakeAt asked _ => .wakeAt asked (some ⟨1000000#i64⟩)
  | call => obliging call

def untold (step : Step) : Step := { step with call := sleepsOn step.call, wrote := [] }

theorem untold_obliges : Obliges untold where
  addresses is := by simp only [untold]; rw [is]; rfl
  add is := by simp only [untold]; rw [is]; rfl
  connect is := by simp only [untold]; rw [is]; rfl
  still _ still_ := ⟨still_.1, rfl⟩

/-- Calls on the interface that move no frame and leave the clock at 0 change nothing of a dial. -/
theorem quiet_calls {o : Offsets} {s : Settings} {x : List Step} (y : List Step)
    (quiet : ∀ step ∈ y, onInterface step.call = true ∧ Still step ∧ ∀ g : Program, g.now = 0 → Clocked g step → step.now = 0) :
    ∀ {g r}, Replay o s (x ++ y) g r → ∃ g₀ r₀, Replay o s x g₀ r₀ ∧ g.dials = g₀.dials ∧ g.timeout = g₀.timeout ∧
      g.sent = g₀.sent ∧ g.got = g₀.got ∧ (g₀.now = 0 → g.now = 0) := by
  induction y using List.reverseRecOn with
  | nil => exact fun replay => ⟨_, _, by rwa [List.append_nil] at replay, rfl, rfl, rfl, rfl, id⟩
  | append_singleton y step ih =>
    intro g r replay
    rw [← List.append_assoc] at replay
    obtain ⟨g₁, r₁, _, told, _, before, _, rfl, _, shown, tells, _⟩ := Replay.last replay
    obtain ⟨interface, ⟨read, wrote⟩, clock⟩ := quiet step (by simp)
    obtain rfl := tells.1.2.2 interface
    obtain ⟨g₀, r₀, first, dials, timeout, sent, got, now⟩ := ih (fun z mem => quiet z (by simp [mem])) before
    exact ⟨g₀, r₀, first, dials, timeout, by simpa [Program.after, wrote] using sent,
      by simpa [Program.after, read] using got, fun zero => clock _ (now zero) shown.clock⟩

theorem untold_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed untold) := by
  intro meets
  obtain ⟨_, _, start, h, _, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨_, _, _, gone⟩ := public_net_calls_return start dial (.setIpAddrs (Slice.from [] (by scalar_tac))) (addressesSet_owned _ _ _)
  obtain ⟨_, _, poll⟩ := peer_poll_returns start (join dial (.cons (.setIpAddrs _ _ _ _ gone) (.nil _))) ⟨0#i64⟩
  obtain ⟨_, _, _, back⟩ := public_net_calls_return start
    (join dial (.cons (.setIpAddrs _ _ _ _ gone) (.cons (.poll _ _ _ poll) (.nil _)))) (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  obtain ⟨_, _, wake⟩ := public_net_calls_return start (join dial (.cons (.setIpAddrs _ _ _ _ gone) (.cons (.poll _ _ _ poll)
    (.cons (.setIpAddrs _ _ _ _ back) (.nil _))))) (.pollAt ⟨0#i64⟩) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, _, made, all, _, _, replay⟩ := meets _ start (join dial (.cons (.setIpAddrs _ _ _ _ gone) (.cons (.poll _ _ _ poll)
    (.cons (.setIpAddrs _ _ _ _ back) (.cons (.pollAt _ _ _ wake) (.nil _))))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨c, isC, rfl⟩, all₃⟩ := steps_cons all₂
  obtain ⟨_, _, rfl, ⟨w, isW, rfl⟩, all₄⟩ := steps_cons all₃
  obtain rfl := steps_nil all₄
  obtain ⟨bare, _, known⟩ := reads untold_obliges made
  have callA : (untold a).call = .addresses _ true := congrArg sleepsOn isA.said
  have callB : (untold b).call = .poll ⟨0#i64⟩ _ := congrArg sleepsOn isB.said
  have callC : (untold c).call = .addresses hereCidrs.val true := congrArg sleepsOn isC.said
  have callW : (untold w).call = .wakeAt ⟨0#i64⟩ (some ⟨1000000#i64⟩) := congrArg sleepsOn isW.said
  obtain ⟨g, _, _, _, _, before, rfl, _, _, shown, _, _⟩ := Replay.last (steps := x ++ [untold a, untold b, untold c])
    (by simpa using replay)
  obtain ⟨g₀, _, first, dials, timeout, sent, got, zero⟩ := quiet_calls [untold a, untold b, untold c] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨by rw [callA]; rfl, ⟨?_, rfl⟩, fun g now clock => ?_⟩, ⟨by rw [callB]; rfl, ⟨?_, rfl⟩, fun g now clock => ?_⟩,
      by rw [callC]; rfl, ⟨?_, rfl⟩, fun g now clock => ?_⟩
    · obtain ⟨_, _, _, device⟩ := isA.device; exact device.1
    · unfold Clocked at clock; rw [callA] at clock; exact clock.trans now
    · refine (peer_poll isB).2.1.trans ?_; simp [dev]
    · unfold Clocked at clock; rw [callB] at clock; rw [clock, now]; rfl
    · obtain ⟨_, _, _, device⟩ := isC.device; exact device.1
    · unfold Clocked at clock; rw [callC] at clock; exact clock.trans now) before
  obtain ⟨outward, d, k⟩ := known early first
  obtain ⟨_, _, _, _, _, _, _, rfl, _, shownC, _, _⟩ := Replay.last (steps := x ++ [untold a, untold b]) (by simpa using before)
  have now : (untold w).now = 0 := by
    have clock := shown.clock
    unfold Clocked at clock
    rw [callW] at clock
    exact clock.trans (zero k.fresh.now)
  have held : heldBy (untold w).addressing false = [(3221225985, 24)] := by
    have here_ := shownC.settings.addresses false
    have same := shown.settings.addresses false
    rw [callC] at here_
    rw [callW] at same
    exact same.trans (here_.trans asked_here)
  have wakes := shown.polled
  unfold PollSays at wakes
  simp only [callW, now] at wakes
  rcases wakes.now with no | left
  · revert no; decide
  have quietB : (untold b).read = [] := (peer_poll isB).2.1.trans (by simp [dev])
  obtain ⟨_, _, _, deviceA⟩ := isA.device
  obtain ⟨_, _, _, deviceC⟩ := isC.device
  obtain ⟨_, _, _, deviceW⟩ := isW.device
  obtain ⟨back, inside, -⟩ := replay.none_went_inside (d := d) bare.plain (List.forall_mem_append.mpr ⟨outward, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.quiet callA deviceA.1 ⟨nofun, rfl⟩, .quiet callB quietB, .quiet callC deviceC.1 here_only, .quiet callW deviceW.1⟩⟩)
    (by rw [k.remote]; rfl)
  rcases (left.syns d (by rw [dials, k.dials]; exact List.mem_singleton.mpr rfl)).1 with ⟨seq, ⟨_, _, _, went, _⟩ | gone, _⟩ | why
  · rw [sent, k.fresh.sent] at went; simp at went
  · exact inside seq gone
  · exact no_excuse bare (by simp) held k.remote k.source4 k.source (by rw [got, k.fresh.got, k.got]; rfl) back
        (by rw [k.now]; decide)
      (by rw [timeout, k.handle]; exact k.timeout) why

end

end StackAccept

#print axioms StackAccept.untold_refuted
