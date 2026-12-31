import StackProofs.Acceptance.WrongSends

/-! # The SYN of one dial does not count for the next

The program dials and polls, and the SYN goes. It aborts the connection and dials again, between the
same ends, and polls. `oneSyn` sends nothing then: the only SYN that went is older than the dial. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

theorem oneSyn_refuted_by_a_second_dial (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed oneSyn) := by
  intro meets
  obtain ⟨_, middle, start, h, minted, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨said₁, next₁, ran₁⟩ := peer_poll_returns start dial ⟨0#i64⟩
  obtain ⟨gone, next₂, ran₂⟩ := public_net_calls_return start (join dial (.cons (.poll ⟨0#i64⟩ said₁ next₁ ran₁) (.nil _)))
    (.abortTcp h minted) trivial
  obtain ⟨opened, next₃, context, ran₃⟩ := public_net_calls_return start
    (join dial (.cons (.poll ⟨0#i64⟩ said₁ next₁ ran₁) (.cons (.abortTcp h minted gone next₂ ran₂) (.nil _))))
    (.connect h minted there fromHere) (fun zero => absurd zero (by decide))
  obtain ⟨said₄, next₄, ran₄⟩ := peer_poll_returns start
    (join dial (.cons (.poll ⟨0#i64⟩ said₁ next₁ ran₁) (.cons (.abortTcp h minted gone next₂ ran₂)
      (.cons (.connect h minted there fromHere opened next₃ context ran₃) (.nil _))))) ⟨1000#i64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.poll ⟨0#i64⟩ said₁ next₁ ran₁) (.cons (.abortTcp h minted gone next₂ ran₂)
      (.cons (.connect h minted there fromHere opened next₃ context ran₃) (.cons (.poll ⟨1000#i64⟩ said₄ next₄ ran₄) (.nil _))))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨c, isC, rfl⟩, all₃⟩ := steps_cons all₂
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, all₄⟩ := steps_cons all₃
  obtain rfl := steps_nil all₄
  rw [List.append_cons, List.append_cons (_ ++ _), List.append_cons ((_ ++ _) ++ _)] at replay
  obtain ⟨bare, _, known⟩ := reads (sending_obliges (take_none (·.now = 0))) made
  obtain ⟨callP, readP, _, devP⟩ := peer_poll isP
  obtain ⟨callQ, readQ, _, _⟩ := peer_poll isQ
  have quietP : p.read = [] := by rw [readP, dev]; rfl
  have quietQ : q.read = [] := by rw [readQ, show _ = idle from devP.trans (silent_after dev _)]; rfl
  have callA : (oneSyn a).call = .tcpAbort h gone := congrArg obliging isA.said
  have callC : (oneSyn c).call = .tcpConnect h there fromHere (.Ok ()) := congrArg obliging isC.said
  obtain ⟨_, _, _, deviceA⟩ := isA.device
  obtain ⟨_, _, _, deviceC⟩ := isC.device
  have stillA : Still (oneSyn a) := ⟨deviceA.1, take_none (·.now = 0) a deviceA.2.2⟩
  have stillC : Still (oneSyn c) := ⟨deviceC.1, take_none (·.now = 0) c deviceC.2.2⟩
  obtain ⟨g₃, r₃, before₃, last⟩ := one_poll bare replay callQ quietQ
  obtain ⟨g₂, r₂, more₃, told₃, n₃, before₂, _, rfl, _, shownC, tellsC, _⟩ := Replay.last before₃
  obtain ⟨g₁, r₁, more₂, told₂, n₂, before₁, _, rfl, _, shownA, tellsA, _⟩ := Replay.last before₂
  obtain ⟨g₀, r₀, before₀, first⟩ := one_poll bare before₁ callP quietP
  obtain ⟨outward, d, k⟩ := known early before₀
  obtain ⟨one, outward⟩ := first d outward k.waiting (by rw [k.fresh.now]; decide)
  have w := one.waits
  have tcpA := tellsA.1.1
  rw [callA] at tcpA
  have nm : g₁.nm h = some d.nm := by rw [one.same.1]; exact k.nm
  cases gone with
  | Err _ => exact tcpA.1 (by rw [one.same.2.1]; exact k.has)
  | Ok _ =>
    have is₂ : told₂ = g₁.ending h (some .aborted) := tcpA.2.2
    have none₂ : told₂.dials = [] := by
      rw [is₂]
      simp [Program.ending, w.dials, nm]
    -- The clock and the addresses stand.
    have now₂ : (oneSyn a).now = 0 := by
      have clock := shownA.clock
      unfold Clocked at clock
      rw [callA] at clock
      exact clock.trans one.now
    have now₃ : (oneSyn c).now = 0 := by
      have clock := shownC.clock
      unfold Clocked at clock
      rw [callC] at clock
      exact clock.trans now₂
    have held₂ : heldBy (oneSyn a).addressing false = [(3221225985, 24)] := by
      have held := shownA.settings.addresses false
      rw [callA] at held
      exact held.trans w.addrs
    have held₃ : heldBy (oneSyn c).addressing false = [(3221225985, 24)] := by
      have held := shownC.settings.addresses false
      rw [callC] at held
      exact held.trans held₂
    have tcpC := tellsC.1.1
    rw [callC] at tcpC
    obtain ⟨_, call, new, source, port, _, ⟨_, address, _, ports, addr, _⟩, _, _, ⟨_, is⟩, is₃, _⟩ := tcpC
    rw [ports] at is
    injection is with _ sameA _
    obtain rfl : address = here := addr
    subst sameA
    generalize after₂ : told₂.after o s (oneSyn a) (r₁.and more₂) more₂ n₂ = g₂ at *
    have dials₂ : g₂.dials = [] := by rw [← after₂]; exact none₂
    have options₂ : g₂.options h = newTcpOptions := by
      rw [← after₂]; show told₂.options h = _; rw [is₂]; show g₁.options h = _; rw [one.same.2.2]; exact k.options
    have waits : Waiting (told₃.after o s (oneSyn c) (r₂.and more₃) more₃ n₃)
        ⟨⟨here, port, there⟩, h, new, (oneSyn c).now, g₂.sent.length, g₂.got.length, (r₂.and more₃).linkLog.length⟩ := by
      refine ⟨?_, ?_, held₃, ?_, rfl, rfl, value_here⟩
      · show told₃.dials = _; rw [is₃]; simp [Program.opened, dials₂]
      · show told₃.timeout h = _; rw [is₃]; simp [Program.opened, put, options₂, newTcpOptions]
      · show (told₃.got ++ (oneSyn c).read.map _).length = _; rw [is₃, stillC.1, List.map_nil, List.append_nil]; rfl
    obtain ⟨two, -⟩ := last _ (List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨outward,
      List.forall_mem_singleton.mpr (.quiet callA stillA.1)⟩, List.forall_mem_singleton.mpr
        (.quiet callC stillC.1 ⟨rfl, by rw [value_there]; decide⟩)⟩) waits (by show (oneSyn c).now ≤ _; rw [now₃]; decide)
    obtain ⟨⟨_, _, _, _, went, _⟩, _⟩ := two.gone (by show _ < (oneSyn c).now + _; rw [now₃]; decide)
    have late : ¬ q.now = 0 := by rw [two.at_]; decide
    rw [two.sent, show (if q.now = 0 then q.wrote.take 1 else []) = [] from ite_eq_right late] at went
    change _ ∈ ((told₃.sent ++ (oneSyn c).wrote.map _) ++ []).drop g₂.sent.length at went
    rw [is₃, stillC.2, List.map_nil, List.append_nil, List.append_nil] at went
    change _ ∈ g₂.sent.drop g₂.sent.length at went
    rw [List.drop_length] at went
    cases went

end

end StackAccept

#print axioms StackAccept.oneSyn_refuted_by_a_second_dial
