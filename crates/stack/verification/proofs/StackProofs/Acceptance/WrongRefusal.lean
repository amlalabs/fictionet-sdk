import StackProofs.Acceptance.WrongSends
import StackProofs.Lemmas.SampleRoom

/-! # A refusal of an earlier poll excuses nothing

A program dials on bare IP and polls at 0 and at one millisecond. The device takes no frame at 0 and every frame from
one millisecond on. `staleRefusal` is the stack that runs, but it asks for the 44 octets of a SYN in the first poll
alone, and after that refusal it sends nothing more. In the first poll the text lets it (`first_excused`): the device
refused a frame in it. In the second the device was asked for nothing and refused nothing, so the SYN is missing.

`neverSends` in `WrongSends.lean` ends each poll with no refusal at all, and `blames` in `WrongEcho.lean` keeps back a
frame that stands before the refused one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- It gives no frame, and has room from one millisecond on. -/
def shutAtFirst : device.Device Unit where
  capabilities := fun _ => ok bareIp
  receive := fun dev _ => ok (none, dev)
  release := fun dev => ok dev
  transmit := fun dev now len => ok (if 1000 ≤ now.micros.val then some (blank len) else none, fun _ => dev)
  send := fun dev => ok dev

/-- At 0 it refuses the frame that `staleRefusal` asks for. -/
theorem shut_refuses : ∃ back, shutAtFirst.transmit () ⟨0#u64⟩ 44#usize = ok (none, back) := ⟨_, rfl⟩

theorem shut_receives : DeviceReceives shutAtFirst (fun _ => True) (fun _ => 0) where
  receive := @fun _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun some_ => absurd rfl some_⟩

theorem shut_sends (longest : Nat) : DeviceSends shutAtFirst (fun _ => True) longest where
  transmit := fun _ _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩⟩

theorem shut_read {now : fictionet_core.Time} {dev after : Unit} {read : List (List U8)}
    (run : Receives shutAtFirst now dev read after) : read = [] := by
  cases run with
  | none => rfl
  | frame asked => cases (Prod.mk.inj (Result.ok_injective asked)).1

def staleRefusal (step : Step) : Step := sending (fun _ => []) (if step.now = 0 then [44] else []) step

theorem staleRefusal_obliges : Obliges staleRefusal where
  addresses is := by simp only [staleRefusal, sending]; rw [is]; rfl
  add is := by simp only [staleRefusal, sending]; rw [is]; rfl
  connect is := by simp only [staleRefusal, sending]; rw [is]; rfl
  still _ still_ := ⟨still_.1, rfl⟩

/-- In a poll at 0 the refusal is an excuse. -/
theorem first_excused {step : Step} (now : step.now = 0) : (staleRefusal step).noRoom := by
  show (if step.now = 0 then [44] else []) ≠ []
  rw [ite_eq_left now]
  exact List.cons_ne_nil _ _

theorem staleRefusal_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed staleRefusal) := by
  intro meets
  obtain ⟨_, _, start, h, _, dial, _, device, _, _, reads⟩ := dial_run_on shutAtFirst () none
    (fun links ports ids now => (standard_bare_ip_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room shutAtFirst () false links ports ids now rfl).imp fun _ => And.left)
    sources ports ipv4Ids fromHere (by decide) fromHere_named
  have returns {final : (OnNet shutAtFirst).State} (calls : PublicTrace _ _ final) (t : fictionet_core.Time) :
      (PublicAsk.poll t : PublicAsk (OnNet shutAtFirst)).Returns final :=
    public_net_calls_return start calls _ ⟨addressesSet_owned _ _ .Off, _, _, shut_receives, shut_sends _, trivial⟩
  obtain ⟨said₁, next₁, ran₁⟩ := returns dial ⟨0#u64⟩
  obtain ⟨said₂, next₂, ran₂⟩ := returns (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.nil _))) ⟨1000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.cons (.poll ⟨1000#u64⟩ said₂ next₂ ran₂) (.nil _))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  have bare : OnBareIp s := made_bare made (caps := bareIp) rfl rfl
  obtain ⟨_, known⟩ := reads staleRefusal_obliges made
  obtain ⟨_, _, _, _, readP, _⟩ := isP.device
  obtain ⟨_, _, _, _, readQ, _⟩ := isQ.device
  have callP : (staleRefusal p).call = .poll ⟨0#u64⟩ said₁ := by simp only [staleRefusal, sending]; rw [isP.said]; rfl
  have callQ : (staleRefusal q).call = .poll ⟨1000#u64⟩ said₂ := by simp only [staleRefusal, sending]; rw [isQ.said]; rfl
  -- The poll at one millisecond, in which nothing is refused.
  obtain ⟨g₁, r₁, more₂, n₂, replay₁, rfl, nowQ, heldQ, does, rfl⟩ := polled replay callQ
  obtain ⟨g₀, r₀, more₁, n₁, replay₀, rfl, nowP, heldP, _, _⟩ := polled replay₁ callP
  obtain ⟨outward, d, k⟩ := known early replay₀
  have nowP : p.now = 0 := by rw [show p.now = _ from nowP, k.fresh.now]; rfl
  have nowQ : q.now = 1000 := (show q.now = _ from nowQ).trans (by show max p.now 1000 = 1000; rw [nowP]; rfl)
  have w := (k.waiting.next (o := o) (s := s) (step := staleRefusal p) (r := r₁) (more := more₁) (n := n₁) (shut_read readP) heldP).next
    (o := o) (s := s) (step := staleRefusal q) (r := r₁.and more₂) (more := more₂) (n := n₂) (shut_read readQ) heldQ
  have took : ¬ (staleRefusal q).noRoom := by
    show ¬ (if q.now = 0 then [44] else []) ≠ []
    rw [ite_eq_right (by rw [nowQ]; decide)]
    exact absurd rfl
  obtain ⟨few, back, inside, -⟩ := w.outside replay bare.plain (List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨outward,
    List.forall_mem_singleton.mpr (.quiet callP (shut_read readP))⟩, List.forall_mem_singleton.mpr (.quiet callQ (shut_read readQ))⟩)
  rcases (does.left.syns d (by rw [w.dials]; exact List.mem_singleton.mpr rfl)).1 with ⟨seq, ⟨_, _, _, went, _⟩ | gone, _⟩ | why
  · have went := List.mem_of_mem_drop went
    change _ ∈ (g₀.sent ++ [].map _) ++ [].map _ at went
    rw [k.fresh.sent] at went
    exact absurd went List.not_mem_nil
  · exact inside seq gone
  · exact w.no_excuse bare rfl (not_or.mpr ⟨took, few⟩) back (by show q.now < _; rw [nowQ, k.now]; decide) why

end

end StackAccept

#print axioms StackAccept.first_excused
#print axioms StackAccept.staleRefusal_refuted
