import StackProofs.Acceptance.WrongRuns

/-! # Stacks that send too little, or in a wrong name

Each is the stack that runs, on a constructed network of bare IP whose peer takes every frame and
says nothing, and each fails after a program opened a socket and dialled.

* `neverSends`: nothing ever goes out, though the device has room.
* `stopsAt`: it asks for room for a frame of 1000 octets, which this host has nothing for, and sends no frame since
  that is refused.
* `oneSyn`: the SYN goes, and nothing after it. It also leaves a second dial without its SYN: the
  one of the first dial does not count for it.
* `lateForEver`: it sends what is due till a program polls ten seconds late, and does what is due in
  that poll too; from then on nothing goes.
* `wrongSource`: every frame goes from 9.9.9.9.
* `asksTooMuch`: it asks in every poll for a frame of 70,000 octets, which no link here carries. A refusal of it
  would excuse what is due. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- The stack that runs, with `frames` for what goes out and `lengths` for what was refused. -/
def sending (frames : Step → List (List U8)) (lengths : List Nat) (step : Step) : Step :=
  { step with call := obliging step.call, wrote := frames step, refused := lengths }

def neverSends : Step → Step := sending (fun _ => []) []

def stopsAt : Step → Step := sending (fun _ => []) [1000]

def oneSyn : Step → Step := sending (fun step => if step.now = 0 then step.wrote.take 1 else []) []

def lateForEver : Step → Step := sending (fun step => if step.now ≤ 10000000 then step.wrote.take 1 else []) []

/-- The IPv4 packet with the source 9.9.9.9. -/
def fromNine (frame : List U8) : List U8 :=
  if 16 ≤ frame.length then frame.take 12 ++ [9#u8, 9#u8, 9#u8, 9#u8] ++ frame.drop 16 else []

def wrongSource : Step → Step := sending (fun step => step.wrote.map fromNine) []

def asksTooMuch : Step → Step := fun step => { sending (·.wrote) [] step with
  refused := if step.wrote = [] ∧ step.now = 0 then [] else [70000] }

theorem sending_obliges {frames : Step → List (List U8)} {lengths : List Nat}
    (none_ : ∀ step, step.wrote = [] → frames step = []) : Obliges (sending frames lengths) where
  addresses is := by simp only [sending]; rw [is]; rfl
  add is := by simp only [sending]; rw [is]; rfl
  connect is := by simp only [sending]; rw [is]; rfl
  still _ still_ := ⟨still_.1, none_ _ still_.2⟩

/-- A program dials and polls at 0. With no refusal, the SYN is among the frames that went. -/
theorem first_poll {frames : Step → List (List U8)}
    (none_ : ∀ step, step.wrote = [] → frames step = []) (meets : MeetsRfc (changed (sending frames [])))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) (at_ : sockets.ListenEndpoint)
    (port : at_.port ≠ 0#u16) (named : ∀ a, at_.address = some a → a = here) :
    ∃ (d : Dial) (step : Step) (seq : Nat), step.now = 0 ∧ d.remote = there ∧ isV6 d.source = false ∧
      valueOf d.source = 3221225985 ∧ ∃ frame ∈ frames step, CarriesSyn .Ip frame d.toFlow seq := by
  obtain ⟨_, middle, start, h, _, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle at_ port named
  obtain ⟨said, next, ran⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start (join dial (.cons (.poll ⟨0#u64⟩ said next ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨bare, _, known⟩ := reads (sending_obliges none_) made
  obtain ⟨called, read, _, _⟩ := peer_poll isP
  have called : (sending frames [] p).call = .poll ⟨0#u64⟩ said := by simp only [sending]; rw [called]; rfl
  obtain ⟨g₀, r₀, more, n, before, rfl, now, held, does, rfl⟩ := polled replay called
  obtain ⟨outward, d, k⟩ := known early before
  have now : p.now = 0 := by rw [show p.now = _ from now, k.fresh.now]; rfl
  have quiet : p.read = [] := by rw [read, dev]; rfl
  have w := k.waiting.next (o := o) (s := s) (step := sending frames [] p) (r := r₀.and more) (more := more) (n := n) quiet held
  obtain ⟨few, back, inside, -⟩ := w.outside replay bare.plain
    (List.forall_mem_append.mpr ⟨outward, List.forall_mem_singleton.mpr (.quiet called quiet)⟩)
  rcases (does.left.syns d (by rw [w.dials]; exact List.mem_singleton.mpr rfl)).1 with
    ⟨seq, ⟨at_', window, frame, went, syn, _⟩ | gone, _⟩ | why
  · refine ⟨d, p, seq, now, k.remote, k.source4, k.source, frame, ?_, bare.medium ▸ syn⟩
    have went := List.mem_of_mem_drop went
    change _ ∈ g₀.sent ++ (frames p).map _ at went
    rw [k.fresh.sent, List.nil_append] at went
    obtain ⟨_, mem, eq⟩ := List.mem_map.mp went
    cases eq
    exact mem
  · exact absurd gone (inside seq)
  · exact absurd why (w.no_excuse bare rfl (not_or.mpr ⟨absurd rfl, few⟩) back (by show p.now < _; rw [now, k.now]; decide))

theorem neverSends_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed neverSends) := by
  intro meets
  obtain ⟨_, _, _, _, _, _, _, _, went, _⟩ :=
    first_poll (fun _ _ => rfl) meets sources ports ipv4Ids fromHere (by decide) fromHere_named
  cases went

/-- Neither the frames that came nor what the program gave the sockets makes a frame of 1000 octets. -/
theorem stopsAt_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed stopsAt) := by
  intro meets
  obtain ⟨_, _, start, h, _, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨said, next, ran⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start (join dial (.cons (.poll ⟨0#u64⟩ said next ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨_, _, known⟩ := reads (sending_obliges fun _ _ => rfl) made
  obtain ⟨_, read, _, _⟩ := peer_poll isP
  obtain ⟨g₀, _, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  obtain ⟨-, d, k⟩ := known early before
  rcases shown.cause 1000 (List.mem_singleton.mpr rfl) (by decide) with got | udp | leaving | ⟨h, gave⟩
  · exact got (by show g₀.got.map _ ++ p.read = []; rw [k.fresh.got, read, dev]; rfl)
  · exact udp k.short.1
  · exact leaving k.short.2.1
  · exact gave (k.short.2.2 h)

/-- The device carries packets of 1500 octets. -/
theorem asksTooMuch_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed asksTooMuch) := by
  intro meets
  obtain ⟨_, _, start, h, _, dial, _, long, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨said, next, ran⟩ := peer_poll_returns start dial ⟨1000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start (join dial (.cons (.poll ⟨1000#u64⟩ said next ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  have obliges := sending_obliges (frames := (·.wrote)) (lengths := []) fun _ none_ => none_
  obtain ⟨bare, _, known⟩ := reads (change := asksTooMuch) ⟨obliges.addresses, obliges.add, obliges.connect, obliges.still⟩ made
  obtain ⟨called, _, _, _⟩ := peer_poll isP
  obtain ⟨g₀, _, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  obtain ⟨-, d, k⟩ := known early before
  have now : p.now = 1000 := by
    have clock := shown.clock
    unfold Clocked at clock
    simp only [asksTooMuch, sending] at clock
    rw [called] at clock
    refine (show p.now = max g₀.now _ from clock).trans ?_
    rw [k.fresh.now]; rfl
  have few := shown.asked 70000 (by
    simp only [asksTooMuch]
    rw [ite_eq_right (by rw [now]; rintro ⟨_, no⟩; cases no)]
    exact List.mem_singleton.mpr rfl)
  rw [made_mtu made long bare.medium, bare.medium] at few
  revert few; decide

/-- The program named no source, so it has to be the host's own, and the SYN has to carry it. -/
theorem wrongSource_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed wrongSource) := by
  intro meets
  obtain ⟨d, step, seq, _, remote, source4, source, frame, went, syn⟩ :=
    first_poll (fun _ none_ => by rw [none_]; rfl) meets sources ports ipv4Ids ⟨none, 1024#u16⟩ (by decide)
      (fun _ no => by cases no)
  obtain ⟨real, _, rfl⟩ := List.mem_map.mp went
  unfold CarriesSyn at syn
  rw [remote] at syn
  have four := syn.1
  rw [show isV6 there.address = false from rfl] at four
  obtain ⟨_, version, _, from_, _⟩ := four
  change octet (packetIn .Ip (fromNine real)) 0 / 16 = 4 at version
  change ((packetIn .Ip (fromNine real)).drop 12).take 4 = octetsOf d.source at from_
  simp only [packetIn, linkHeader, List.drop_zero] at version from_
  unfold fromNine at version from_
  split at from_
  · rename_i long
    rw [List.append_assoc, List.drop_left' (by simp; omega)] at from_
    have nine : octetsOf d.source = [9#u8, 9#u8, 9#u8, 9#u8] := from_.symm
    cases is : d.source with
    | V6 _ => rw [is] at source4; cases source4
    | V4 a =>
      rw [is] at nine source
      simp only [valueOf, octetsOf] at nine source
      rw [CodecMeaning.u32_from_be_bytes, nine] at source
      revert source; decide
  · rename_i short
    rw [ite_eq_right short] at version
    cases version

/-! ## Again and again -/

open Classical in
/-- With `most` frames gone since the dial, none after `last`, the next SYN is due by the time that
RFC 6298 gives for the last of `most`, or by twice the time of `last` and a second. -/
theorem due_again {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom : Prop} {addressing : iface.Addressing}
    {clock last : Int} {most : Nat} {d : Dial} (bare : s.medium = .Ip) (got : g.got.length = d.got)
    (outside : ¬ WentInside s r d (ComesBack · d.toFlow) ∧ synTimes s r g d =
      ((g.sent.drop d.sent).filter fun sent => ∃ seq, CarriesSyn s.medium sent.2 d.toFlow seq).map Prod.fst)
    (gone : ∃ at_ seq window, SynOf s.medium g d at_ seq window) (few : g.sent.length ≤ most)
    (from0 : 0 ≤ last) (early : ∀ x ∈ g.sent, x.1 ≤ last) (again : SynAgain o s r g noRoom addressing clock d) :
    (clock < last + 1000 * (1000 * 2 ^ (most - 1) + 1) ∨ clock < last + last + 1000 * (1000 + 1)) ∨
      NoSyn o s r g noRoom addressing clock d := by
  obtain ⟨at_, seq, _, frame, went, syn, _⟩ := gone
  obtain ⟨back, times⟩ := outside
  have here_ : at_ ∈ synTimes s r g d :=
    times ▸ List.mem_map.mpr ⟨(at_, frame), List.mem_filter.mpr ⟨went, decide_eq_true ⟨seq, syn⟩⟩, rfl⟩
  have count : (synTimes s r g d).length ≤ most := by
    rw [times, List.length_map]
    exact (List.length_filter_le _ _).trans ((List.length_drop ▸ Nat.sub_le _ _).trans few)
  obtain ⟨newest, is⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem here_)
  have at_most : newest ≤ last := by
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (times ▸ List.max?_mem is)
    exact early x (List.mem_of_mem_drop (List.mem_filter.mp mem).1)
  have start := max_le at_most from0
  rcases again bare got back _ is with soon | ⟨soon, -⟩ | no
  case inr.inl => exact .inl (.inr (by linarith [le_max_right d.now 0]))
  case inr.inr => exact .inr no
  refine .inl (.inl ?_)
  have power : 2 ^ ((synTimes s r g d).length - 1) ≤ 2 ^ (most - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right count 1)
  have power' : ((2 ^ ((synTimes s r g d).length - 1) : Nat) : Int) ≤ ((2 ^ (most - 1) : Nat) : Int) := by exact_mod_cast power
  push_cast at power'
  linarith

/-- What a poll at `t` does for the dial `d`, on a stack that sends as `frames` says over the silent
peer: `g₀` is what the program knew before it, `g` after it. -/
structure OnePoll (s : Settings) (frames : Step → List (List U8)) (d : Dial) (t : Int) (p : Step) (g₀ g : Program) : Prop where
  waits : Waiting g d
  same : g.nm = g₀.nm ∧ g.tcps = g₀.tcps ∧ g.options = g₀.options
  now : g.now = t
  at_ : p.now = t
  sent : g.sent = g₀.sent ++ (frames p).map (t, ·)
  gone : t < d.now + 180000000 → (∃ at_ seq window, SynOf s.medium g d at_ seq window) ∧
    ∀ last most, g.sent.length ≤ most → 0 ≤ last → (∀ x ∈ g.sent, x.1 ≤ last) →
      t < last + 1000 * (1000 * 2 ^ (most - 1) + 1) ∨ t < last + last + 1000 * (1000 + 1)

theorem one_poll {o : Offsets} {s : Settings} {frames : Step → List (List U8)} {t : fictionet_core.Time}
    {said : iface.PollResult} {x : List Step} {p : Step} {g : Program} {r : Records} (bare : OnBareIp s)
    (replay : Replay o s (x ++ [sending frames [] p]) g r) (call : p.call = .poll t said) (quiet : p.read = []) :
    ∃ g₀ r₀, Replay o s x g₀ r₀ ∧ ∀ d, (∀ step ∈ x, Outward s.medium step) → Waiting g₀ d → g₀.now ≤ t.micros.val →
      OnePoll s frames d t.micros.val p g₀ g ∧ ∀ step ∈ x ++ [sending frames [] p], Outward s.medium step := by
  have call : (sending frames [] p).call = .poll t said := by simp only [sending]; rw [call]; rfl
  obtain ⟨g₀, r₀, more, n, before, rfl, now, held, does, rfl⟩ := polled replay call
  refine ⟨g₀, r₀, before, fun d outward w₀ le => ?_⟩
  have outward := List.forall_mem_append.mpr ⟨outward, List.forall_mem_singleton.mpr (.quiet call quiet)⟩
  have now : p.now = t.micros.val := (show p.now = _ from now).trans (max_eq_right le)
  have w := w₀.next (o := o) (s := s) (step := sending frames [] p) (r := r₀.and more) (more := more) (n := n) quiet held
  refine ⟨⟨w, ⟨rfl, rfl, rfl⟩, now, now, by show g₀.sent ++ (frames p).map (p.now, ·) = _; rw [now], fun soon => ?_⟩, outward⟩
  obtain ⟨few, back, inside, times⟩ := w.outside replay bare.plain outward
  have not_ := w.no_excuse (o := o) (r := r₀.and more) (noRoom := (sending frames [] p).noRoom ∨ InsideFull more) (clock := p.now)
    (addressing := (sending frames [] p).addressing) bare rfl (not_or.mpr ⟨absurd rfl, few⟩) back (by rw [now]; exact soon)
  obtain ⟨gone, again⟩ := does.left.syns d (by rw [w.dials]; exact List.mem_singleton.mpr rfl)
  obtain ⟨seq, sent, -⟩ := gone.resolve_right not_
  obtain ⟨at_, window, syn⟩ := sent.resolve_right (inside seq)
  refine ⟨⟨at_, seq, window, syn⟩, fun last most few from0 early => ?_⟩
  have := (due_again bare.medium w.got ⟨back, times _⟩ ⟨at_, seq, window, syn⟩ few from0 early again).resolve_right not_
  rw [← now]
  exact this

theorem silent_after {before : PeerState} (idle_ : before = idle) (frames : List (List U8)) :
    ({ before with queue := [] } : PeerState).tookAll silent frames = idle := by
  subst idle_; exact tookAll_silent _ rfl frames

theorem take_none (P : Step → Prop) [DecidablePred P] (step : Step) (none_ : step.wrote = []) :
    (if P step then step.wrote.take 1 else []) = [] := by rw [none_]; simp

theorem take_few (P : Prop) [Decidable P] (list : List (List U8)) : (if P then list.take 1 else []).length ≤ 1 := by
  split
  · rw [List.length_take]; exact Nat.min_le_left _ _
  · exact Nat.zero_le _

/-- The SYN went at 0. At ten seconds nobody answered, and it did not go again. -/
theorem oneSyn_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed oneSyn) := by
  intro meets
  obtain ⟨_, middle, start, h, _, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨said₁, next₁, ran₁⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨said₂, next₂, ran₂⟩ := peer_poll_returns start (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.nil _))) ⟨10000000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.cons (.poll ⟨10000000#u64⟩ said₂ next₂ ran₂) (.nil _))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  obtain ⟨bare, _, known⟩ := reads (sending_obliges (take_none (·.now = 0))) made
  obtain ⟨callP, readP, _, devP⟩ := peer_poll isP
  obtain ⟨callQ, readQ, _, _⟩ := peer_poll isQ
  have quietP : p.read = [] := by rw [readP, dev]; rfl
  have quietQ : q.read = [] := by rw [readQ, devP, silent_after dev]; rfl
  obtain ⟨g₁, r₁, replay₁, second⟩ := one_poll bare replay callQ quietQ
  obtain ⟨g₀, r₀, replay₀, first⟩ := one_poll bare replay₁ callP quietP
  obtain ⟨outward, d, k⟩ := known early replay₀
  obtain ⟨one, outward⟩ := first d outward k.waiting (by rw [k.fresh.now]; decide)
  obtain ⟨two, -⟩ := second d outward one.waits (by rw [one.now]; decide)
  have sent : g.sent = (if p.now = 0 then p.wrote.take 1 else []).map (0, ·) := by
    rw [two.sent, one.sent, k.fresh.sent, two.at_]; simp
  have late := (two.gone (by rw [k.now]; decide)).2 0 1 (by rw [sent, List.length_map]; exact take_few _ _) (by decide) (by
    intro y mem; rw [sent] at mem; obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; exact le_refl _)
  revert late; decide

/-- The SYN went at 0 and again at ten seconds. A hundred seconds later it did not go a third time. -/
theorem lateForEver_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed lateForEver) := by
  intro meets
  obtain ⟨_, middle, start, h, _, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨said₁, next₁, ran₁⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨said₂, next₂, ran₂⟩ := peer_poll_returns start (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.nil _))) ⟨10000000#u64⟩
  obtain ⟨said₃, next₃, ran₃⟩ := peer_poll_returns start (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁)
    (.cons (.poll ⟨10000000#u64⟩ said₂ next₂ ran₂) (.nil _)))) ⟨110000000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.cons (.poll ⟨10000000#u64⟩ said₂ next₂ ran₂)
      (.cons (.poll ⟨110000000#u64⟩ said₃ next₃ ran₃) (.nil _)))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨z, isZ, rfl⟩, all₃⟩ := steps_cons all₂
  obtain rfl := steps_nil all₃
  rw [List.append_cons, List.append_cons (_ ++ _)] at replay
  obtain ⟨bare, _, known⟩ := reads (sending_obliges (take_none (·.now ≤ 10000000))) made
  obtain ⟨callP, readP, _, devP⟩ := peer_poll isP
  obtain ⟨callQ, readQ, _, devQ⟩ := peer_poll isQ
  obtain ⟨callZ, readZ, _, _⟩ := peer_poll isZ
  have quietP : p.read = [] := by rw [readP, dev]; rfl
  have quietQ : q.read = [] := by rw [readQ, devP, silent_after dev]; rfl
  have quietZ : z.read = [] := by rw [readZ, devQ, silent_after (devP.trans (silent_after dev _))]; rfl
  obtain ⟨g₂, r₂, replay₂, third⟩ := one_poll bare replay callZ quietZ
  obtain ⟨g₁, r₁, replay₁, second⟩ := one_poll bare replay₂ callQ quietQ
  obtain ⟨g₀, r₀, replay₀, first⟩ := one_poll bare replay₁ callP quietP
  obtain ⟨outward, d, k⟩ := known early replay₀
  obtain ⟨one, outward⟩ := first d outward k.waiting (by rw [k.fresh.now]; decide)
  obtain ⟨two, outward⟩ := second d outward one.waits (by rw [one.now]; decide)
  obtain ⟨three, -⟩ := third d outward two.waits (by rw [two.now]; decide)
  have sent : g.sent = (if p.now ≤ 10000000 then p.wrote.take 1 else []).map (0, ·) ++
      (if q.now ≤ 10000000 then q.wrote.take 1 else []).map (10000000, ·) := by
    rw [three.sent, two.sent, one.sent, k.fresh.sent, three.at_]; simp
  have late := (three.gone (by rw [k.now]; decide)).2 10000000 2 (by
      rw [sent, List.length_append, List.length_map, List.length_map]
      exact Nat.add_le_add (take_few _ _) (take_few _ _)) (by decide) (by
    intro y mem
    rw [sent] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; show (0 : Int) ≤ 10000000; decide
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; exact le_refl (10000000 : Int))
  revert late; decide

end

end StackAccept

#print axioms StackAccept.neverSends_refuted
#print axioms StackAccept.stopsAt_refuted
#print axioms StackAccept.wrongSource_refuted
#print axioms StackAccept.oneSyn_refuted
#print axioms StackAccept.lateForEver_refuted
#print axioms StackAccept.asksTooMuch_refuted
