import StackProofs.Acceptance.WrongFrames
import StackProofs.Acceptance.WholeStackWrong
import StackProofs.Acceptance.NotAlone
import StackProofs.Lemmas.SampleRoom

/-! # A stack that sends no data on a device that takes every whole frame

The device is an Ethernet of 1500 octets of IP that lends exactly 1514 octets for a frame, always. So it
has room for the longest frame there is on it, always.

`keepsData` sends the SYN of the connection the program dials and nothing after it: the peer's answer comes,
a SEND says that it took the octets, and the next poll sends none of them and asks for no room. The
statement refuses it: only a refusal in that very poll would excuse the octets that stay (`Step.noRoom`), or a notice
that nobody answered for the peer's next hop, which no Link gives in the first second (`early_answered`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- It lends 1514 octets for every frame, and gives the frame `reply` once, from one millisecond on. The
state says whether `reply` is still to come. -/
def wholeFrames (reply : Slice U8) : device.Device Bool where
  capabilities := fun _ => ok ethernet
  receive := fun waits now => ok (if waits = true ∧ 1000 ≤ now.micros.val then some reply else none, waits)
  release := fun _ => ok false
  transmit := fun waits _ _ => ok (some (blank 1514#usize), fun _ => waits)
  send := fun waits => ok waits

variable {reply : Slice U8}

theorem wholeFrames_receives : DeviceReceives (wholeFrames reply) (fun _ => True) (·.toNat) where
  receive := by
    intro waits _ _
    refine ⟨_, _, rfl, fun _ => trivial, fun some_ => ⟨_, rfl, trivial, ?_⟩⟩
    split at some_
    · rename_i now; rw [now.1]; decide
    · exact (some_ rfl).elim

theorem wholeFrames_sends (most : Nat) : DeviceSends (wholeFrames reply) (fun _ => True) most where
  transmit := fun _ _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩⟩

/-- A poll returns on this device, after any calls. -/
theorem wholeFrames_poll_returns {initial final : (OnNet (wholeFrames reply)).State} (start : PublicNetStart _ initial)
    (calls : PublicTrace _ initial final) (timestamp : time.Instant) :
    (PublicAsk.poll timestamp : PublicAsk (OnNet (wholeFrames reply))).Returns final :=
  public_net_calls_return start calls _
    ⟨addressesSet_owned _ _ .Off, _, _, wholeFrames_receives, wholeFrames_sends _, trivial⟩

/-- It gives the reply once, when its time has come. -/
theorem wholeFrames_read {now : time.Instant} {dev after : Bool} {read : List (List U8)}
    (run : Receives (wholeFrames reply) now dev read after) :
    if dev = true ∧ 1000 ≤ now.micros.val then read = [reply.val] ∧ after = false else read = [] ∧ after = dev := by
  induction run with
  | none asked =>
    obtain ⟨none_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    split at none_
    · cases none_
    · rename_i no; rw [ite_eq_right no]; exact ⟨rfl, rfl⟩
  | frame asked released _ ih =>
    obtain ⟨some_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Result.ok_injective released
    split at some_
    · rename_i yes
      obtain rfl := Option.some.inj some_
      rw [ite_eq_right (by rintro ⟨no, _⟩; cases no)] at ih
      obtain ⟨rfl, rfl⟩ := ih
      rw [ite_eq_left yes]; exact ⟨rfl, rfl⟩
    · cases some_

theorem wholeFrames_wrote {now : time.Instant} {dev after : Bool} {refused : List Nat} {wrote : List (List U8)}
    (run : Sends (wholeFrames reply) now dev refused wrote after) : after = dev := by
  induction run with
  | nothing => rfl
  | refused asked _ _ ih =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    exact ih
  | sent asked _ _ _ gave _ ih =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Result.ok_injective gave
    exact ih

/-- What a poll reads there. -/
theorem whole_frames_go {before next : (OnNet (wholeFrames reply)).State} {t : time.Instant} {said : iface.PollResult}
    {ran} {step : Step} (is : StepOf (p := OnNet (wholeFrames reply)) (.poll (before := before) t said next ran) step) :
    step.call = .poll t said ∧ ∃ clock : time.Instant, step.now = clock.micros.val ∧
      if (show Bool from before.dev) = true ∧ 1000 ≤ clock.micros.val then step.read = [reply.val] ∧ next.dev = false
      else step.read = [] ∧ next.dev = before.dev := by
  obtain ⟨clock, _, now, middle, reads, sent⟩ := is.device
  exact ⟨is.said, clock, now, wholeFrames_wrote sent ▸ wholeFrames_read reads⟩

theorem made_ethernet {state : (OnNet (wholeFrames reply)).State} {o : Offsets} {start : PublicNetStart _ state} {s : Settings}
    (made : MadeAsAsked o start s) (station_ : start.address.isSome)
    (long : start.packetBytes = 1500#usize) : s.medium = .Ethernet ∧ s.mtu.val = 1500 := by
  obtain ⟨caps, run, medium, mtu, _⟩ := made.device
  obtain rfl := Result.ok_injective (show ok ethernet = ok caps from run)
  obtain ⟨address, is⟩ := Option.isSome_iff_exists.mp station_
  rw [is] at medium
  have medium : s.medium = .Ethernet := medium
  refine ⟨medium, ?_⟩
  rw [mtu, medium, long]
  decide

/-! ## The frames -/

/-- The SYN of the connection, with the sequence number 100, from the station 02:00:00:00:00:01. -/
def dialFrame : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 8#u8, 0#u8,
    69#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8, 246#u8, 199#u8, 192#u8, 0#u8, 2#u8, 1#u8,
    192#u8, 0#u8, 2#u8, 7#u8, 4#u8, 0#u8, 0#u8, 80#u8, 0#u8, 0#u8, 0#u8, 100#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    80#u8, 2#u8, 32#u8, 0#u8, 7#u8, 38#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

theorem dialFrame_syn : CarriesSyn .Ethernet dialFrame flow 100 := by
  refine ⟨⟨show word dialFrame 12 = _ from ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide

/-- It has no octet of the stream, and asks for no next hop. -/
theorem dialFrame_only (seq : Nat) (data : List U8) (hop : List UInt8) :
    ¬ CarriesFirst .Ethernet dialFrame flow seq data ∧ ¬ AsksFor .Ethernet dialFrame hop := by
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, -, -, some_, -⟩; exact some_ (by decide)
  · rintro ⟨-, ⟨no, -⟩ | ⟨no, -⟩⟩ <;> exact absurd (show word dialFrame 12 = _ from no) (by decide)

/-- The peer's answer, for that station. -/
def answerFrame : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 8#u8, 0#u8] ++ accepts 100 ++
    [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

theorem answerFrame_length : answerFrame.length = 60 := by simp [answerFrame, accepts_length]

theorem answerFrame_packet : (packetIn .Ethernet answerFrame).take 40 = accepts 100 := by
  rw [packetIn, answerFrame, List.append_assoc, show linkHeader .Ethernet = 14 from rfl, List.drop_left' (by rfl)]
  exact List.take_left' (accepts_length 100)

theorem answerFrame_window : word (segmentIn false (packetIn .Ethernet answerFrame)) 14 = 8192 := by
  simp [answerFrame, packetIn, linkHeader, segmentIn, accepts, fromPeer, ipHead, segment, two, four, bothEnds, octet, word, oct_val]

/-! ## The stack -/

/-- The stack that runs, but that a poll shows the SYN at the time 0 and no frame later, and asks for no room. -/
def keepsData (step : Step) : Step :=
  { step with
    call := tookEverything (obliging step.call)
    wrote := match step.call with
      | .poll asked _ => if asked.micros.val = 0 then [dialFrame] else []
      | _ => step.wrote
    refused := [] }

theorem keepsData_obliges : Obliges keepsData where
  addresses is := by simp only [keepsData]; rw [is]; rfl
  add is := by simp only [keepsData]; rw [is]; rfl
  connect is := by simp only [keepsData]; rw [is]; rfl
  still := fun {step} call still_ => by
    refine ⟨still_.1, ?_⟩
    simp only [keepsData]
    generalize step.call = c at call
    cases c <;> first | exact still_.2 | cases call

theorem keepsData_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed keepsData) := by
  intro meets
  let reply : Slice U8 := Slice.from answerFrame (by rw [answerFrame_length]; scalar_tac)
  have station_ : LinkEffect.isInvalidEthAddress .Ethernet (Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide)) = false := by decide
  obtain ⟨_, middle, start, h, minted, dial, dev, _, address, long, reads⟩ := dial_run_on (wholeFrames reply) true
    (some (Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide)))
    (fun links ports ids now => (standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (wholeFrames reply) true false _ links ports ids now rfl station_).imp
      fun _ => And.left) sources ports ipv4Ids fromHere (by decide) fromHere_named
  obtain ⟨said₁, next₁, ran₁⟩ := wholeFrames_poll_returns start dial ⟨0#i64⟩
  let one := join dial (.cons (.poll ⟨0#i64⟩ said₁ next₁ ran₁) (.nil _))
  obtain ⟨said₂, next₂, ran₂⟩ := wholeFrames_poll_returns start one ⟨1000#i64⟩
  let two_ := join one (.cons (.poll ⟨1000#i64⟩ said₂ next₂ ran₂) (.nil _))
  obtain ⟨sent, next₃, ran₃⟩ := public_net_calls_return start two_ (.tcpSendSlice h minted hello) trivial
  let three := join two_ (.cons (.tcpSendSlice h minted hello sent next₃ ran₃) (.nil _))
  obtain ⟨said₄, next₄, ran₄⟩ := wholeFrames_poll_returns start three ⟨2000#i64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, _, _, replay⟩ := meets _ start (join three (.cons (.poll ⟨2000#i64⟩ said₄ next₄ ran₄) (.nil _)))
  obtain ⟨_, _, rfl, upTo₃, all₄⟩ := steps_join three _ all
  obtain ⟨_, _, rfl, ⟨z, isZ, rfl⟩, none₄⟩ := steps_cons all₄
  obtain rfl := steps_nil none₄
  obtain ⟨_, _, rfl, upTo₂, all₃⟩ := steps_join two_ _ upTo₃
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, none₃⟩ := steps_cons all₃
  obtain rfl := steps_nil none₃
  obtain ⟨_, _, rfl, upTo₁, all₂⟩ := steps_join one _ upTo₂
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, none₂⟩ := steps_cons all₂
  obtain rfl := steps_nil none₂
  obtain ⟨dialled, _, rfl, early, all₁⟩ := steps_join dial _ upTo₁
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, none₁⟩ := steps_cons all₁
  obtain rfl := steps_nil none₁
  obtain ⟨medium, mtu⟩ := made_ethernet made (by rw [address]; rfl) long
  obtain ⟨_, known⟩ := reads keepsData_obliges made
  -- What the program knows, call by call.
  obtain ⟨callP, clockP, nowP, readP⟩ := whole_frames_go isP
  obtain ⟨callQ, clockQ, nowQ, readQ⟩ := whole_frames_go isQ
  obtain ⟨callZ, clockZ, nowZ, readZ⟩ := whole_frames_go isZ
  obtain ⟨g₃, _, _, _, before₃, rfl, now₄, held₄, does, joined⟩ := polled (t := ⟨2000#i64⟩) (answer := said₄) replay
    (by simp only [keepsData]; rw [callZ]; rfl)
  obtain ⟨g₂, r₂, _, told, _, before₂, _, rfl, _, shown₃, tells, _⟩ := Replay.last before₃
  obtain ⟨g₁, r₁, moreQ, tcpQ, before₁, rfl, now₂, held₂, _, _⟩ := polled (t := ⟨1000#i64⟩) (answer := said₂) before₂
    (by simp only [keepsData]; rw [callQ]; rfl)
  obtain ⟨g₀, _, moreP, tcpP, before₀, rfl, now₁, held₁, _, _⟩ := polled (t := ⟨0#i64⟩) (answer := said₁) before₁
    (by simp only [keepsData]; rw [callP]; rfl)
  obtain ⟨outward, d, k⟩ := known early before₀
  have flows : d.toFlow = flow := by
    rw [show d.toFlow = ⟨d.source, d.port, d.remote⟩ from rfl, k.asked here rfl, k.port (by decide), k.remote]
  have now₁ : p.now = 0 := by rw [show p.now = _ from now₁, k.fresh.now]; rfl
  have now₂ : q.now = 1000 := by rw [show q.now = max p.now _ from now₂, now₁]; rfl
  rw [ite_eq_right (by rw [← nowP, now₁]; rintro ⟨_, no⟩; revert no; decide)] at readP
  rw [ite_eq_left ⟨by rw [readP.2, dev], by rw [← nowQ, now₂]⟩] at readQ
  have quietA : a.read = [] := by obtain ⟨_, _, _, device⟩ := isA.device; exact device.1
  have quietWA : a.wrote = [] := by obtain ⟨_, _, _, device⟩ := isA.device; exact device.2.2
  have quietZ : z.read = [] := by
    rw [ite_eq_right (by rintro ⟨no, _⟩; exact Bool.false_ne_true (readQ.2.symm.trans no))] at readZ
    exact readZ.1
  have callA : (keepsData a).call = .tcpSend h hello.val (.Ok (Slice.from hello.val hello_fits).len) :=
    (congrArg (tookEverything ∘ obliging) isA.said).trans (by
      show tookEverything (.tcpSend h hello.val sent) = _
      simp only [tookEverything, hello_fits, ↓reduceDIte])
  have outward : ∀ step ∈ dialled ++ [keepsData p] ++ [keepsData q] ++ [keepsData a] ++ [keepsData z], Outward s.medium step := by
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨⟨⟨⟨outward, .quiet (call := .poll ⟨0#i64⟩ said₁) (by simp only [keepsData]; rw [callP]; rfl) readP.1⟩, ?_⟩,
      .quiet callA quietA⟩, .quiet (call := .poll ⟨2000#i64⟩ said₄) (by simp only [keepsData]; rw [callZ]; rfl) quietZ⟩
    refine ⟨by simp only [keepsData]; rw [callQ]; trivial, fun frame inside => ?_⟩
    rw [show (keepsData q).read = [answerFrame] from readQ.1, List.mem_singleton] at inside
    rw [inside, medium]
    simp [answerFrame, typeIs, packetIn, linkHeader, accepts, fromPeer, ipHead, bothEnds, two, octet, word]
  have tcp := tells.1.1
  rw [callA] at tcp
  obtain ⟨_, _, rfl, _, _⟩ := tcp
  have addrs₁ : heldBy p.addressing false = [(3221225985, 24)] := held₁.trans k.fresh.addrs
  have addrs₂ : heldBy q.addressing false = [(3221225985, 24)] := held₂.trans addrs₁
  have wroteP : (keepsData p).wrote = [dialFrame] := by simp only [keepsData]; rw [callP]; rfl
  have wroteQ : (keepsData q).wrote = [] := by simp only [keepsData]; rw [callQ]; rfl
  have wroteA : (keepsData a).wrote = [] := by simp only [keepsData]; rw [isA.said]; exact quietWA
  have wroteZ : (keepsData z).wrote = [] := by simp only [keepsData]; rw [callZ]; rfl
  have wentP : g₀.sent ++ (keepsData p).wrote.map (p.now, ·) = [(0, dialFrame)] := by
    rw [k.fresh.sent, wroteP, now₁]; rfl
  -- The answer came in the second poll.
  have came : AnswerCame s (g₀.after o s (keepsData p) r₁ moreP tcpP) (keepsData q) d := by
    have away : ¬ HoldsNow q.addressing d.remote.address := by
      rintro ⟨x, mem, eq⟩
      rw [k.remote, show isV6 there.address = false from rfl, addrs₂, List.mem_singleton] at mem
      rw [mem, k.remote, value_there] at eq
      revert eq; decide
    refine ⟨⟨_, by rw [k.source4]; exact addrs₂ ▸ List.mem_singleton.mpr rfl, k.source.symm⟩, ⟨(3221225985, 24), ?_, ?_⟩, away, ?_, ?_, ?_, ?_,
      (0, dialFrame), ?_, 100, 5000, answerFrame, ?_, readQ.1, ?_, ?_, ?_, ?_⟩
    · rw [k.remote, show isV6 there.address = false from rfl]; exact addrs₂ ▸ List.mem_singleton.mpr rfl
    · rw [k.remote, show isV6 there.address = false from rfl]
      unfold Shares widthOf
      rw [value_there]
      decide
    · rintro ⟨_, x, mem, _, _, last⟩
      rw [show heldBy (keepsData q).addressing false = _ from addrs₂, List.mem_singleton] at mem
      rw [mem, k.remote, value_there] at last
      revert last; decide
    · show (g₀.options d.handle).timeout = none; rw [k.handle, k.options]; rfl
    · show (g₀.options d.handle).keep_alive = none; rw [k.handle, k.options]; rfl
    · show (g₀.got ++ p.read.map _).drop d.got = []; rw [k.fresh.got, readP.1]; exact List.drop_nil
    · have moved : (g₀.after o s (keepsData p) r₁ moreP tcpP).moved = 0 := by
        simp only [Program.after, keepsData, callP, obliging, tookEverything]; exact k.moved
      rw [moved, k.sent]
      show _ ∈ g₀.sent ++ (keepsData p).wrote.map (p.now, ·)
      rw [wentP]; exact List.mem_singleton.mpr rfl
    · rw [medium, flows]; exact dialFrame_syn
    · rw [medium, answerFrame_length]; rfl
    · have limit : (g₀.after o s (keepsData p) r₁ moreP tcpP).limit = g₀.limit := by
        simp only [Program.after, keepsData, callP, obliging, tookEverything]
      rw [limit, k.limit, medium, mtu, answerFrame_length]; decide
    · intro _
      refine ⟨by decide, by decide, by decide⟩
    · rw [medium, flows, answerFrame_packet]; exact accepts_syn 100
  have window : (Program.after o s (g₀.after o s (keepsData p) r₁ moreP tcpP) (keepsData q) r₂ moreQ tcpQ).answered d.handle =
      some 8192 := by
    refine (ite_eq_left (show ∃ d' ∈ _, d'.handle = d.handle ∧ AnswerCame s _ (keepsData q) d' from
      ⟨d, k.dials ▸ List.mem_singleton.mpr rfl, rfl, came⟩)).trans ?_
    rw [show (keepsData q).read = [answerFrame] from readQ.1, medium]
    exact congrArg some answerFrame_window
  -- All goes to the other host, and what is read comes from there.
  have nothing := replay.none_sent_inside (made_plain made) outward
  obtain ⟨back, -⟩ := replay.none_went_inside (d := d) (made_plain made) outward (by rw [k.remote]; rfl)
  have few := not_full (joined ▸ nothing)
  have here_ := does.left.stream d (by exact k.dials ▸ List.mem_singleton.mpr rfl) 8192
    ((congrFun (after_answered (step := keepsData z) quietZ) d.handle).trans
      ((congrFun (after_answered (step := keepsData a) quietA) d.handle).trans window)) (by decide) (by
      show put _ h _ d.handle ≠ []
      rw [k.handle]
      simp only [put, ↓reduceIte]
      exact List.append_ne_nil_of_right_ne_nil _ (by decide)) (by
      show (List.drop d.got ((((g₀.got ++ p.read.map _) ++ q.read.map _) ++ a.read.map _) ++ z.read.map _)).length = 1
      rw [k.fresh.got, readP.1, readQ.1, quietA, quietZ, k.got]; rfl) (joined ▸ back)
  have went : ∀ x, x ∈ (((g₀.sent ++ (keepsData p).wrote.map (p.now, ·)) ++ (keepsData q).wrote.map (q.now, ·)) ++
      (keepsData a).wrote.map (a.now, ·)) ++ (keepsData z).wrote.map (z.now, ·) → x = (0, dialFrame) := by
    rw [wentP, wroteQ, wroteA, wroteZ]; intro x mem; simpa using mem
  have nowA : a.now = 1000 := by
    have clock := shown₃.clock
    unfold Clocked at clock
    rw [callA] at clock
    exact (show a.now = q.now from clock).trans now₂
  have nowZ : z.now = 2000 := by rw [show z.now = max a.now _ from now₄, nowA]; rfl
  have soon : ¬ d.now + 180000000 ≤ z.now := by rw [k.now, nowZ]; decide
  rcases here_ with ⟨_, _, _, _, ⟨data, mem, first_⟩ | inside⟩ | ⟨_, alone⟩ | ⟨long, _⟩ | why
  · rw [went data (List.mem_of_mem_drop mem), medium, flows] at first_
    exact (dialFrame_only _ _ []).1 first_
  · obtain ⟨e, among, sent⟩ := replay.tcp_sent_inside (made_plain made).off outward (carries := (CarriesFirst .Ip · _ _ _))
      (fun packet first => by
        have six := first.2.2.1
        unfold octet at six ⊢
        rw [List.getElem?_take] at six
        split at six
        · exact six
        · cases six) (joined.symm ▸ inside)
    exact nothing e among sent
  · rcases alone with ⟨hop, _, _, goes, -, -, unanswered⟩ | passed | ⟨_, set, _⟩
    · refine early_answered replay (by simp) ?_ goes ?_ ?_ (joined ▸ unanswered)
      · show msOf z.now < 1000
        rw [nowZ]
        exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
      · show decide ((RfcFormIpReading.ipAddrOf d.remote.address).length = 16) = false
        rw [k.remote]; rfl
      · show (RfcFormIpReading.ipAddrOf d.remote.address).length = 4
        rw [k.remote]; rfl
    · exact soon passed
    · cases (show g₀.timeout d.handle = none by rw [k.handle, k.timeout]).symm.trans set
  · exact soon long
  · refine no_unsent ?_ (fun hop goes => joined ▸ replay.never_spaced made.has_places (by simp)
        (changed_all (P := fun step => step.refused = []) (fun _ => rfl) all)
        (fun x mem => by rw [went x mem]; decide) (goes_to_four goes ?six ?four)) (not_or.mpr ⟨absurd rfl, few⟩)
      (held₄.trans (shown₃.settings.addresses false |>.trans ?addresses)) k.remote k.source4 k.source why
    case six =>
      show decide ((RfcFormIpReading.ipAddrOf d.remote.address).length = 16) = false
      rw [k.remote]; rfl
    case four =>
      show (RfcFormIpReading.ipAddrOf d.remote.address).length = 4
      rw [k.remote]; rfl
    case addresses => rw [callA]; exact addrs₂
    rintro hop ⟨x, mem, asks⟩
    rw [went x mem, medium] at asks
    exact (dialFrame_only 0 [] hop).2 asks

end

end StackAccept

#print axioms StackAccept.keepsData_refuted
