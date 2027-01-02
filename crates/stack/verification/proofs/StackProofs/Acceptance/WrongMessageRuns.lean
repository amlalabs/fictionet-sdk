import StackProofs.Acceptance.MessagesOnce
import StackProofs.Acceptance.WrongRuns
import StackProofs.Lemmas.SampleRoom

/-! # A run in which packets come that IP answers itself

On bare IP with the address 192.0.2.1 a program with no socket polls at 0, when nothing came, and at one millisecond,
when other packets have. `messages_run` says what `MessagesAnswered` then asks of the frames that go out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-! ## A device whose frames come at one millisecond -/

/-- From one millisecond on it gives the frames it has, and takes none longer than `most` octets. Before, it takes
every frame. -/
def later (most : Nat) : device.Device (List (Slice U8)) where
  capabilities := fun _ => ok bareIp
  receive := fun queue now => ok (if 1000 ≤ now.micros.val then queue.head? else none, queue)
  release := fun queue => ok queue.tail
  transmit := fun queue now len => ok (if 1000 ≤ now.micros.val ∧ most < len.val then none else some (blank len), fun _ => queue)
  send := fun queue => ok queue

variable {most : Nat}

theorem later_receives : DeviceReceives (later most) (fun _ => True) List.length where
  receive := by
    intro queue _ _
    refine ⟨_, _, rfl, fun _ => trivial, fun some_ => ⟨_, rfl, trivial, ?_⟩⟩
    cases queue with
    | nil => simp at some_
    | cons _ rest => simp

theorem later_sends (longest : Nat) : DeviceSends (later most) (fun _ => True) longest where
  transmit := fun _ _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩⟩

theorem later_read {now : fictionet_core.Time} {dev after : List (Slice U8)} {read : List (List U8)}
    (run : Receives (later most) now dev read after) :
    if 1000 ≤ now.micros.val then read = dev.map (·.val) else read = [] ∧ after = dev := by
  induction run with
  | none asked =>
    obtain ⟨none_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    split at none_
    · rename_i due
      rw [ite_eq_left due, List.head?_eq_none_iff.mp none_]; rfl
    · rename_i early
      rw [ite_eq_right early]; exact ⟨rfl, rfl⟩
  | frame asked released _ ih =>
    obtain ⟨some_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Result.ok_injective released
    split at some_
    · rename_i due
      obtain ⟨rest, queue⟩ := List.head?_eq_some_iff.mp some_
      rw [ite_eq_left due] at ih ⊢
      rw [ih, queue]; rfl
    · cases some_

theorem later_wrote {now : fictionet_core.Time} {dev after : List (Slice U8)} {refused : List Nat} {wrote : List (List U8)}
    (run : Sends (later most) now dev refused wrote after) :
    (∀ len ∈ refused, 1000 ≤ now.micros.val ∧ most < len) ∧ after = dev := by
  induction run with
  | nothing => exact ⟨fun _ no => absurd no List.not_mem_nil, rfl⟩
  | refused asked less _ ih =>
    obtain ⟨lent, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    refine ⟨List.forall_mem_cons.mpr ⟨?_, ih.1⟩, ih.2⟩
    split at lent
    · assumption
    · have short := less _ lent.symm
      rw [blank_len] at short
      exact absurd short (by scalar_tac)
  | sent asked _ _ _ gave _ ih =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Result.ok_injective gave
    exact ih

/-! ## The run -/

theorem Replies.mono {refused most : Nat → Prop} (le : ∀ len, refused len → most len) {behind : Bool}
    {asked sent : List (List U8)} (replies : Replies refused behind asked sent) : Replies most behind asked sent := by
  induction replies with
  | none => exact .none
  | reply answers _ ih => exact .reply answers ih
  | kept why _ ih => exact .kept (why.imp_right fun ⟨f, right, no⟩ => ⟨f, right, le _ no⟩) ih

/-- When the device takes every length that an answer may have, each packet is answered. -/
theorem Replies.each {refused : Nat → Prop} {asked sent : List (List U8)} (replies : Replies refused false asked sent)
    (takes : ∀ p ∈ asked, ∀ f, Answers4 p f → ¬ refused f.length) : List.Forall₂ Answers4 asked sent := by
  generalize start : false = behind at replies
  induction replies with
  | none => exact .nil
  | reply answers _ ih => exact .cons answers (ih (List.forall_mem_cons.mp takes).2 start)
  | kept why _ _ =>
    subst start
    obtain ⟨f, right, no⟩ := why.resolve_left Bool.false_ne_true
    exact absurd no ((List.forall_mem_cons.mp takes).1 f right)

/-- The answer to a packet from a neighbour to the one address of the interface goes straight to the neighbour. -/
theorem PlainPacket.straight {c : Nat × Nat} {most : Nat} {p : List U8} (plain : PlainPacket [c] most p) :
    Straight [c] (long p 16) (long p 12) := by
  obtain ⟨-, -, -, -, -, -, -, -, ours, -, -, -, -, -, ⟨b, mem, shares⟩, -⟩ := plain
  obtain rfl := List.mem_singleton.mp mem
  exact .inr (.inr ⟨b, mem, (List.mem_singleton.mp ours).symm, shares⟩)

/-- The stack that runs, with `frames` of what it read for what goes out. -/
def reframed (frames : List (List U8) → List (List U8)) (step : Step) : Step :=
  { step with call := obliging step.call, wrote := frames step.read }

open Classical in
/-- A program with no socket sets the address and polls twice; `asks` come in the second poll, in which the device
takes no frame of more than `most` octets. What the stack sends in it answers them. -/
theorem messages_run (most : Nat) {frames : List (List U8) → List (List U8)} (none_ : frames [] = [])
    (meets : MeetsRfc (changed (reframed frames))) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)
    (asks : List (Slice U8)) (few : asks.length ≤ 4) (plain : ∀ p ∈ asks, PlainEcho [(3221225985, 24)] 1500 p.val ∨
      (∀ g : Program, g.udps = [] → NoReceiver g [(3221225985, 24)] 1500 p.val) ∨ NoProtocol [(3221225985, 24)] 1500 p.val) :
    Replies (most < ·) false (asks.map (·.val)) ((frames (asks.map (·.val))).filter isIcmp4) := by
  obtain ⟨i, ss, old, _, _, _, _, _, began, _⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨fresh, made, _⟩ := standard_bare_ip_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (later most) asks false old.linkSources old.ports old.ipv4Ids old.now rfl
  let start := onNet old asks none made
  have returns {final : (OnNet (later most)).State} (calls : PublicTrace _ _ final) (t : fictionet_core.Time) :
      (PublicAsk.poll t : PublicAsk (OnNet (later most))).Returns final :=
    public_net_calls_return start calls _ ⟨addressesSet_owned _ _ .Off, _, _, later_receives, later_sends _, trivial⟩
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start (.nil _) (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  obtain ⟨said₁, next₁, ran₁⟩ := returns (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.nil _)) ⟨0#u64⟩
  obtain ⟨said₂, next₂, ran₂⟩ :=
    returns (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.nil _))) ⟨1000#u64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start
    (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁)
      (.cons (.poll ⟨1000#u64⟩ said₂ next₂ ran₂) (.nil _))))
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨c, isC, rfl⟩, all₃⟩ := steps_cons all₂
  obtain rfl := steps_nil all₃
  have bare : s.medium = .Ip := (made_bare asked rfl rfl).medium
  have mtu : s.mtu.val = 1500 := by
    obtain ⟨caps, run, _, mtu, _⟩ := asked.device
    obtain rfl := Result.ok_injective (show ok bareIp = ok caps from run)
    rw [mtu, bare, show start.packetBytes = 1500#usize from rfl]
    decide
  have zero : s.started = 0 := by rw [asked.started]; show (old.now.micros.val : Int) = 0; rw [began.now]; rfl
  have callA : (reframed frames a).call = .addresses hereCidrs.val true := by simp only [reframed]; rw [isA.said]; rfl
  have callB : (reframed frames b).call = .poll ⟨0#u64⟩ said₁ := by simp only [reframed]; rw [isB.said]; rfl
  have callC : (reframed frames c).call = .poll ⟨1000#u64⟩ said₂ := by simp only [reframed]; rw [isC.said]; rfl
  obtain ⟨g₂, r₂, more₃, told₃, n₃, before₂, -, -, -, shown₃, -, -⟩ :=
    Replay.last (steps := [reframed frames a, reframed frames b]) replay
  obtain ⟨g₁, r₁, more₂, told₂, n₂, before₁, joined₂, rfl, -, shown₂, tells₂, -⟩ := Replay.last (steps := [reframed frames a])
      before₂
  obtain ⟨g₀, r₀, more₁, told₁, n₁, before₀, -, rfl, -, shown₁, tells₁, -⟩ := Replay.last (steps := []) before₁
  obtain ⟨rfl, rfl⟩ := replay_nil before₀
  obtain rfl := tells₁.1.2.2 (by rw [callA]; rfl)
  obtain rfl := tells₂.1.2.2 (by rw [callB]; rfl)
  have nowA : a.now = 0 := by
    have clock := shown₁.clock
    unfold Clocked at clock
    rw [callA] at clock
    exact clock.trans zero
  have nowB : b.now = 0 := by
    have clock := shown₂.clock
    unfold Clocked at clock
    rw [callB] at clock
    exact clock.trans (by show max a.now 0 = 0; rw [nowA]; rfl)
  have nowC : c.now = 1000 := by
    have clock := shown₃.clock
    unfold Clocked at clock
    rw [callC] at clock
    exact clock.trans (by show max b.now 1000 = 1000; rw [nowB]; rfl)
  obtain ⟨_, _, _, deviceA⟩ := isA.device
  obtain ⟨clockB, _, timeB, middleB, readsB, sendsB⟩ := isB.device
  obtain ⟨clockC, _, timeC, middleC, readsC, sendsC⟩ := isC.device
  have readB := later_read readsB
  rw [ite_eq_right (by omega)] at readB
  obtain ⟨readB, kept⟩ := readB
  obtain ⟨longB, atB⟩ := later_wrote sendsB
  have refusedB : b.refused = [] := List.eq_nil_iff_forall_not_mem.mpr fun len no => by
    have := (longB len no).1
    omega
  have readC := later_read readsC
  rw [ite_eq_left (by omega), show next₁.dev = asks from atB.trans kept] at readC
  obtain ⟨refusedC, _⟩ := later_wrote sendsC
  have held : ∀ v6, heldBy (reframed frames c).addressing v6 = askedOf hereCidrs.val v6 := fun v6 => by
    have h₁ := shown₁.settings.addresses v6
    have h₂ := shown₂.settings.addresses v6
    have h₃ := shown₃.settings.addresses v6
    rw [callA] at h₁
    rw [callB] at h₂
    rw [callC] at h₃
    exact h₃.trans (h₂.trans h₁)
  have six : askedOf hereCidrs.val true = [] := by simp [hereCidrs, askedOf, isV6]
  have quiet : frames b.read = [] := by rw [readB]; exact none_
  have few₂ : ¬ InsideFull more₂ := not_full (joined₂ ▸ before₂.none_sent_inside (made_plain asked) (List.forall_mem_cons.mpr
    ⟨.quiet callA deviceA.1 ⟨by simp [asked_here], six⟩, List.forall_mem_singleton.mpr (.quiet callB readB)⟩))
  have clause := (shown₃.messages (by rw [callC]; rfl)).once (.inr ⟨by simp only [Program.after], by simp only [Program.after]⟩)
    (by simp only [Program.after, callB]; simp [reframed, readB, none_, refusedB, few₂]) bare
    (by simp only [Program.after, callA, callB]; rfl)
    (by
      have h₁ := shown₁.settings.addresses true
      have h₂ := shown₂.settings.addresses true
      rw [callA] at h₁
      rw [callB] at h₂
      exact (h₂.trans h₁).trans six)
    (by
      show ∀ f ∈ ([] ++ a.read.map _) ++ b.read.map _, _
      rw [deviceA.1, readB]
      exact fun _ no => absurd no List.not_mem_nil)
    (by show c.read.length ≤ 4; rw [readC, List.length_map]; exact few)
    (by
      intro p mem
      have mem : p ∈ c.read := mem
      rw [readC] at mem
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rw [held false, asked_here, mtu]
      have limit : (Program.after o s (Program.after o s { limit := s.receiveLimit, now := s.started } (reframed frames a)
          (Records.and {} more₁) more₁ n₁) (reframed frames b) (r₁.and more₂) more₂ n₂).limit.val = 1514 := by
        simp only [Program.after, callA, callB]
        rw [asked.receiveLimit]
        rfl
      rw [limit]
      refine (plain x inside).imp_right fun other => ⟨other.imp_left fun no => no _ ?_, ?_⟩
      · show (List.filter _ ((([] ++ a.read.map _) ++ b.read.map _).map Prod.snd ++ c.read)).length ≤ 10
        refine (List.length_filter_le _ _).trans ?_
        rw [deviceA.1, readB, readC]
        show (asks.map _).length ≤ 10
        rw [List.length_map]
        omega
      · rfl)
  rw [List.filter_eq_self.mpr fun p mem => decide_eq_true (by
    have mem : p ∈ c.read := mem
    rw [readC] at mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    rw [held false, asked_here]
    rcases plain x inside with echo | no | no
    · exact .inl echo.1.straight
    · exact .inl (no { limit := s.receiveLimit, now := s.started } rfl).1.straight
    · exact .inl no.1.straight)] at clause
  obtain ⟨among, all, some_, clause⟩ := clause
  obtain rfl := all.antisymm (some_.trans List.filter_sublist)
  have answers := clause.mono fun len no => (refusedC len no).2
  have answers : Replies (most < ·) false c.read ((frames c.read).filter isIcmp4) := answers
  rw [readC] at answers
  exact answers

/-- It sends `wrong` in a poll that read something, and nothing in another. -/
def answersWith (wrong : List (List U8)) : Step → Step := reframed fun read => if read = [] then [] else wrong

instance (held : List (Nat × Nat)) (a : Nat) : Decidable (Neighbour held a) := by
  unfold Neighbour Shares; infer_instance

instance (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Decidable (PlainPacket held most p) := by
  unfold PlainPacket; infer_instance

instance (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Decidable (PlainEcho held most p) := by
  unfold PlainEcho; infer_instance

instance (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Decidable (NoProtocol held most p) := by
  unfold NoProtocol; infer_instance

instance (p f : List U8) : Decidable (Answers4 p f) := by
  unfold Answers4 AnswersEcho Unreachable4 Returns4; infer_instance

end

end StackAccept
