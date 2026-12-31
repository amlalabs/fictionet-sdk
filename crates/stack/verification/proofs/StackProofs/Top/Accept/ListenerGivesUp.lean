import StackProofs.Top.Accept.ListenerOnward
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Accept.ReadsListener

/-! # The run in which a listener gives up its sockets has the law `GivesUp`

Each turn releases or removes the socket it is at, by what `ListenerAlong.call` tells of the public call, and goes on to the one
behind it. The list is read from the program before the run (`before`), and a socket that is still there has its follower of then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss mid last : p.Sockets} {began g before : Program}
  {r more now : Records} {step : Step} {h : sockets.TcpHandle} {gently : Bool}

theorem Program.mem_withoutTcp {k : sockets.TcpHandle} : k ∈ (g.withoutTcp h).tcps ↔ k ∈ g.tcps ∧ k ≠ h := by
  simp [Program.withoutTcp]

/-- One socket is given up. -/
private theorem ListenerAlong.gives_one (along : ListenerAlong s n i began r step ss g more) {dev : p.D}
    (call : PublicCall (p.on p.driver) ⟨i, dev, ss⟩ ⟨i, dev, mid⟩)
    (is : shownBy call = .tcpRelease h (.Ok ()) ∨ shownBy call = .tcpRemove h (.Ok ())) (at_ : AtInterface i step) :
    ∃ part later, part.call = shownBy call ∧ ListenerTells s r more later part g (g.withoutTcp h) ∧
      ListenerAlong s n i began r step mid (g.withoutTcp h) (more.and later) ∧
      ListenerOnward s (r.and more) (· = h) (fun _ => False) ss mid g (g.withoutTcp h) later ∧
      ∀ nm, NoSetOn nm (userCalls later.tcpEvents) := by
  have one : ofListener (shownBy call) = true := by rcases is with is | is <;> rw [is] <;> rfl
  obtain ⟨part, later, told, shown, tells, after⟩ := along.call call one at_
  have onward := along.onward call one shown tells
  have gone := tells.tells
  rw [shown.said] at gone onward
  obtain rfl : told = g.withoutTcp h := by
    rcases is with is | is <;> rw [is] at gone
    · exact gone.2.1
    · exact gone.2.2
  refine ⟨part, later, shown.said, tells, after, onward.mono (fun k on => ?_) nofun, tells.gone_unset (h := h) (by rwa [shown.said])⟩
  rcases is with is | is <;> rw [is] at on <;> exact (Option.some.inj on).symm

/-- What stands after `give_up` ran from the socket `here` on, and what it told: the law of that run. -/
structure GivenUp (s : Settings) (n : Nat) (i : p.Iface) (began before : Program) (r now : Records) (step : Step) (gently : Bool)
    (ss last : p.Sockets) (g : Program) (more : Records) (here : Option sockets.TcpHandle) (left : Usize)
    (answer : core.result.Result Unit sockets.InvalidHandle) (told : Program) (later : Records) : Prop where
  stands : ListenerAlong s n i began r step last told (more.and later)
  onward : ListenerOnward s (r.and more) (· ∉ told.tcps) (fun _ => False) ss last g told later
  fewer : told.tcps ⊆ g.tcps
  parts : ListenerParts s r GivesPart g more told (more.and later)
  unset : ∀ nm, NoSetOn nm (userCalls later.tcpEvents)
  gives : GivesUp codeOffsets s (r.and (more.and later)) step gently now (userCalls later.tcpEvents) g
    (before.socketsFrom here left.val) told answer

/-- What the run reads of the program: `now` are the records in which a call that releases reads the state of a socket, and
`before` is the program that has the list. -/
structure ReadsList (now : Records) (before : Program) (gently : Bool) (ss : p.Sockets) (g : Program) : Prop where
  state : gently = true → ∀ h ∈ g.tcps, ∀ {row state}, StackGlue.Poll.StandsAt p.tcp ss.tcp h row state → TcpStateNow codeOffsets s now g h state
  follows : ∀ h ∈ g.tcps, h ∈ before.tcps ∧ before.follows h = g.follows h

/-- One turn: the socket `h` is given up by `c`, and `ih` has the rest. -/
private theorem ListenerAlong.gives_turn {c : ProgramCall} {left less row : Usize} {next : Option sockets.TcpHandle} {answer}
    (along : ListenerAlong s n i began r step ss g more) (at_ : AtInterface i step) (one : left.val = less.val + 1)
    (row_ : sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok row)) (tag : h.tag ≠ 0#u64)
    (follows : sockets.tcp_calls.TcpSockets.next_of p.tcp ss.tcp h = ok next) (reads : ReadsList (s := s) now before gently ss g)
    (is : c = .tcpRelease h (.Ok ()) ∨ c = .tcpRemove h (.Ok ()))
    (call : ∀ dev, ∃ call : PublicCall (p.on p.driver) ⟨i, dev, ss⟩ ⟨i, dev, mid⟩, shownBy call = c)
    (gives : h ∈ g.tcps → ∀ {r' ending calls told}, TellsTcp codeOffsets s r' step ending g (g.withoutTcp h) c →
      GivesUp codeOffsets s r' step gently now calls (g.withoutTcp h) (before.socketsFrom next less.val) told answer →
      GivesUp codeOffsets s r' step gently now (ending ++ calls) g (h :: before.socketsFrom next less.val) told answer)
    (ih : ∀ {more}, ListenerAlong s n i began r step mid (g.withoutTcp h) more → (∀ h, next = some h → h.tag ≠ 0#u64) →
      ReadsList (s := s) now before gently mid (g.withoutTcp h) →
      ∃ told later, GivenUp s n i began before r now step gently mid last (g.withoutTcp h) more next less answer told later) :
    ∃ told later, GivenUp s n i began before r now step gently ss last g more (some h) left answer told later := by
  obtain ⟨dev, _, stood⟩ := along.stands
  obtain ⟨call, shown⟩ := call dev
  obtain ⟨part, later, said, tells, along₁, onward₁, unset₁⟩ := along.gives_one call (shown ▸ is) at_
  rw [shown] at said
  have has : h ∈ g.tcps := by
    obtain ⟨_, _, -, -, held, -⟩ := stood.with_.program.tcp_row tag row_
    exact held
  obtain rfl : g.follows h = next := Library.ok_inj ((stood.with_.program.next_of tag row_).symm.trans follows)
  have stays {k} (there : k ∈ (g.withoutTcp h).tcps) : k ∈ g.tcps ∧ SocketLeft k ss mid g (g.withoutTcp h) later ∧
      (g.withoutTcp h).follows k = g.follows k :=
    have ⟨old, other⟩ := Program.mem_withoutTcp.mp there
    ⟨old, onward₁.others k old other, (onward₁.lists k old other id).1⟩
  obtain ⟨told, rest, end_, onward₂, fewer, parts, unset₂, gave⟩ := ih along₁ (fun k is => stood.with_.table.tagged.next_of (is ▸ follows))
    { state := fun yes k there row state stands => by
        obtain ⟨old, same, -⟩ := stays there
        have row_ := same.still.row_of ▸ stands.row
        have := reads.state yes k old ⟨row_, same.still.state_at row_ ▸ stands.state⟩
        rwa [TcpStateNow, ← same.named] at this
      follows := fun k there => (reads.follows k (stays there).1).imp_right (·.trans (stays there).2.2.symm) }
  have told_ := along₁.told_later tells onward₂ end_ (fun k at_ there => by
      rcases is with is | is <;> rw [said, is] at at_ <;> cases at_ <;> exact absurd rfl (Program.mem_withoutTcp.mp there).2)
    (by rcases is with is | is <;> rw [said, is] <;> nofun) (by rcases is with is | is <;> rw [said, is] <;> nofun)
  rw [Records.and_and] at end_ told_ parts
  rw [Records.and_and] at gave
  obtain ⟨_, events⟩ := onward₂.events
  have all : userCalls (later.and rest).tcpEvents = userCalls later.tcpEvents ++ userCalls rest.tcpEvents := by
    rw [show (later.and rest).tcpEvents = later.tcpEvents ++ rest.tcpEvents from rfl, events, userCalls_append_tcpHostEvents]
  refine ⟨told, later.and rest, end_, ?_, fun k there => (stays (fewer there)).1,
    (ListenerParts.one tells ⟨h, said ▸ is⟩).trans parts,
    fun nm c member => (List.mem_append.mp (all ▸ member)).elim (unset₁ nm c) (unset₂ nm c), ?_⟩
  · refine (onward₁.trans (Records.and_and ▸ onward₂)).mono (fun k => ?_) (fun _ => Or.rec nofun nofun)
    rintro (rfl | gone)
    · exact fun there => (Program.mem_withoutTcp.mp (fewer there)).2 rfl
    · exact gone
  · rw [all, one, Program.socketsFrom, Option.elim_some, ite_eq_left (reads.follows h has).1, (reads.follows h has).2]
    rw [said] at told_
    exact gives has (by rcases is with rfl | rfl <;> exact told_) gave

/-- **The law of `give_up`.** -/
theorem ListenerAlong.gives_up {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (along : ListenerAlong s n i began r step ss g more) (run : GiveUpRun p.tcp gently ss here left answer last)
    (at_ : AtInterface i step) (minted : ∀ h, here = some h → h.tag ≠ 0#u64) (reads : ReadsList (s := s) now before gently ss g) :
    ∃ told later, GivenUp s n i began before r now step gently ss last g more here left answer told later := by
  induction run generalizing g more with
  | @end_ _ here left over =>
    refine ⟨g, {}, by rwa [Records.and_nothing], .refl, fun _ => id, by rw [Records.and_nothing]; exact .start, NoSetOn.nothing, ?_⟩
    rw [show before.socketsFrom here left.val = [] by rcases over with rfl | rfl <;> [rfl; cases left.val <;> rfl]]
    exact .all
  | @stale _ h left some_ row =>
    refine ⟨g, {}, by rwa [Records.and_nothing], .refl, fun _ => id, by rw [Records.and_nothing]; exact .start, NoSetOn.nothing, ?_⟩
    obtain ⟨less, one⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    obtain ⟨_, _, stood⟩ := along.stands
    rw [one]
    exact .unknown fun held => stood.with_.program.tcp_not_refused held row
  | release one gentle stands follows run _ ih =>
    have tag := minted _ rfl
    exact along.gives_turn at_ one stands.row tag follows reads (.inl rfl)
      (fun dev => ⟨.releaseTcp _ tag _ _ (release_tcp_of_row stands.row run), rfl⟩)
      (fun has _ _ _ _ => .release ⟨gentle, reads.state gentle _ has stands⟩) ih
  | remove one row other follows run _ ih =>
    have tag := minted _ rfl
    refine along.gives_turn at_ one row tag follows reads (.inr rfl)
      (fun dev => ⟨.removeTcp _ tag _ _ (remove_tcp_of_row row run), rfl⟩) (fun has _ _ _ _ => .remove ?_) ih
    cases gentle : gently with
    | false => exact .inl rfl
    | true =>
      obtain ⟨state, is, not⟩ := other gentle
      exact .inr ⟨state, reads.state gentle _ has ⟨row, is⟩, not⟩

end StackAccept
