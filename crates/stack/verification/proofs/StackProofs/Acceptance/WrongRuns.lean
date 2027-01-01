import StackProofs.Acceptance.NotAsked
import StackProofs.Acceptance.SentElsewhere
import StackProofs.Acceptance.WrongPeer
import StackProofs.Lemmas.SampleRoom

/-! # Reading a run of a wrong stack

A wrong stack is the one that runs, but for what it shows of a call (`changed`). In the runs here a
program adds a socket, gives the interface one address and dials on the socket; `dialled` says what the
statement then makes the program know, and `polled` what a poll adds. On bare IP, with the peer on
the interface's own network, a SYN that did not go has no excuse (`no_excuse`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- The stack that runs, with each step shown as `change` makes it. -/
def changed (change : Step → Step) (p : PublicProfile) : Shows p :=
  fun _ _ call step => ∃ real, StepOf call real ∧ step = change real

/-- What is so of each step as `change` makes it is so of each step shown. -/
theorem changed_all {change : Step → Step} {P : Step → Prop} (each : ∀ real, P (change real)) {p : PublicProfile} {a b : p.State}
    {calls : PublicTrace p a b} {steps : List Step} (shown : StepsOf (changed change p) calls steps) : ∀ step ∈ steps, P step := by
  induction shown with
  | nil => exact fun _ no => nomatch no
  | cons here _ ih =>
    obtain ⟨real, -, rfl⟩ := here
    exact List.forall_mem_cons.mpr ⟨each real, ih⟩

/-- The stack that runs, with each call shown as `say` makes it. -/
def saying (say : ProgramCall → ProgramCall) : ∀ p, Shows p := changed fun step => { step with call := say step.call }

/-- Addresses are taken and an OPEN succeeds. The stack does so in these runs; the proofs need not know. -/
def obliging : ProgramCall → ProgramCall
  | .addresses asked _ => .addresses asked true
  | .tcpConnect h remote from_ _ => .tcpConnect h remote from_ (.Ok ())
  | call => call

/-! ## Taking a sequence of steps apart -/

theorem steps_nil {p : PublicProfile} {shows : Shows p} {state : p.State} {steps : List Step}
    (shown : StepsOf shows (.nil state) steps) : steps = [] := by cases shown; rfl

/-- A trace on one type of device is a `ProgramTrace` whose every call uses `p.driver`. -/
def onOneDevice {p : PublicProfile} : {before after : p.State} → PublicTrace p before after →
    ProgramTrace p before.ifaceState before.sockets after.ifaceState after.sockets
  | _, _, .nil state => .nil state.ifaceState state.sockets
  | _, _, .cons call rest => .cons p.driver call (onOneDevice rest)

theorem onOneDevice_steps {p : PublicProfile} {shows : ∀ p, Shows p} {before after : p.State}
    (calls : PublicTrace p before after) :
    ∀ {steps : List Step}, ProgramSteps shows (onOneDevice calls) steps → StepsOf (shows p) calls steps := by
  induction calls with
  | nil state => intro steps shown; cases shown; exact .nil state
  | @cons before middle after call rest ih =>
    intro steps shown
    obtain ⟨_, _, _⟩ := before
    obtain ⟨_, _, _⟩ := after
    cases shown with
    | cons first tail => exact .cons first (ih tail)

/-- `MeetsRfc` over `ProgramTrace` gives the statement over `PublicTrace` on one type of device. -/
theorem MeetsRfc.onOne {shows : ∀ p, Shows p} (meets : MeetsRfc shows) :
    ∃ o : Offsets, ∀ (p : PublicProfile) {initial final : p.State} (start : PublicNetStart p initial)
      (calls : PublicTrace p initial final),
      ∃ s steps, MadeAsAsked o start s ∧ StepsOf (shows p) calls steps ∧ Allowed o s steps := by
  obtain ⟨o, meets⟩ := meets
  refine ⟨o, fun p _ _ start calls => ?_⟩
  obtain ⟨s, steps, asked, shown, allowed⟩ := meets p start (onOneDevice calls)
  exact ⟨s, steps, asked, onOneDevice_steps calls shown, allowed⟩

theorem steps_cons {p : PublicProfile} {shows : Shows p} {before middle after : p.State}
    {call : PublicCall p before middle} {rest : PublicTrace p middle after} {steps : List Step}
    (shown : StepsOf shows (.cons call rest) steps) :
    ∃ step more, steps = step :: more ∧ shows _ _ call step ∧ StepsOf shows rest more := by
  cases shown with
  | cons first more => exact ⟨_, _, rfl, first, more⟩

theorem steps_join {p : PublicProfile} {shows : Shows p} {a b c : p.State} (first : PublicTrace p a b)
    (next : PublicTrace p b c) : ∀ {steps : List Step}, StepsOf shows (join first next) steps →
      ∃ x y, steps = x ++ y ∧ StepsOf shows first x ∧ StepsOf shows next y := by
  induction first with
  | nil state => exact @fun steps shown => ⟨[], steps, rfl, .nil state, shown⟩
  | cons call rest ih =>
    intro steps shown
    obtain ⟨step, more, rfl, here, tail⟩ := steps_cons shown
    obtain ⟨x, y, rfl, early, last⟩ := ih next tail
    exact ⟨step :: x, y, rfl, .cons here early, last⟩

theorem replay_nil {o : Offsets} {s : Settings} {g : Program} {r : Records} (replay : Replay o s [] g r) :
    g = { limit := s.receiveLimit, now := s.started } ∧ r = {} := by
  generalize none : ([] : List Step) = steps at replay
  cases replay with
  | nil => exact ⟨rfl, rfl⟩
  | next => simp at none

/-- A call that read no frame shows no octets by itself, and brings no reset. -/
theorem after_shown {o : Offsets} {s : Settings} {g : Program} {step : Step} {r more : Records} {n : Nat}
    (quiet : step.read = []) : (g.after o s step r more n).shown = g.shown := by
  funext h
  simp only [Program.after]
  split
  · rename_i came
    obtain ⟨_, _, _, _, no, _⟩ := came
    exact absurd quiet no
  · rfl

theorem after_over {o : Offsets} {s : Settings} {g : Program} {step : Step} {r more : Records} {n : Nat}
    (quiet : step.read = []) : (g.after o s step r more n).over = g.over := by
  funext h
  simp only [Program.after]
  split
  · rename_i came
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, no, _⟩ := came
    rw [quiet] at no; cases no
  · rfl

theorem after_answered {o : Offsets} {s : Settings} {g : Program} {step : Step} {r more : Records} {n : Nat}
    (quiet : step.read = []) : (g.after o s step r more n).answered = g.answered := by
  funext h
  simp only [Program.after]
  split
  · rename_i came
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, no, _⟩ := came
    rw [quiet] at no; cases no
  · rfl

/-! ## The addresses -/

abbrev hereOctets : Std.Array U8 4#usize := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)
abbrev here : addresses.Address := .V4 hereOctets
abbrev there : addresses.Endpoint := ⟨.V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 7#u8] (by decide)), 80#u16⟩

/-- 192.0.2.1/24. -/
def hereCidrs : Slice fictionet_core.addresses.Cidr := Slice.from [⟨here, 24#u8⟩] (by scalar_tac)

theorem value_here : valueOf here = 3221225985 := by
  simp only [valueOf]; rw [CodecMeaning.u32_from_be_bytes]; decide

theorem value_there : valueOf there.address = 3221225991 := by
  simp only [valueOf]; rw [CodecMeaning.u32_from_be_bytes]; decide

theorem asked_here : askedOf hereCidrs.val false = [(3221225985, 24)] := by
  simp only [hereCidrs, Slice.from_val, askedOf]
  simp [isV6, value_here]

/-- With the one address the host takes packets from 192.0.2.7, which is a host of the network. -/
theorem takes_from_there {addressing : iface.Addressing} {d : Dial} (held : heldBy addressing false = [(3221225985, 24)])
    (remote : d.remote = there) (source4 : isV6 d.source = false) (source : valueOf d.source = 3221225985) :
    TakesFrom addressing d := by
  refine ⟨⟨_, by rw [source4, held]; exact List.mem_singleton.mpr rfl, source.symm⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, mem, eq⟩
    rw [remote, show isV6 there.address = false from rfl, held, List.mem_singleton] at mem
    rw [mem, remote, value_there] at eq
    revert eq; decide
  · rintro ⟨_, x, mem, _, _, last⟩
    rw [held, List.mem_singleton] at mem
    rw [mem, remote, value_there] at last
    revert last; decide
  · rintro ⟨-, same⟩
    rw [remote, value_there] at same
    revert same; decide

/-! ## A socket that dials -/

/-- The call took no frame and gave none. -/
def Still (step : Step) : Prop := step.read = [] ∧ step.wrote = []

/-- The program has the one address and nothing went either way. -/
structure Fresh (g : Program) : Prop where
  now : g.now = 0
  sent : g.sent = []
  got : g.got = []
  under : g.under = []
  addrs : g.addrs false = [(3221225985, 24)]

/-- A call of a socket keeps it. -/
theorem Fresh.next {o : Offsets} {s : Settings} {g told : Program} {r more : Records} {step : Step} {tcpNow : Nat}
    (fresh : Fresh g) (shown : CallShows o s g told r more step tcpNow) (still : Still step)
    (sent : told.sent = g.sent) (got : told.got = g.got) (under : told.under = g.under) (call : onInterface step.call = false) :
    Fresh (told.after o s step (r.and more) more tcpNow) where
  now := by
    have clock := shown.clock
    unfold Clocked at clock
    refine (Eq.trans clock ?_).trans fresh.now
    generalize step.call = c at call
    cases c <;> first | rfl | cases call
  sent := by show told.sent ++ step.wrote.map _ = []; rw [sent, still.2, fresh.sent]; rfl
  got := by show told.got ++ step.read.map _ = []; rw [got, still.1, fresh.got]; rfl
  under := by show told.under ++ step.read.map _ = []; rw [under, still.1, fresh.under]; rfl
  addrs := by
    show heldBy step.addressing false = _
    rw [shown.settings.addresses false]
    refine Eq.trans ?_ fresh.addrs
    generalize step.call = c at call
    cases c <;> first | rfl | cases call

/-- What the program knows of the connection `d` it dialled on `h`. -/
structure Dialled (g : Program) (h : sockets.TcpHandle) (at_ : sockets.ListenEndpoint) (d : Dial) : Prop where
  fresh : Fresh g
  has : h ∈ g.tcps
  nm : g.nm h = some d.nm
  dials : g.dials = [d]
  options : g.options h = newTcpOptions
  timeout : g.timeout h = none
  over : g.over h = none
  shown : g.shown h = []
  handle : d.handle = h
  remote : d.remote = there
  source4 : isV6 d.source = false
  source : valueOf d.source = 3221225985
  asked : ∀ a, at_.address = some a → d.source = a
  port : at_.port ≠ 0#u16 → d.port = at_.port
  now : d.now = 0
  sent : d.sent = 0
  got : d.got = 0
  limit : g.limit = 1514#usize
  moved : g.moved = 0
  /-- It has no octets for a frame of more than a few headers. -/
  short : g.udpRows = [] ∧ g.leaving = [] ∧ ∀ h, g.gave h = []

open Classical in
/-- After the socket, the address and the dial. -/
theorem dialled {o : Offsets} {s : Settings} {a b c : Step} {g : Program} {r : Records} {h : sockets.TcpHandle}
    {at_ : sockets.ListenEndpoint} (replay : Replay o s [a, b, c] g r) (zero : s.started = 0) (limit : s.receiveLimit = 1514#usize)
    {buffers : sockets.layout.TcpBuffers} (callA : a.call = .tcpAdd buffers (.Ok h)) (callB : b.call = .addresses hereCidrs.val true)
    (callC : c.call = .tcpConnect h there at_ (.Ok ())) (stillA : Still a) (stillB : Still b) (stillC : Still c)
    (named : ∀ a, at_.address = some a → a = here) : ∃ d, Dialled g h at_ d := by
  obtain ⟨g₂, r₂, more₃, told₃, n₃, before₂, -, rfl, -, shown₃, tells₃, -⟩ := Replay.last (steps := [a, b]) replay
  obtain ⟨g₁, r₁, more₂, told₂, n₂, before₁, -, rfl, -, shown₂, tells₂, -⟩ := Replay.last (steps := [a]) before₂
  obtain ⟨g₀, r₀, more₁, told₁, n₁, before₀, -, rfl, -, shown₁, tells₁, -⟩ := Replay.last (steps := []) before₁
  obtain ⟨rfl, rfl⟩ := replay_nil before₀
  have tcp₁ := tells₁.1.1
  rw [callA] at tcp₁
  obtain ⟨_, _, _, _, _, _, is₁⟩ := tcp₁
  have same₂ : told₂ = _ := tells₂.1.2.2 (by rw [callB]; rfl)
  have fresh₂ : Fresh (Program.after o s told₂ b (r₁.and more₂) more₂ n₂) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have clockA := shown₁.clock
      have clockB := shown₂.clock
      unfold Clocked at clockA clockB
      rw [callA] at clockA
      rw [callB] at clockB
      exact clockB.trans (clockA.trans zero)
    · show told₂.sent ++ b.wrote.map _ = []; rw [same₂, stillB.2]; show (told₁.sent ++ a.wrote.map _) ++ [] = []; rw [is₁, stillA.2]; rfl
    · show told₂.got ++ b.read.map _ = []; rw [same₂, stillB.1]; show (told₁.got ++ a.read.map _) ++ [] = []; rw [is₁, stillA.1]; rfl
    · show told₂.under ++ b.read.map _ = []; rw [same₂, stillB.1]; show (told₁.under ++ a.read.map _) ++ [] = []; rw [is₁, stillA.1]; rfl
    · have held := shown₂.settings.addresses false
      rw [callB] at held
      exact held.trans asked_here
  have tcp₃ := tells₃.1.1
  rw [callC] at tcp₃
  obtain ⟨has, call, nm, source, port, _, ⟨_, address, port', ports, addr, family, some_, fixed⟩, _, _, ⟨_, is⟩, is₃, _⟩ := tcp₃
  rw [ports] at is
  injection is with _ sameA sameP
  subst sameA sameP
  have fresh₃ := fresh₂.next (told := told₃) shown₃ stillC (by rw [is₃]; rfl) (by rw [is₃]; rfl) (by rw [is₃]; rfl) (by rw [callC]; rfl)
  have held : heldBy c.addressing false = [(3221225985, 24)] := fresh₃.addrs
  have v4 : isV6 address = false := family
  have value : valueOf address = 3221225985 := by
    cases which : at_.address with
    | some a =>
      rw [which] at addr
      obtain rfl : address = a := addr
      rw [named _ which]
      exact value_here
    | none =>
      rw [which] at addr
      obtain ⟨x, mem, eq⟩ : HoldsNow c.addressing address := addr
      rw [v4, held, List.mem_singleton] at mem
      rw [← eq, mem]
  have noFrame : ∀ {g : Program} {r : Records}, (¬ ∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g c r d) ∧
      ¬ ∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g c r d := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, read, _⟩
      rw [stillC.1] at read; cases read
    · rintro ⟨_, _, _, _, read, _⟩
      exact read stillC.1
  have now₂ : c.now = 0 := fresh₃.now
  refine ⟨⟨⟨address, port', there⟩, h, nm, c.now, (Program.after o s told₂ b (r₁.and more₂) more₂ n₂).sent.length,
    (Program.after o s told₂ b (r₁.and more₂) more₂ n₂).got.length, (r₂.and more₃).linkLog.length⟩, fresh₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, v4, value, ?_, fixed, now₂, ?_, ?_, ?_, ?_, ?_⟩
  · show h ∈ told₃.tcps; rw [is₃]; exact has
  · show told₃.nm h = _; rw [is₃]; simp [Program.opened, put]
  · show told₃.dials = _; rw [is₃]; simp only [Program.opened]
    show List.filter _ (told₂.dials) ++ _ = _
    rw [same₂, is₁]; rfl
  · show told₃.options h = _; rw [is₃]; show told₂.options h = _; rw [same₂, is₁]; simp [Program.after, Program.withoutTcp, put]
  · show told₃.timeout h = _; rw [is₃]; simp only [Program.opened, put]; rw [same₂, is₁]; simp [Program.after, Program.withoutTcp, put, newTcpOptions]
  · show (if _ then _ else told₃.over h) = _; rw [ite_eq_right noFrame.1, is₃]; simp [Program.opened, put]
  · show (if _ then _ else told₃.shown h) = _; rw [ite_eq_right noFrame.2, is₃]; simp [Program.opened, put]
  · intro a which
    rw [which] at addr
    exact addr
  · show (Program.after o s told₂ _ _ _ _).sent.length = 0; rw [fresh₂.sent]; rfl
  · show (Program.after o s told₂ _ _ _ _).got.length = 0; rw [fresh₂.got]; rfl
  · simp only [Program.after, callC, is₃, Program.opened, callB, same₂, is₁, Program.withoutTcp, callA]
    exact limit
  · simp only [Program.after, callC, is₃, Program.opened, callB, same₂, is₁, Program.withoutTcp, callA]
  · refine ⟨?_, ?_, fun k => ?_⟩
    · simp only [Program.after, is₃, Program.opened, same₂, is₁, Program.withoutTcp]
    · simp [Program.after, callC, is₃, Program.opened, callB, same₂, is₁, Program.withoutTcp, callA]
    · simp [Program.after, is₃, Program.opened, same₂, is₁, Program.withoutTcp, put]

/-! ## Polls -/

/-- What a poll that sends adds to what the program knows. -/
theorem polled {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {g : Program} {r : Records}
    {t : fictionet_core.Time} {answer : iface.PollResult} (replay : Replay o s (steps ++ [step]) g r)
    (call : step.call = .poll t answer) :
    ∃ g₀ r₀ more n, Replay o s steps g₀ r₀ ∧ g = g₀.after o s step r more n ∧ step.now = max g₀.now t.micros.val ∧
      heldBy step.addressing false = g₀.addrs false ∧ PollDoes o s g r₀ more step ∧ r = r₀.and more := by
  obtain ⟨g₀, r₀, more, told, n, before, is, now, -, shown, tells, does⟩ := Replay.last replay
  obtain rfl : told = g₀ := tells.1.2.2 (by rw [call]; rfl)
  refine ⟨_, r₀, more, n, before, by rw [now, is], ?_, ?_, does (by rw [call]; rfl), is⟩
  · have clock := shown.clock
    unfold Clocked at clock
    rw [call] at clock
    exact clock
  · have held := shown.settings.addresses false
    rw [call] at held
    exact held

/-- What a run on bare IP has: the medium, a plain host, and a place for a neighbour. -/
structure OnBareIp (s : Settings) : Prop where
  medium : s.medium = .Ip
  plain : PlainHost s
  places : 0 < s.neighbours

/-- On the network of the address, with no question for the next hop on the device and none that has to wait, only a
refusal explains a segment that did not go. -/
theorem no_unsent {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom : Prop}
    {addressing : iface.Addressing} {clock : Int} {d : Dial}
    (quiet : ∀ hop, ¬ ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop)
    (free : ∀ hop, GoesTo s r (msOf clock) (d.path r) hop → ¬ NoRequestYet s r (msOf clock) hop)
    (took : ¬ noRoom) (held : heldBy addressing false = [(3221225985, 24)])
    (remote : d.remote = there) (source4 : isV6 d.source = false) (source : valueOf d.source = 3221225985) :
    ¬ Unsent o s r g noRoom addressing clock d := by
  intro why
  cases why with
  | source gone => exact gone ⟨_, by rw [source4, held]; exact List.mem_singleton.mpr rfl, source.symm⟩
  | tentative v6 => have v6 := v6.1; rw [source4] at v6; cases v6
  | noRoute far =>
    refine far ⟨(3221225985, 24), ?_, fun _ => source.symm, ?_⟩
    · rw [remote, show isV6 there.address = false from rfl, held]; exact List.mem_singleton.mpr rfl
    · rw [remote, show isV6 there.address = false from rfl]
      unfold Shares widthOf
      rw [value_there]
      decide
  | asked hop _ went => exact quiet hop went
  | spaced hop goes no => exact free hop goes no
  | lost hop went => exact quiet hop went
  | refused no => exact took no

/-- On bare IP, on the network of the address, with no frame come, nothing of the other end inside the host, no refusal and less
than three minutes gone, nothing explains a missing SYN. -/
theorem no_excuse {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom : Prop}
    {addressing : iface.Addressing} {clock : Int} {d : Dial} (bare : OnBareIp s)
    (took : ¬ noRoom) (held : heldBy addressing false = [(3221225985, 24)]) (remote : d.remote = there)
    (source4 : isV6 d.source = false) (source : valueOf d.source = 3221225985) (got : g.got.length = d.got)
    (outside : ¬ WentInside s r d (ComesBack · d.toFlow)) (soon : clock < d.now + 180000000) (timeout : g.timeout d.handle = none) :
    ¬ NoSyn o s r g noRoom addressing clock d := by
  intro why
  rcases why with ⟨_, cause⟩ | ⟨long, _⟩ | ⟨_, _, ⟨no, _⟩⟩ | why
  · rcases cause with came | ⟨_, no, _⟩ | passed | ⟨_, set, _⟩
    · exact came.elim (· got) outside
    · rw [bare.medium] at no; cases no
    · omega
    · rw [timeout] at set; cases set
  · omega
  · rw [bare.medium] at no; cases no
  · refine no_unsent ?_ (fun _ _ => bare_never_spaced bare.medium (bare.plain.fits.mpr bare.medium) bare.places)
      took held remote source4 source why
    rintro _ ⟨_, _, no, _⟩; rw [bare.medium] at no; cases no

/-- The dial `d` is open and no frame came since. -/
structure Waiting (g : Program) (d : Dial) : Prop where
  dials : g.dials = [d]
  timeout : g.timeout d.handle = none
  addrs : g.addrs false = [(3221225985, 24)]
  got : g.got.length = d.got
  remote : d.remote = there
  source4 : isV6 d.source = false
  source : valueOf d.source = 3221225985

theorem Dialled.waiting {g : Program} {h : sockets.TcpHandle} {at_ : sockets.ListenEndpoint} {d : Dial}
    (k : Dialled g h at_ d) : Waiting g d :=
  ⟨k.dials, by rw [k.handle]; exact k.timeout, k.fresh.addrs, by rw [k.fresh.got, k.got]; rfl, k.remote, k.source4, k.source⟩

open Classical in
/-- **While all goes to other hosts, nothing of the dial goes inside this one**, and no poll stops for that. -/
theorem Waiting.outside {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {g : Program} {before more : Records}
    {d : Dial}
    (w : Waiting g d) (replay : Replay o s (steps ++ [step]) g (before.and more)) (plain : PlainHost s)
    (each : ∀ x ∈ steps ++ [step], Outward s.medium x) :
    ¬ InsideFull more ∧ ¬ WentInside s (before.and more) d (ComesBack · d.toFlow) ∧
      (∀ seq, ¬ SynInside s (before.and more) d seq) ∧ ∀ g : Program, synTimes s (before.and more) g d =
        ((g.sent.drop d.sent).filter fun sent => ∃ seq, CarriesSyn s.medium sent.2 d.toFlow seq).map Prod.fst :=
  ⟨not_full (replay.none_sent_inside plain each), replay.none_went_inside plain each (by rw [w.remote]; rfl)⟩

/-- It waits still after a poll that read nothing. -/
theorem Waiting.next {o : Offsets} {s : Settings} {g : Program} {d : Dial} {step : Step} {r more : Records} {n : Nat}
    (w : Waiting g d) (quiet : step.read = []) (held : heldBy step.addressing false = g.addrs false) :
    Waiting (g.after o s step r more n) d where
  dials := w.dials
  timeout := w.timeout
  addrs := held.trans w.addrs
  got := by show (g.got ++ step.read.map _).length = _; rw [quiet, List.map_nil, List.append_nil]; exact w.got
  remote := w.remote
  source4 := w.source4
  source := w.source

theorem Waiting.no_excuse {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom : Prop}
    {addressing : iface.Addressing} {clock : Int} {d : Dial} (w : Waiting g d) (bare : OnBareIp s)
    (held : heldBy addressing false = g.addrs false) (took : ¬ noRoom)
    (outside : ¬ WentInside s r d (ComesBack · d.toFlow)) (soon : clock < d.now + 180000000) :
    ¬ NoSyn o s r g noRoom addressing clock d :=
  StackAccept.no_excuse bare took (held.trans w.addrs) w.remote w.source4 w.source w.got outside soon w.timeout

/-- A made stack is plain. -/
theorem made_plain {p : PublicProfile} {state : p.State} {o : Offsets} {start : PublicNetStart p state} {s : Settings}
    (made : MadeAsAsked o start s) : PlainHost s := by
  obtain ⟨_, _, _, _, ip⟩ := made.device
  obtain ⟨_, _, link, _⟩ := made.link
  exact ⟨by rw [link]; cases s.medium <;> simp [linkSettings], by rw [ip]⟩

/-- The medium is the device's. -/
theorem made_bare {p : PublicProfile} {state : p.State} {o : Offsets} {start : PublicNetStart p state} {s : Settings}
    (made : MadeAsAsked o start s) {caps : device.DeviceCapabilities} (says_ : p.driver.capabilities start.device = ok caps)
    (bare : caps.medium = .Ip) : OnBareIp s := by
  obtain ⟨caps', run, medium, _⟩ := made.device
  obtain rfl := Result.ok_injective (says_.symm.trans run)
  exact ⟨by rw [medium, bare], made_plain made, made.has_places⟩

theorem made_mtu {answer : List U8 → List (Slice U8)} {state : (PeerNet bareIp answer).State} {o : Offsets}
    {start : PublicNetStart (PeerNet bareIp answer) state} {s : Settings} (made : MadeAsAsked o start s)
    (long : start.packetBytes = 1500#usize) (bare : s.medium = .Ip) : s.mtu.val = 1500 := by
  obtain ⟨caps, run, _, mtu, _⟩ := made.device
  obtain rfl := Result.ok_injective (show ok bareIp = ok caps from run)
  rw [mtu, bare, long]
  decide

/-! ## The run up to the dial -/

/-- The stack shows an address taken, a socket added and an OPEN that succeeded, and no frame in a call
that moved none. -/
structure Obliges (change : Step → Step) : Prop where
  addresses : ∀ {step asked answer}, step.call = .addresses asked answer → (change step).call = .addresses asked true
  add : ∀ {step buffers answer}, step.call = .tcpAdd buffers answer → (change step).call = .tcpAdd buffers answer
  connect : ∀ {step h remote from_ answer}, step.call = .tcpConnect h remote from_ answer →
    (change step).call = .tcpConnect h remote from_ (.Ok ())
  still : ∀ {step}, sends step.call = false → Still step → Still (change step)

theorem here_only : OutwardCall (.addresses hereCidrs.val true) := by
  refine ⟨by rw [asked_here]; simp, ?_⟩
  simp only [hereCidrs, Slice.from_val, askedOf]
  simp [isV6]

/-- With the device `dev`, a program adds a socket, sets the address and dials. -/
theorem dial_run_on {D : Type} (driver : device.Device D) (dev : D) (address : Option (Std.Array U8 6#usize))
    {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas}
    (makes : ∀ sources ports ipv4Ids now, ∃ fresh, iface.InterfaceOf.new
      _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem driver arenas StackEffect.sampleIp address sources ports ipv4Ids 1500#usize dev now = ok (some fresh, dev))
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) (at_ : sockets.ListenEndpoint)
    (port : at_.port ≠ 0#u16) (named : ∀ a, at_.address = some a → a = here) :
    ∃ (initial middle : (OnNet driver).State) (start : PublicNetStart _ initial) (h : sockets.TcpHandle)
      (_ : h.tag ≠ 0#u64) (dial : PublicTrace _ initial middle), middle.dev = dev ∧ start.device = dev ∧ start.address = address ∧
      start.packetBytes = 1500#usize ∧
      ∀ {change : Step → Step}, Obliges change → ∀ {o s}, MadeAsAsked o start s → s.started = 0 ∧
        ∀ {x g r}, StepsOf (changed change _) dial x → Replay o s x g r →
          (∀ step ∈ x, Outward s.medium step) ∧ ∃ d, Dialled g h at_ d := by
  obtain ⟨i, ss, old, run, _, _, _, _, began, _⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨fresh, made⟩ := makes old.linkSources old.ports old.ipv4Ids old.now
  let start := onNet old dev address made
  obtain ⟨added, ranAdd⟩ := run.adds
  let add : PublicTrace (OnNet driver) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addTcp (p := OnNet driver) _ (.Ok run.server) added ranAdd) <| .nil _
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start add (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  let addressed : PublicTrace (OnNet driver) (atNet (withReceiveLimit fresh 1514#usize) dev ss) _ :=
    .cons (.addTcp (p := OnNet driver) _ (.Ok run.server) added ranAdd) <|
    .cons (.setIpAddrs hereCidrs taken set told ranSet) <| .nil _
  obtain ⟨opened, table, context, ranDial⟩ := public_net_calls_return start addressed
    (.connect run.server run.mintedServer there at_) (fun zero => absurd zero port)
  refine ⟨_, _, start, run.server, run.mintedServer,
    .cons (.addTcp (p := OnNet driver) _ (.Ok run.server) added ranAdd) <| .cons (.setIpAddrs hereCidrs taken set told ranSet) <|
    .cons (.connect run.server run.mintedServer there at_ opened table context ranDial) <| .nil _, rfl, rfl, rfl, rfl, ?_⟩
  intro change ob o s asked
  have zero : s.started = 0 := by rw [asked.started]; show (old.now.micros.val : Int) = 0; rw [began.now]; rfl
  refine ⟨zero, ?_⟩
  intro x g r all replay
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨c, isC, rfl⟩, all₃⟩ := steps_cons all₂
  obtain rfl := steps_nil all₃
  have stillA := ob.still (congrArg sends isA.said) (by obtain ⟨_, _, _, device⟩ := isA.device; exact ⟨device.1, device.2.2⟩)
  have stillB := ob.still (congrArg sends isB.said) (by obtain ⟨_, _, _, device⟩ := isB.device; exact ⟨device.1, device.2.2⟩)
  have stillC := ob.still (congrArg sends isC.said) (by obtain ⟨_, _, _, device⟩ := isC.device; exact ⟨device.1, device.2.2⟩)
  refine ⟨?_, dialled replay zero asked.receiveLimit (ob.add isA.said) (ob.addresses isB.said) (ob.connect isC.said)
    stillA stillB stillC named⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.quiet (ob.add isA.said) stillA.1, .quiet (ob.addresses isB.said) stillB.1 here_only,
    .quiet (ob.connect isC.said) stillC.1 ⟨rfl, by rw [value_there]; decide⟩⟩

/-- The same on bare IP with the peer `dev`. -/
theorem dial_run (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)
    (answer : List U8 → List (Slice U8)) (dev : PeerState) (at_ : sockets.ListenEndpoint) (port : at_.port ≠ 0#u16)
    (named : ∀ a, at_.address = some a → a = here) :
    ∃ (initial middle : (PeerNet bareIp answer).State) (start : PublicNetStart _ initial) (h : sockets.TcpHandle)
      (_ : h.tag ≠ 0#u64) (dial : PublicTrace _ initial middle), middle.dev = dev ∧ start.packetBytes = 1500#usize ∧
      ∀ {change : Step → Step}, Obliges change → ∀ {o s}, MadeAsAsked o start s → OnBareIp s ∧ s.started = 0 ∧
        ∀ {x g r}, StepsOf (changed change _) dial x → Replay o s x g r →
          (∀ step ∈ x, Outward s.medium step) ∧ ∃ d, Dialled g h at_ d := by
  obtain ⟨initial, middle, start, h, minted, dial, at_dev, _, _, long, reads⟩ := dial_run_on (peer bareIp answer) dev none
    (fun links ports ids now => (standard_bare_ip_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer bareIp answer)
      dev false links ports ids now rfl).imp fun _ => And.left)
    sources ports ipv4Ids at_ port named
  exact ⟨initial, middle, start, h, minted, dial, at_dev, long, fun ob _ _ asked => ⟨made_bare asked rfl rfl, reads ob asked⟩⟩

/-- The peer that says nothing. -/
abbrev silent : List U8 → List (Slice U8) := fun _ => []
abbrev idle : PeerState := ⟨[], false, none⟩

abbrev fromHere : sockets.ListenEndpoint := ⟨some here, 1024#u16⟩

theorem fromHere_named : ∀ a, fromHere.address = some a → a = here := fun _ is => (Option.some.inj is).symm

/-- A poll reads what the peer sent, and refuses no length. -/
theorem peer_poll {caps : device.DeviceCapabilities} {answer : List U8 → List (Slice U8)}
    {before next : (PeerNet caps answer).State} {t : fictionet_core.Time} {said : iface.PollResult}
    {ran} {step : Step} (is : StepOf (p := PeerNet caps answer) (.poll (before := before) t said next ran) step) :
    step.call = .poll t said ∧ step.read = before.dev.queue.map (·.val) ∧ step.refused = [] ∧
      next.dev = ({ before.dev with queue := [] } : PeerState).tookAll answer step.wrote := by
  obtain ⟨_, _, _, middle, reads, sends⟩ := is.device
  obtain ⟨read, rfl⟩ := peer_read reads
  obtain ⟨refused, after⟩ := peer_wrote sends
  exact ⟨is.said, read, refused, after⟩

end

end StackAccept
