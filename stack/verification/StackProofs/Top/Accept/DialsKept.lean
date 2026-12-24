import StackProofs.Acceptance.Tells

/-! # The dials of the ledger, tied to the records and to the frames

`ProgramOf` leaves out what the program knows of the connections it dialled and of the frames that passed.
`DialsKept o s g r` is that tie, for the ledger `g` and the records `r` alone:

* each dial is the connection its handle has, no two have one handle, and TCP's record has the active
  OPEN that gave it, from the dial's own source and port to its remote (`DialKept.opened`);
* the lengths a dial copied are no more than those of the lists now (`sent`, `got`, `link`);
* a window the ledger has as the answer to a dial (`Program.answered`) came with a frame that answers a
  SYN of that dial, and that SYN is among the frames that went out after the dial (`DialKept.answered`).

`DialsKept.step`: every call keeps it, from what the call told (`Tells`) alone. `DialsKept.start` is the
start. That a SYN of TCP's record is a frame is not said here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The first frame that came since the dial `d` answers a SYN of `d` that went out after it, and has the window `window`. -/
def AnswerHeld (medium : fictionet_layer_link.Medium) (g : Program) (d : Dial) (window : Nat) : Prop :=
  ∃ syn ∈ g.sent.drop d.sent, ∃ seq theirs came rest, CarriesSyn medium syn.2 d.toFlow seq ∧
    g.got.drop d.got = came :: rest ∧ AnswersSyn d.toFlow seq theirs ((packetIn medium came.2).take 40) ∧
    window = word (segmentIn false (packetIn medium came.2)) 14

/-- What the ledger and the records hold of one dial. -/
structure DialKept (medium : fictionet_layer_link.Medium) (g : Program) (r : Records) (d : Dial) : Prop where
  nm : g.nm d.handle = some d.nm
  sent : d.sent ≤ g.sent.length
  got : d.got ≤ g.got.length
  link : d.link ≤ r.linkLog.length
  opened : ∃ row, .opened (.OpenActive row d.source d.port d.remote.address d.remote.port) d.nm ∈ userCalls r.tcpEvents
  answered : ∀ window, g.answered d.handle = some window → AnswerHeld medium g d window

/-- The dials of the ledger, each with its connection on record. -/
structure DialsKept (s : Settings) (g : Program) (r : Records) : Prop where
  each : ∀ d ∈ g.dials, DialKept s.medium g r d
  once : (g.dials.map (·.handle)).Nodup

/-- At the start there is no dial. -/
theorem DialsKept.start (s : Settings) : DialsKept s { limit := s.receiveLimit, now := s.started } {} :=
  ⟨fun _ dialled => (List.not_mem_nil dialled).elim, List.nodup_nil⟩

/-! ## The records go on -/

/-- A call of the user on record stays there. -/
theorem userCalls_mono {call : fictionet_interface_streams.tcp.TcpHostCall} {nm : TcpName}
    (more : List TcpLayerTopJoin.LayerEvSettle) : ∀ (events : List TcpLayerTopJoin.LayerEvSettle),
      .opened call nm ∈ userCalls events → .opened call nm ∈ userCalls (events ++ more) := by
  intro events
  fun_induction userCalls events with
  | case1 call' data answer out rest ih =>
    intro here
    simp only [List.cons_append, userCalls, List.mem_cons] at here ⊢
    exact here.imp_right ih
  | case2 call' data rest other ih =>
    intro here
    rcases List.mem_cons.mp here with bad | here
    · cases bad
    · cases rest with
      | nil => cases here
      | cons e rest =>
        have go := ih here
        rw [List.cons_append, List.cons_append, userCalls]
        · exact List.mem_cons_of_mem _ (by simpa using go)
        · intro answer out rest' same
          simp only [List.cons.injEq] at same
          exact other answer out rest (by rw [same.1])
  | case3 e rest none_ other ih =>
    intro here
    have go := ih here
    rw [List.cons_append, userCalls.eq_def]
    split
    · rename_i same
      exact (other _ _ (List.cons.inj same).1).elim
    · rename_i same
      exact (other _ _ (List.cons.inj same).1).elim
    · rename_i same
      exact (List.cons.inj same).2 ▸ go
    · rename_i same; cases same
  | case4 => intro here; cases here

/-- One event more before a list of events takes no call of the user from it. -/
theorem userCalls_cons {x : UserCall} (e : TcpLayerTopJoin.LayerEvSettle) {l : List TcpLayerTopJoin.LayerEvSettle}
    (here : x ∈ userCalls l) : x ∈ userCalls (e :: l) := by
  rw [userCalls.eq_def]
  split
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    simp only [userCalls] at here
    exact List.mem_cons_of_mem _ here
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact List.mem_cons_of_mem _ here
  · rename_i same
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact here
  · rename_i same; cases same

/-- An OPEN that came on record in a call is on the whole record. -/
theorem userCalls_of_more {x : UserCall} {more : List TcpLayerTopJoin.LayerEvSettle} (here : x ∈ userCalls more)
    (events : List TcpLayerTopJoin.LayerEvSettle) : x ∈ userCalls (events ++ more) := by
  induction events with
  | nil => exact here
  | cons e _ ih => exact userCalls_cons e ih

theorem DialsKept.and {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r) (more : Records) :
    DialsKept s g (r.and more) where
  each d dialled :=
    have old := kept.each d dialled
    { old with
      link := by
        have := old.link
        simp only [Records.and, List.length_append]; omega
      opened := old.opened.imp fun _ => userCalls_mono more.tcpEvents r.tcpEvents }
  once := kept.once

/-! ## What the call told -/

/-- **The frame.** A ledger with some of the dials, each with the same connection, and the same frames. The
answer to a dial may be forgotten. -/
theorem DialsKept.frame {s : Settings} {g g' : Program} {r : Records} (kept : DialsKept s g r)
    (dials : List.Sublist g'.dials g.dials) (nm : ∀ d ∈ g'.dials, g'.nm d.handle = g.nm d.handle)
    (answered : ∀ d ∈ g'.dials, g'.answered d.handle = none ∨ g'.answered d.handle = g.answered d.handle)
    (sent : g'.sent = g.sent) (got : g'.got = g.got) : DialsKept s g' r where
  each d dialled :=
    have old := kept.each d (dials.subset dialled)
    { nm := (nm d dialled).trans old.nm
      sent := sent ▸ old.sent
      got := got ▸ old.got
      link := old.link
      opened := old.opened
      answered := fun window has => by
        rcases answered d dialled with none_ | same
        · rw [none_] at has; cases has
        · have := old.answered window (same ▸ has)
          unfold AnswerHeld at this ⊢
          rwa [sent, got] }
  once := (dials.map _).nodup kept.once

/-- A dial left after the connection of `h` went from the ledger is on another handle. -/
theorem DialsKept.other {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r) {h : sockets.TcpHandle}
    {d : Dial} (dialled : d ∈ g.dials) (left : g.nm h ≠ some d.nm) : d.handle ≠ h := by
  rintro rfl
  exact left (kept.each d dialled).nm

theorem DialsKept.opened {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r) (h : sockets.TcpHandle)
    (nm : TcpName) (listens : Option sockets.ListenEndpoint) : DialsKept s (g.opened h nm listens) r := by
  have other : ∀ d ∈ (g.opened h nm listens).dials, d.handle ≠ h := fun d here => by
    simp only [Program.opened, List.mem_filter, decide_eq_true_eq] at here
    exact kept.other here.1 here.2
  exact kept.frame List.filter_sublist (fun d here => by simp [Program.opened, put, other d here])
    (fun d here => .inr (by simp [Program.opened, put, other d here])) rfl rfl

theorem DialsKept.withoutTcp {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r)
    (h : sockets.TcpHandle) : DialsKept s (g.withoutTcp h) r := by
  have other : ∀ d ∈ (g.withoutTcp h).dials, d.handle ≠ h := fun d here => by
    simp only [Program.withoutTcp, List.mem_filter, decide_eq_true_eq] at here
    exact kept.other here.1 here.2
  exact kept.frame List.filter_sublist (fun d here => by simp [Program.withoutTcp, put, other d here])
    (fun d here => .inr (by simp [Program.withoutTcp, put, other d here])) rfl rfl

theorem DialsKept.ending {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r)
    (h : sockets.TcpHandle) (how : Option Ending) : DialsKept s (g.ending h how) r :=
  kept.frame List.filter_sublist (fun _ _ => rfl) (fun _ _ => .inr rfl) rfl rfl

/-- A ledger that differs in other things alone. -/
theorem DialsKept.same {s : Settings} {g g' : Program} {r : Records} (kept : DialsKept s g r)
    (same : (g'.dials, g'.nm, g'.answered, g'.sent, g'.got) = (g.dials, g.nm, g.answered, g.sent, g.got)) :
    DialsKept s g' r := by
  simp only [Prod.mk.injEq] at same
  obtain ⟨dials, nm, answered, sent, got⟩ := same
  exact kept.frame (dials ▸ List.Sublist.refl _) (fun _ _ => by rw [nm]) (fun _ _ => .inr (by rw [answered])) sent got

/-- The dial of a `connect` that was accepted. -/
theorem DialsKept.dial {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r) (h : sockets.TcpHandle)
    (nm : TcpName) (flow : Flow) (now : Int) (opened : ∃ row, .opened (.OpenActive row flow.source flow.port
      flow.remote.address flow.remote.port) nm ∈ userCalls r.tcpEvents) :
    DialsKept s { g.opened h nm none with
      dials := (g.opened h nm none).dials ++ [⟨flow, h, nm, now, g.sent.length, g.got.length, r.linkLog.length⟩] } r := by
  have old := kept.opened h nm none
  have other : ∀ d ∈ (g.opened h nm none).dials, d.handle ≠ h := fun d here => by
    simp only [Program.opened, List.mem_filter, decide_eq_true_eq] at here
    exact kept.other here.1 here.2
  refine ⟨fun d here => ?_, ?_⟩
  · rcases List.mem_append.mp here with here | here
    · have was := old.each d here
      exact ⟨was.nm, was.sent, was.got, was.link, was.opened, was.answered⟩
    · obtain rfl := List.mem_singleton.mp here
      exact ⟨by simp [Program.opened, put], le_rfl, le_rfl, le_rfl, opened,
        fun window has => by simp [Program.opened, put] at has⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨old.once, by simp, ?_⟩
    intro a here b there
    obtain ⟨d, dialled, rfl⟩ := List.mem_map.mp here
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at there
    exact there ▸ other d dialled

theorem Relisted.dialsKept {calls : List UserCall} {g t : Program} {s : Settings} {r r' : Records}
    {row : sockets.TcpHandle} {listener : sockets.listener.Listening} (kept : DialsKept s g r')
    (a : Relisted calls g t r row listener) : DialsKept s t r' := by
  obtain ⟨_, n, -, -, rfl, -⟩ := a
  exact kept.opened row n _

theorem NextRow.dialsKept {calls : List UserCall} {g t : Program} {s : Settings} {r r' : Records}
    {listener rest : sockets.listener.Listening} (kept : DialsKept s g r') (a : NextRow calls g t s r listener rest) :
    DialsKept s t r' := by
  rcases a with ⟨-, -, rfl, -⟩ | ⟨row, -, -, -, rel⟩
  · exact kept
  · obtain ⟨_, n, -, -, rfl, -⟩ := rel
    refine DialsKept.opened ?_ row n _
    exact kept.same rfl

/-- **What a call told keeps the dials**, on the records with what came in the call. -/
theorem Tells.dialsKept {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s (r.and more) more g told step) (kept : DialsKept s g (r.and more)) :
    DialsKept s told (r.and more) := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> (try exact (ti rfl) ▸ kept)
  case tcpAdd answer =>
    rcases answer with h | e
    · obtain ⟨-, -, -, -, rfl⟩ := tt
      exact (kept.withoutTcp h).same rfl
    · exact tt.2.1 ▸ kept
  case tcpListen h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, -, -, rfl, -⟩ := tt
      exact kept.opened h n _
    · exact tt.2.2 ▸ kept
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, source, port, ⟨before, after, calls, -⟩, -, ⟨row, rfl⟩, rfl, -⟩ := tt
      exact kept.dial h n ⟨source, port, remote⟩ step.now
        ⟨row, userCalls_of_more (by rw [calls]; simp) r.tcpEvents⟩
    · exact tt.2.1 ▸ kept
  case tcpAccept listener answer rest =>
    rcases answer with (_ | h) | e
    · obtain ⟨-, -, ma⟩ := tt
      generalize listener.row = held at ma
      cases held with
      | none => exact NextRow.dialsKept kept ma
      | some h =>
        obtain ⟨-, x⟩ := ma
        rcases x with ⟨-, rfl, -⟩ | rel
        · exact kept
        · exact rel.dialsKept kept
    · exact NextRow.dialsKept kept tt.2.2.2.1
    · exact tt.2.1 ▸ kept
  case tcpClose h answer =>
    cases answer <;> obtain ⟨-, rfl, -⟩ := tt <;> exact kept.ending h _
  case tcpAbort h answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, rfl⟩ := tt
      exact kept.ending h _
    · exact tt.2.2 ▸ kept
  case tcpRelease h answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, rfl, -⟩ := tt
      exact kept.withoutTcp h
    · exact tt.2.2 ▸ kept
  case tcpRemove h answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, rfl⟩ := tt
      exact kept.withoutTcp h
    · exact tt.2.2 ▸ kept
  case tcpOptions h asked answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, rfl, -⟩ := tt
      refine kept.frame (List.Sublist.refl _) (fun _ _ => rfl) (fun d _ => ?_) rfl rfl
      by_cases same : d.handle = h <;> simp [put, same]
    · exact tt.2.1 ▸ kept
  case udpSend h data to_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · exact kept.same (by rw [tu.2.1])
    · rcases tu.2.2.1 with same | same <;> exact kept.same (by rw [same])
  case udpRoom h len to_ written =>
    rcases written with w | e
    · exact kept.same (by rw [tu.2.2.2.2])
    · rcases tu.2.2.1 with same | same <;> exact kept.same (by rw [same])
  case udpBind h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, -, port, slot, -, -, -, -, -, rfl⟩ := tu
      exact kept.same rfl
    · exact kept.same (by rw [tu.2.2.1])
  all_goals (rename_i x; cases x)
  all_goals (try (rename_i u; have hu : u = () := rfl; subst hu))
  all_goals simp only [TellsTcp, TellsUdp] at tt tu
  all_goals refine kept.same ?_
  all_goals grind [Program.withoutUdp]

/-! ## The frames of the call -/

private theorem drop_append_mem {α : Type} {l more : List α} {n : Nat} {x : α} (here : x ∈ l.drop n) :
    x ∈ (l ++ more).drop n := by
  rw [List.drop_append]
  exact List.mem_append_left _ here

/-- **`Program.after` keeps the dials.** -/
theorem DialsKept.after {s : Settings} {g : Program} {r : Records} (kept : DialsKept s g r) (o : Offsets) (step : Step)
    (r' more : Records) (tcpNow : Nat) : DialsKept s (g.after o s step r' more tcpNow) r where
  each d dialled := by
    have old := kept.each d dialled
    refine ⟨old.nm, ?_, ?_, old.link, old.opened, fun window has => ?_⟩
    · have := old.sent
      simp only [Program.after, List.length_append]; omega
    · have := old.got
      simp only [Program.after, List.length_append]; omega
    · simp only [Program.after] at has
      split at has
      · rename_i some_
        obtain ⟨d', dialled', same, came⟩ := some_
        obtain rfl : d' = d := List.inj_on_of_nodup_map kept.once dialled' dialled same
        obtain ⟨-, -, -, -, -, -, none_, syn, went, seq, theirs, frame, carries, read, -, -, -, answers⟩ := came
        rw [read] at has
        obtain rfl := Option.some.inj has
        have went : syn ∈ g.sent.drop d'.sent := by
          have le : d'.sent ≤ max d'.sent g.moved := le_max_left _ _
          rw [← Nat.add_sub_cancel' le, ← List.drop_drop] at went
          exact List.mem_of_mem_drop went
        refine ⟨syn, drop_append_mem went, seq, theirs, (step.now, frame), [], carries, ?_, answers, rfl⟩
        simp only [Program.after, read, List.map_cons, List.map_nil]
        rw [List.drop_append_of_le_length old.got, none_, List.nil_append]
      · obtain ⟨syn, went, seq, theirs, came, rest, carries, got, answers, same⟩ := old.answered window has
        refine ⟨syn, drop_append_mem went, seq, theirs, came, rest ++ step.read.map (step.now, ·), carries, ?_, answers, same⟩
        simp only [Program.after]
        rw [List.drop_append_of_le_length old.got, got, List.cons_append]
  once := kept.once

/-- **Every call keeps the dials.** -/
theorem DialsKept.step {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (kept : DialsKept s g r) (tells : Tells o s (r.and more) more g told step) (tcpNow : Nat) :
    DialsKept s (told.after o s step (r.and more) more tcpNow) (r.and more) :=
  (tells.dialsKept (kept.and more)).after o step (r.and more) more tcpNow

#print axioms DialsKept.step

end StackAccept
