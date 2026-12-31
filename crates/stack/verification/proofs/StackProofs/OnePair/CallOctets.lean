import StackProofs.Acceptance.OnePair
import StackProofs.Top.Accept.SentOn
import TcpLayer.Top.Calls.CallOctets
import TcpLayer.Top.Calls.OnlyCalls

/-! # What one call says of the octets, and what TCP's record has of it

`TellsSockets.moved`: a call that wrote octets has SENDs of them on record and nothing else, on the name of its socket; one that took octets has
RECEIVEs of them; and any other call has neither a SEND nor a RECEIVE. `calls_octets` reads the same octets in the calls that crossed
TCP, each with its answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.HostCalls (tcpNameId tcpNameId_inj tcpOcts)
open TcpTop (CallsAnswered callsIn sentBy octetsTaken)

set_option autoImplicit false

namespace StackAccept.OnePair

/-- What TCP has on record after a replay is as its rules allow. -/
theorem kept_of_replay {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}
    (replay : Replay o s steps g r) :
    Machines.Calls.Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents := by
  cases replay with
  | nil =>
    exact ⟨⟨⟨TcpProtoSpec.HostCalls.form_allowed_nil, ⟨_, .empty⟩, fun _ _ _ named => nomatch named⟩, trivial⟩, rfl, rfl, .nil,
        .nil⟩
  | next _ _ _ _ _ hold => exact hold.crossed.tcp

/-- The octets are the ones that the program saw, as far as it saw them. -/
def Saw (seen : List (Option U8)) (octets : List U8) : Prop := List.Forall₂ (fun a b => ∀ x, a = some x → x = b) seen octets

theorem saw_some (octets : List U8) : Saw (octets.map some) octets :=
  List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ _ is => (Option.some.inj is).symm)

theorem saw_none (octets : List U8) : Saw (List.replicate octets.length none) octets := by
  induction octets with
  | nil => exact .nil
  | cons _ _ ih => exact .cons nofun ih

/-- An answered call that neither gives nor takes octets. -/
def Bare : UserCall → Prop
  | .sent .. | .received .. | .unanswered _ => False
  | _ => True

/-- What a call of the program did with octets, and its calls of TCP. -/
inductive Moved (g : Program) (call : ProgramCall) (calls : List UserCall) : Prop where
  | wrote (h : sockets.TcpHandle) (nm : TcpName) (octets : List U8) (did : wrote g.room call = some (h, octets)) (none_ : took call = none)
      (named : g.nm h = some nm) (sends : SendsOf calls nm octets)
  | took (h : sockets.TcpHandle) (nm : TcpName) (seen : List (Option U8)) (octets : List U8) (did : took call = some (h, seen))
      (none_ : OnePair.wrote g.room call = none) (named : g.nm h = some nm) (saw : Saw seen octets) (receives : ReceivesOf calls nm octets)
  | nothing (wrote : ∀ h octets, OnePair.wrote g.room call = some (h, octets) → octets = []) (took : took call = none)
      (bare : ∀ c ∈ calls, Bare c)

private theorem bare_of_nil {calls : List UserCall} (none_ : calls = []) : ∀ c ∈ calls, Bare c :=
  none_ ▸ List.forall_mem_nil _

private theorem bare_of_refusals {calls : List UserCall} (refused : Refusals calls) : ∀ c ∈ calls, Bare c := fun c here => by
  obtain ⟨_, _, rfl⟩ := refused c here; trivial

private theorem bare_of_around {calls : List UserCall} {old new : Option TcpName} (around : ∀ c ∈ calls, AroundOpen old new c) :
    ∀ c ∈ calls, Bare c := fun c here => by
  have := around c here; cases c <;> trivial

private theorem bare_of_opens {calls : List UserCall} {old : Option TcpName} {call nm} (opens : OpensOnce calls old call nm) :
    ∀ c ∈ calls, Bare c := by
  obtain ⟨before, after, rfl, around⟩ := opens
  have bare := bare_of_around around
  simp only [List.mem_append, List.mem_cons] at bare ⊢
  rintro c (here | rfl | here)
  · exact bare c (.inl here)
  · trivial
  · exact bare c (.inr here)

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step} {calls : List UserCall}

private theorem bare_of_ends {nm : Option TcpName} (ends : Ends o s r calls nm .aborted) : ∀ c ∈ calls, Bare c := by
  unfold Ends at ends
  split at ends
  · exact bare_of_refusals ends
  · rcases ends with rfl | ⟨refused, -⟩
    · simp [Bare]
    · exact bare_of_refusals refused

private theorem moved_tcp (call : ProgramCall) (tells : TellsTcp o s r step calls g told call) : Moved g call calls := by
  unfold TellsTcp at tells
  split at tells
  -- add
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  -- listen, connect
  · obtain ⟨-, _, _, opens, -⟩ := tells
    exact .nothing nofun rfl (bare_of_opens opens)
  · exact .nothing nofun rfl (bare_of_around tells.1)
  · obtain ⟨-, _, _, _, _, opens, -⟩ := tells
    exact .nothing nofun rfl (bare_of_opens opens)
  · exact .nothing nofun rfl (bare_of_around tells.1)
  -- close
  · obtain ⟨-, -, -, -, _, -, rfl | ⟨refused, -⟩⟩ := tells
    · exact .nothing nofun rfl (by simp [Bare])
    · exact .nothing nofun rfl (bare_of_refusals refused)
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  -- abort, release, remove
  · exact .nothing nofun rfl (bare_of_ends tells.2.1)
  · obtain ⟨-, -, rest⟩ := tells
    refine .nothing nofun rfl ?_
    split at rest
    · exact bare_of_refusals rest
    · rcases rest with rfl | ⟨_, _, rfl, ends⟩
      · simp [Bare]
      · exact List.forall_mem_cons.mpr ⟨trivial, bare_of_ends ends⟩
  · exact .nothing nofun rfl (bare_of_ends tells.2.1)
  · exact .nothing nofun rfl (bare_of_nil tells.2.1)
  · exact .nothing nofun rfl (bare_of_nil tells.2.1)
  · exact .nothing nofun rfl (bare_of_nil tells.2.1)
  -- options
  · obtain ⟨-, -, -, sets, -⟩ := tells
    refine .nothing nofun rfl fun c here => ?_
    rcases sets c here with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl⟩ <;> trivial
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  -- send, room, written
  · obtain ⟨-, -, -, -, nm, named, sends⟩ := tells
    exact .wrote _ nm _ rfl rfl named sends
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · obtain ⟨-, -, -, ⟨zero, none_⟩ | ⟨-, nm, named, sends⟩⟩ := tells
    · refine .nothing (fun h octets did => ?_) rfl (bare_of_nil none_)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj did)
      rw [zero, List.take_zero]
    · exact .wrote _ nm _ rfl rfl named sends
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  -- shown, taken, consume
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · obtain ⟨-, nm, named, -, receives, -⟩ := tells
    exact .took _ nm _ _ rfl rfl named (saw_some _) receives
  · obtain ⟨nm, octets, named, long, -, receives, -⟩ := tells
    exact .took _ nm _ octets rfl rfl named (long ▸ saw_none octets) receives
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  · exact .nothing nofun rfl (bare_of_refusals tells.1)
  -- errors
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · exact .nothing nofun rfl (bare_of_nil tells.1)
  · have none_ : wrote g.room call = none ∧ took call = none := by
      cases call <;> first | exact ⟨rfl, rfl⟩ | (casesm* core.result.Result _ _, Option _ <;> grind)
    exact .nothing (fun _ _ did => nomatch none_.1.symm.trans did) none_.2 (bare_of_nil tells)

private theorem Moved.bare {call : ProgramCall} (moved : Moved g call calls)
    (writes : OnePair.wrote g.room call = none := by rfl) (takes : OnePair.took call = none := by rfl) : ∀ c ∈ calls, Bare c := by
  cases moved with
  | wrote _ _ _ did => cases writes.symm.trans did
  | took _ _ _ _ did => cases takes.symm.trans did
  | nothing _ _ bare => exact bare

private theorem bare_append {a b : List UserCall} (first : ∀ c ∈ a, Bare c) (second : ∀ c ∈ b, Bare c) : ∀ c ∈ a ++ b, Bare c :=
  List.forall_mem_append.mpr ⟨first, second⟩

/-! A call on a listener is made of calls that move no octets. -/

variable {now : Records} {listener kept : sockets.listener.Listening} {hs : List sockets.TcpHandle}

private theorem bare_of_fills (fills : Fills o s r step calls g listener told kept) : ∀ c ∈ calls, Bare c := by
  induction fills with
  | whole | place | names => exact List.forall_mem_nil _
  | socket _ _ _ options listen _ ih => exact bare_append (bare_append (moved_tcp _ options).bare (moved_tcp _ listen).bare) ih

private theorem bare_of_gives_up {gently : Bool} {answer} (gives : GivesUp o s r step gently now calls g hs told answer) :
    ∀ c ∈ calls, Bare c := by
  induction gives with
  | all | unknown => exact List.forall_mem_nil _
  | release _ one _ ih | remove _ one _ ih => exact bare_append (moved_tcp _ one).bare ih

private theorem bare_of_passes {at_ : sockets.ListenEndpoint} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g hs told ready) : ∀ c ∈ calls, Bare c := by
  induction passes with
  | none => exact List.forall_mem_nil _
  | waits _ _ _ ih => exact ih
  | again _ _ listen _ ih => exact bare_append (moved_tcp _ listen).bare ih

private theorem bare_of_sets {asked : sockets.tcp.TcpOptions} {answer} (sets : SetsAll o s r step asked calls g hs told answer) :
    ∀ c ∈ calls, Bare c := by
  induction sets with
  | all | refused => exact List.forall_mem_nil _
  | one one _ ih => exact bare_append (moved_tcp _ one).bare ih

private theorem bare_of_opens_listener {at_ backlog buffers options answer}
    (opens : OpensListener o s r step calls g told at_ backlog buffers options answer) : ∀ c ∈ calls, Bare c := by
  cases answer with
  | Ok _ => exact bare_of_fills opens.2.2.2
  | Err e =>
    cases e with
    | InvalidOption | Unaddressable => exact bare_of_nil opens.2.1
    | Full =>
      obtain ⟨-, -, _, _, _, _, rfl, fills, -, -, gives⟩ := opens
      exact bare_append (bare_of_fills fills) (bare_of_gives_up gives)

private theorem bare_of_accepts {answer} (accepts : Accepts o s r step now calls g told listener kept answer) :
    ∀ c ∈ calls, Bare c := by
  obtain ⟨_, _, _, _, _, _, -, rfl, passes, rest⟩ := accepts
  refine bare_append (bare_of_passes passes) ?_
  split at rest
  · exact bare_of_fills rest.2.2.2.choose_spec.2
  · exact bare_of_fills rest.2.2
  · exact bare_of_nil rest.2.1
  · exact bare_of_nil rest.2.2.1

/-- **What a call did with octets is on TCP's record.** -/
theorem TellsSockets.moved (tells : TellsSockets o s r more g told step) : Moved g step.call (userCalls more.tcpEvents) := by
  have user := tells.1
  cases is : step.call <;> rw [is] at user
  case listenerOpen => exact .nothing nofun rfl (bare_of_opens_listener user)
  case tcpAccept => exact .nothing nofun rfl (bare_of_accepts user)
  case listenerClose => exact .nothing nofun rfl (bare_of_gives_up user)
  case listenerOptions => exact .nothing nofun rfl (bare_of_sets user.1)
  all_goals exact moved_tcp (o := o) (s := s) (r := r.and more) (step := step) (told := told) _ user

/-- Each of the calls has its answer. -/
theorem Moved.answered {call : ProgramCall} (moved : Moved g call calls) (q : fictionet_interface_streams.tcp.TcpHostCall) :
    .unanswered q ∉ calls := by
  cases moved with
  | wrote _ _ _ _ _ _ sends => exact sends.answered q
  | took _ _ _ _ _ _ _ _ receives => exact receives.quiet _
  | nothing _ _ bare => exact bare _

/-- A call that sets TCP's clock makes no call of the user and moves none of the program's octets. -/
theorem quiet_of_sets (call : ProgramCall) (sets : setsTcpClock call = true) (tells : TellsUser o s r step now calls g told call) :
    calls = [] ∧ wrote g.room call = none ∧ took call = none := by
  cases call <;> first | exact ⟨tells, rfl, rfl⟩ | cases sets

open Classical in
/-- The octets that a call sent on `nm`. -/
noncomputable def sentIn (nm : TcpName) : UserCall → List U8
  | .sent who octets => if who = nm then octets else []
  | _ => []

open Classical in
/-- The octets that a call took from `nm`. -/
noncomputable def takenIn (nm : TcpName) : UserCall → List U8
  | .received who octets => if who = nm then octets else []
  | _ => []

/-- When only calls and answers pass, and each call has its answer behind it, the calls that crossed carry the octets of the user's calls. -/
theorem calls_octets (nm : TcpName) {xs : List TcpLayerTopJoin.LayerEvSettle}
    (bare : ∀ x ∈ xs, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer))
    (answered : ∀ q, .unanswered q ∉ userCalls xs) :
    CallsAnswered xs ∧
      ((callsIn xs).flatMap fun c => sentBy (tcpNameId nm) (.inl c.1, .inl c.2)).flatten = tcpOcts ((userCalls xs).flatMap (sentIn nm)) ∧
      ((callsIn xs).flatMap (octetsTaken (tcpNameId nm))).flatten = tcpOcts ((userCalls xs).flatMap (takenIn nm)) := by
  fun_induction userCalls xs with
  | case1 call data answer out rest ih =>
    obtain ⟨all, sent, taken⟩ := ih (fun x here => bare x (by simp [here])) fun q here => answered q (by simp [here])
    have same {who : TcpName} : tcpNameId who = tcpNameId nm ↔ who = nm := ⟨tcpNameId_inj, congrArg _⟩
    refine ⟨.call all, ?_, ?_⟩
    all_goals
      simp only [callsIn, List.flatMap_cons, List.flatten_append, sent, taken, tcpOcts, List.map_append]
      congr 1
      cases call <;> cases answer <;> simp [sentBy, octetsTaken, userCallOf, sentIn, takenIn, same, tcpOcts]
      all_goals split <;> simp_all
  | case2 call data rest _ ih => exact (answered call List.mem_cons_self).elim
  | case3 e rest _ noCall ih =>
    obtain ⟨all, sent, taken⟩ := ih (fun x here => bare x (by simp [here])) answered
    rw [callsIn.eq_2 _ _ (by grind)]
    refine ⟨.other (fun q is => noCall q.1 q.2 is) (fun why is => ?_) all, sent, taken⟩
    rcases bare e List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is
  | case4 => exact ⟨.nil, rfl, rfl⟩

open Classical in
theorem sentIn_sent (nm who : TcpName) (parts : List (List U8)) :
    (parts.map (.sent who)).flatMap (sentIn nm) = if who = nm then parts.flatten else [] := by
  induction parts with
  | nil => simp
  | cons part parts ih => rw [List.map_cons, List.flatMap_cons, ih]; by_cases same : who = nm <;> simp [sentIn, same]

open Classical in
theorem takenIn_received (nm who : TcpName) (parts : List (List U8)) :
    (parts.map (.received who)).flatMap (takenIn nm) = if who = nm then parts.flatten else [] := by
  induction parts with
  | nil => simp
  | cons part parts ih => rw [List.map_cons, List.flatMap_cons, ih]; by_cases same : who = nm <;> simp [takenIn, same]

/-- When all calls that crossed gave octets or took some, none was an OPEN. -/
theorem opens_none {xs : List TcpLayerTopJoin.LayerEvSettle}
    (moved : ∀ c ∈ userCalls xs, (∃ nm octets, c = .sent nm octets) ∨ ∃ nm octets, c = .received nm octets) :
    ∀ q, .above (.call (.inl q)) ∈ xs → TcpTop.OpensNone q.1 := by
  intro q here
  fun_induction userCalls xs with
  | case1 call data answer out rest ih =>
    rcases List.mem_cons.mp here with is | here
    · cases is
      have := moved _ List.mem_cons_self
      cases call <;> first | trivial | (cases answer <;> simp [userCallOf] at this)
    · exact ih (fun c there => moved c (List.mem_cons_of_mem _ there)) (by simpa using here)
  | case2 => rcases moved _ List.mem_cons_self with ⟨_, _, is⟩ | ⟨_, _, is⟩ <;> cases is
  | case3 e rest _ noCall ih =>
    exact (List.mem_cons.mp here).elim (fun is => (noCall q.1 q.2 is.symm).elim) (ih moved)
  | case4 => cases here

end StackAccept.OnePair
