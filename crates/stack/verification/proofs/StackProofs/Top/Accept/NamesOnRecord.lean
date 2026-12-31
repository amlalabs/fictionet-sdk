import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.UserCalls
import TcpLayer.Top.Join.NamesGiven
import TcpLayer.Top.Join.ProjectCrossed

/-! # The connections of a program are on TCP's record

After every sequence of calls each connection that the program has on a socket is on TCP's record (`Replay.on_record`). A
program gets the name of a connection only from an OPEN of the call (`NamedIn`), and the answer to that OPEN stands on the
record. So no connection that it had before a call was opened since (`Replay.not_opened_since`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls (Kept)
open TcpLayerTopJoin (project)
open TcpProtoSpec.HostForm (names)
open TcpProtoSpec.HostCalls (tcpNameId toHostLog)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r now more : Records} {step : Step} {steps : List Step} {calls : List UserCall}
  {g told : Program} {listener kept : sockets.listener.Listening} {hs : List sockets.TcpHandle}
  {nm : fictionet_interface_streams.tcp.TcpName}

/-- The name of a connection that TCP answered with is on its record. -/
private theorem named_on_record (kept : Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents)
    {out : List U8} (named : .up (.answer (.inl (.Named nm, out))) ∈ r.tcpEvents) :
    tcpNameId nm ∈ names (toHostLog (project r.tcpLog)) := by
  obtain ⟨i, inside, at_⟩ := List.getElem_of_mem (List.mem_filterMap.mpr ⟨_, named, rfl⟩ :
    Machines.Calls.Told.answer (.inl (.Named nm, out)) ∈ Machines.Calls.ups r.tcpEvents)
  obtain ⟨up, made, reads⟩ : ∃ up ∈ r.tcpLog.flatMap (tcpRules o s).up,
      TcpLayerTopJoin.tcpReadingWithSettle.up (.answer (.inl (.Named nm, out))) up :=
    ⟨_, List.getElem_mem (kept.up.length_eq ▸ inside), at_ ▸ kept.up.get inside (kept.up.length_eq ▸ inside)⟩
  cases up <;> try exact reads.elim
  obtain rfl := reads
  exact TcpLayerTopJoin.mem_names_of_nameGiven (TcpLayerTopJoin.nameGiven_of_named
    ((TcpLayerTopJoin.base_up (config := s.tcp) (deviceMtu := s.mtu) (key := s.tcpKey) (cookieKey := none)).mp made))

/-- Each connection of `told` is one of `g`, or an OPEN of `calls` made it. -/
private def NamedIn (calls : List UserCall) (g told : Program) : Prop :=
  ∀ h nm, told.nm h = some nm → g.nm h = some nm ∨ ∃ call, .opened call nm ∈ calls

private theorem NamedIn.append {first last : List UserCall} {middle : Program} (one : NamedIn first g middle)
    (two : NamedIn last middle told) : NamedIn (first ++ last) g told := fun h nm has =>
  (two h nm has).elim (fun had => (one h nm had).imp_right fun ⟨call, here⟩ => ⟨call, List.mem_append_left _ here⟩)
    fun ⟨call, here⟩ => .inr ⟨call, List.mem_append_right _ here⟩

private theorem named_of_add {buffers h} (tells : TellsTcp o s r step calls g told (.tcpAdd buffers (.Ok h))) :
    NamedIn calls g told := by
  obtain ⟨-, -, -, -, _, -, rfl⟩ := tells
  intro k nm; simp only [Program.withoutTcp, put]; grind

private theorem named_of_open {h : sockets.TcpHandle} {call} (opens : OpensOnce calls (g.nm h) call nm)
    (is : told.nm = put g.nm h (some nm)) : NamedIn calls g told := by
  obtain ⟨_, _, rfl, -⟩ := opens
  intro k nm; rw [is, put]; grind

private theorem named_of_listen {h at_ answer} (tells : TellsTcp o s r step calls g told (.tcpListen h at_ answer)) :
    NamedIn calls g told := by
  cases answer with
  | Ok => obtain ⟨-, _, _, opens, -, rfl, -⟩ := tells; exact named_of_open opens rfl
  | Err => obtain ⟨-, -, rfl⟩ := tells; exact fun _ _ => .inl

private theorem named_of_options {h asked} (tells : TellsTcp o s r step calls g told (.tcpOptions h asked (.Ok ()))) :
    NamedIn calls g told := by
  obtain ⟨-, rfl, -⟩ := tells
  exact fun _ _ => .inl

private theorem named_without {h : sockets.TcpHandle} (is : told = g.withoutTcp h) : NamedIn calls g told := by
  subst is
  intro k nm; simp only [Program.withoutTcp, put]; grind

/-! A call on a listener is made of such calls. -/

private theorem named_of_fills (fills : Fills o s r step calls g listener told kept) : NamedIn calls g told := by
  induction fills with
  | whole | place | names => exact fun _ _ => .inl
  | socket _ _ add options listen _ ih =>
    exact ((show NamedIn [] _ _ from named_of_add add).append (named_of_options options) |>.append (named_of_listen listen)).append ih

private theorem named_of_gives_up {gently : Bool} {answer} (gives : GivesUp o s r step gently now calls g hs told answer) :
    NamedIn calls g told := by
  induction gives with
  | all | unknown => exact fun _ _ => .inl
  | release _ gives _ ih => exact (named_without gives.2.1).append ih
  | remove _ gives _ ih => exact (named_without gives.2.2).append ih

private theorem named_of_passes {at_ : sockets.ListenEndpoint} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g hs told ready) : NamedIn calls g told := by
  induction passes with
  | none => exact fun _ _ => .inl
  | waits _ _ _ ih => exact ih
  | again _ _ listen _ ih => exact (named_of_listen listen).append ih

private theorem named_of_sets {asked : sockets.tcp.TcpOptions} {answer} (sets : SetsAll o s r step asked calls g hs told answer) :
    NamedIn calls g told := by
  induction sets with
  | all | refused => exact fun _ _ => .inl
  | one one _ ih => exact (named_of_options one).append ih

private theorem named_of_listener {at_ backlog buffers options answer}
    (opens : OpensListener o s r step calls g told at_ backlog buffers options answer) : NamedIn calls g told := by
  cases answer with
  | Ok _ => exact named_of_fills opens.2.2.2
  | Err e =>
    cases e with
    | InvalidOption | Unaddressable => obtain ⟨-, -, rfl⟩ := opens; exact fun _ _ => .inl
    | Full =>
      obtain ⟨-, -, _, _, _, _, rfl, fills, -, -, gives⟩ := opens
      exact (named_of_fills fills).append (named_of_gives_up gives)

private theorem named_of_accepts {answer} (accepts : Accepts o s r step now calls g told listener kept answer) :
    NamedIn calls g told := by
  obtain ⟨_, _, _, _, _, _, -, rfl, passes, rest⟩ := accepts
  refine (named_of_passes passes).append ?_
  split at rest
  · have fills := named_of_fills rest.2.2.2.choose_spec.2
    exact fills
  · exact named_of_fills rest.2.2
  · obtain ⟨-, -, rfl, -⟩ := rest; exact fun _ _ => .inl
  · obtain ⟨-, -, -, rfl, -⟩ := rest; exact fun _ _ => .inl

/-- **A program gets the name of a connection only from an OPEN of the call.** -/
private theorem TellsSockets.named_in (tells : TellsSockets o s r more g told step) : NamedIn (userCalls more.tcpEvents) g told := by
  obtain ⟨user, udp, same⟩ := tells
  generalize step.call = call at user udp same
  cases call
  case listenerOpen => exact named_of_listener user
  case tcpAccept => exact named_of_accepts user
  case listenerClose => exact named_of_gives_up user
  case listenerOptions => exact named_of_sets user.1
  case tcpListen => exact named_of_listen user
  case tcpAdd _ answer =>
    cases answer with
    | Ok => exact named_of_add (o := o) (step := step) user
    | Err => exact fun _ _ => user.2.1 ▸ .inl
  case tcpConnect answer =>
    cases answer with
    | Ok => obtain ⟨-, _, _, _, _, opens, -, -, -, -, rfl, -⟩ := user; exact named_of_open opens rfl
    | Err => exact fun _ _ => user.2.1 ▸ .inl
  case tcpRelease answer =>
    cases answer with
    | Ok => exact named_without user.2.1
    | Err => exact fun _ _ => user.2.2 ▸ .inl
  case tcpRemove answer =>
    cases answer with
    | Ok => exact named_without user.2.2
    | Err => exact fun _ _ => user.2.2 ▸ .inl
  all_goals
    suffices still : told.nm = g.nm from fun _ _ => still ▸ .inl
    try casesm* core.result.Result _ _, Bool, Closing, Prod _ _, Unit
    all_goals simp only [TellsUser, TellsTcp, TellsUdp, onInterface] at user udp same
    all_goals grind -splitIte [Program.withoutUdp, Program.ending]

/-- **After every sequence of calls** the connections that the program has are on TCP's record. -/
theorem Replay.on_record (replay : Replay o s steps g r) {h : sockets.TcpHandle} (has : g.nm h = some nm) :
    tcpNameId nm ∈ names (toHostLog (project r.tcpLog)) := by
  induction replay with
  | nil => cases has
  | next _ _ more told _ hold _ tells _ ih =>
    rcases tells.1.named_in h nm has with had | ⟨_, opened⟩
    · exact TcpLayerTopJoin.named_append (ih had)
    · obtain ⟨_, answered⟩ := named_of_opened opened
      exact named_on_record hold.crossed.tcp (List.mem_append_right _ answered)

/-- So it has none that was opened after its last call. -/
theorem Replay.not_opened_since (replay : Replay o s steps g now) {h : sockets.TcpHandle} (has : g.nm h = some nm) :
    ¬ OpenedSince r now nm := fun opened => opened.1 (replay.on_record has)

end StackAccept
