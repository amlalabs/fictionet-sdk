import StackProofs.Top.Accept.ListenerAlong

/-! # The calls on sockets that a run of a listener call was made of

`ListenerParts kind` goes from one point of a call on a listener to a later one by calls on a socket, each of a `kind`, with what
each told, and by writes of which socket comes next. What each of these keeps, the run keeps, by induction. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r more later rest : Records} {kind also : ProgramCall → Prop} {g now told : Program} {part : Step}

inductive ListenerParts (s : Settings) (r : Records) (kind : ProgramCall → Prop) (g : Program) (more : Records) :
    Program → Records → Prop where
  | start : ListenerParts s r kind g more g more
  | call {now told : Program} {since later : Records} {part : Step} (parts : ListenerParts s r kind g more now since)
      (tells : ListenerTells s r since later part now told) (is : kind part.call) :
      ListenerParts s r kind g more told (since.and later)
  | linked {now : Program} {since : Records} (parts : ListenerParts s r kind g more now since)
      (follows : sockets.TcpHandle → Option sockets.TcpHandle) : ListenerParts s r kind g more { now with follows } since

/-- What takes a socket for a listener with these buffers and options, on that end. -/
def TakesPart (listener : sockets.listener.Listening) (call : ProgramCall) : Prop :=
  (∃ answer, call = .tcpAdd listener.buffers answer) ∨ (∃ h, call = .tcpOptions h listener.options (.Ok ())) ∨
    ∃ h, call = .tcpListen h listener.«local» (.Ok ())

/-- What gives a socket up. -/
def GivesPart (call : ProgramCall) : Prop :=
  ∃ h, call = .tcpRelease h (.Ok ()) ∨ call = .tcpRemove h (.Ok ())

theorem NoSetOn.nothing (nm : fictionet_interface_streams.tcp.TcpName) : NoSetOn nm (userCalls ({} : Records).tcpEvents) :=
  fun _ member => absurd member List.not_mem_nil

theorem ListenerParts.one (tells : ListenerTells s r more later part g told) (is : kind part.call) :
    ListenerParts s r kind g more told (more.and later) :=
  .call .start tells is

theorem ListenerParts.trans (first : ListenerParts s r kind g more now later) (then_ : ListenerParts s r kind now later told rest) :
    ListenerParts s r kind g more told rest := by
  induction then_ with
  | start => exact first
  | call _ tells is ih => exact .call ih tells is
  | linked _ follows ih => exact .linked ih follows

theorem ListenerParts.mono (parts : ListenerParts s r kind g more told later) (all : ∀ call, kind call → also call) :
    ListenerParts s r also g more told later := by
  induction parts with
  | start => exact .start
  | call _ tells is ih => exact .call ih tells (all _ is)
  | linked _ follows ih => exact .linked ih follows

/-- Calls that add no socket make no place. -/
theorem ListenerParts.same_places (parts : ListenerParts s r kind g more told later)
    (none_ : ∀ {buffers answer}, ¬ kind (.tcpAdd buffers answer)) :
    tcpPlacesNow s (r.and later) = tcpPlacesNow s (r.and more) := by
  induction parts with
  | start => rfl
  | linked _ _ ih => exact ih
  | @call _ _ _ _ part _ tells is ih =>
    refine Records.and_and ▸ (tells.places.resolve_right fun ⟨_, _, made⟩ => ?_).trans ih
    have one := tells.one
    generalize part.call = call at is one made
    cases call <;> first | exact none_ is | exact made | cases one

/-- To give sockets up makes no place. -/
theorem ListenerParts.no_place (parts : ListenerParts s r GivesPart g more told later) :
    tcpPlacesNow s (r.and later) = tcpPlacesNow s (r.and more) :=
  parts.same_places fun ⟨_, is⟩ => is.elim nofun nofun

end StackAccept
