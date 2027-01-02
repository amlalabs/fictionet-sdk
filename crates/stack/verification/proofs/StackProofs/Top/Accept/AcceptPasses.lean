import StackProofs.Top.Accept.AcceptWaits
import StackProofs.Top.Accept.ListenAgain
import StackProofs.Top.Accept.ListenerList

/-! # The walk of `accept` along the sockets of a listener

`ListenerAlong.passes`: the sockets that `accept` passes over have the law `PassesOver`, each judged by the records from before the
call, and the walk ends at the socket it hands over, at one that is gone, or at the end of the list.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss₀ ss last : p.Sockets} {began g₀ g : Program}
  {r more now : Records} {step : Step} {h : sockets.TcpHandle} {at_ : sockets.ListenEndpoint}

theorem OpenedSince.later {nm : fictionet_interface_streams.tcp.TcpName} (opened : OpenedSince r now nm) (more : Records) :
    OpenedSince (r.and more) now nm :=
  ⟨opened.1, TcpLayerTopJoin.named_append opened.2⟩

/-- The socket has its row, and reads as at `ss₀`; or it listened since, with a connection that was opened since `r`. -/
def Walked (r : Records) (ss₀ ss : p.Sockets) (g₀ g : Program) (more : Records) (h : sockets.TcpHandle) : Prop :=
  TcpSocketStill p.tcp p.udp h ss₀ ss ∧ g.nm h = g₀.nm h ∨
    (∃ slot, StackGlue.Poll.StandsAt p.tcp ss.tcp h slot .Listen) ∧ ∃ nm, g.nm h = some nm ∧ OpenedSince (r.and more) r nm

/-- One that does not listen is as it was. -/
private theorem Walked.still {slot : Usize} {state : sockets.tcp.State} (walked : Walked r ss₀ ss g₀ g more h)
    (at_ : StackGlue.Poll.StandsAt p.tcp ss.tcp h slot state) (not_ : state ≠ .Listen) :
    TcpSocketStill p.tcp p.udp h ss₀ ss ∧ g.nm h = g₀.nm h ∧ StackGlue.Poll.StandsAt p.tcp ss₀.tcp h slot state := by
  rcases walked with ⟨reads, named⟩ | ⟨⟨_, listens⟩, -⟩
  · have row := reads.row_of.symm.trans at_.row
    exact ⟨reads, named, row, (reads.state_at row).symm.trans at_.state⟩
  · cases Library.ok_inj (listens.row.symm.trans at_.row)
    exact absurd (Library.ok_inj (at_.state.symm.trans listens.state)) not_

/-- A part of the walk that was not on the socket leaves it so. -/
private theorem Walked.onward {on linked : sockets.TcpHandle → Prop} {told : Program} {later : Records}
    (walked : Walked r ss₀ ss g₀ g more h) (onward : ListenerOnward s (r.and more) on linked ss last g told later)
    (held : h ∈ g.tcps) (not_ : ¬ on h) : Walked r ss₀ last g₀ told (more.and later) h := by
  have left := onward.others h held not_
  refine walked.imp (fun ⟨reads, named⟩ => ⟨reads.trans left.still, left.named.trans named⟩) ?_
  rintro ⟨⟨slot, listens⟩, nm, named, opened⟩
  exact ⟨⟨slot, left.still.row_of.trans listens.row, (left.still.state_at listens.row).trans listens.state⟩, nm,
    left.named.trans named, Records.and_and ▸ opened.later later⟩

/-- Where the walk of `accept` ended: `rest` are the sockets of the list from there on, `before` the one that came before the
walk, and `ready` whether each socket passed over can take a client. `g` and `r` are from before the call. -/
def AcceptEnds (s : Settings) (r : Records) (g : Program) (before : Option sockets.TcpHandle) (passed rest : List sockets.TcpHandle)
    (ready : Bool) : core.result.Result (Option (Option sockets.TcpHandle × sockets.TcpHandle)) sockets.listener.AcceptError → Prop
  | .Ok (some (b, h)) => rest.head? = some h ∧ b = passed.getLast?.or before ∧ h.tag ≠ 0#u64 ∧ h ∈ g.tcps ∧
      ∃ nm, g.nm h = some nm ∧ ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true
  | .Ok none => rest = [] ∧ ready = true
  | .Err .InvalidHandle => ∃ h, rest.head? = some h ∧ h ∉ g.tcps
  | .Err .InvalidState => rest = [] ∧ ready = false

/-- One socket more was passed over. -/
private theorem AcceptEnds.cons {before passed rest ready answer} (ends : AcceptEnds s r g (some h) passed rest ready answer) :
    AcceptEnds s r g before (h :: passed) rest ready answer := by
  rcases answer with (_ | ⟨_, _⟩) | (_ | _)
  · exact ends
  · obtain ⟨head, is, there⟩ := ends
    exact ⟨head, by rw [is, List.getLast?_cons]; cases passed.getLast? <;> rfl, there⟩
  · exact ends
  · exact ends

/-- What the walk from `here` on came to and told: it is on sockets of `passed` alone, and what it told of them it told at any
later point of the call that is on none of them. `g₀` and `r` are from before the call. -/
structure WalkPassed (s : Settings) (n : Nat) (i : p.Iface) (began g₀ : Program) (r : Records) (step : Step)
    (at_ : sockets.ListenEndpoint) (ss last : p.Sockets) (g : Program) (more : Records) (before here : Option sockets.TcpHandle)
    (left : Usize) (refused : Bool) (answer : core.result.Result (Option (Option sockets.TcpHandle × sockets.TcpHandle))
      sockets.listener.AcceptError) (on : sockets.TcpHandle → Prop) (told : Program) (later : Records)
    (passed rest : List sockets.TcpHandle) (ready : Bool) : Prop where
  stands : ListenerAlong s n i began r step last told (more.and later)
  onward : ListenerOnward s (r.and more) on (fun _ => False) ss last g told later
  parts : ListenerParts s r (ListensPart at_) g more told (more.and later)
  within : ∀ h, on h → h ∈ passed ∧ ¬ CantListen at_ ss h
  has : ∀ h ∈ passed, h ∈ g.tcps
  tcps : told.tcps = g.tcps
  follows : told.follows = g.follows
  list : g.socketsFrom here left.val = passed ++ rest
  ends : AcceptEnds s r g₀ before passed rest (!refused && ready) answer
  passes : ∀ {also linked b end_ more_}, ListenerOnward s (r.and (more.and later)) also linked last b told end_ more_ →
    ListenerAlong s n i began r step b end_ ((more.and later).and more_) → (∀ h ∈ passed, ¬ also h) →
    PassesOver codeOffsets s (r.and ((more.and later).and more_)) step r at_ (userCalls later.tcpEvents) g passed told ready

open Classical in
/-- **The law of the walk of `accept`.** `start` is where the call began, and `more` came since. The list may hold one socket twice:
at each point a socket is as it was then, or it listened again in this walk (`Walked`). -/
theorem ListenerAlong.passes (start : ListenerAlong s n i began r step ss₀ g₀ {}) (one : AtInterface i step)
    {before here : Option sockets.TcpHandle} {left : Usize} {refused : Bool} {answer}
    (run : MadeRun p.tcp p.udp at_ ss before here left refused answer last) :
    ∀ {g more}, ListenerAlong s n i began r step ss g more → g.tcps = g₀.tcps → (∀ h ∈ g.tcps, Walked r ss₀ ss g₀ g more h) →
      (∀ h, here = some h → h.tag ≠ 0#u64) → ∃ on told later passed rest ready,
        WalkPassed s n i began g₀ r step at_ ss last g more before here left refused answer on told later passed rest ready := by
  obtain ⟨dev, _, stood₀⟩ := start.stands
  have with₀ := stood₀.with_
  rw [Records.and_nothing] at with₀
  induction run with
  | @end_ ss before here left refused over =>
    intro g more along _ _ _
    refine ⟨fun _ => False, g, {}, [], [], true, by rwa [Records.and_nothing], .refl, by rw [Records.and_nothing]; exact .start,
      nofun, nofun, rfl, rfl, ?_, ?_, fun _ _ _ => .none⟩
    · rcases over with rfl | rfl
      · rfl
      · cases left.val <;> rfl
    · cases refused <;> exact ⟨rfl, rfl⟩
  | @stale ss before h left refused some_ row =>
    intro g more along same _ _
    obtain ⟨less, is⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    obtain ⟨_, _, stood⟩ := along.stands
    exact ⟨fun _ => False, g, {}, [], _, true, by rwa [Records.and_nothing], .refl, by rw [Records.and_nothing]; exact .start,
      nofun, nofun, rfl, rfl, rfl,
      ⟨h, by rw [is]; rfl, fun held => stood.with_.program.tcp_not_refused (same ▸ held) row⟩, fun _ _ _ => .none⟩
  | @made ss before h left slot refused state some_ stands ready =>
    intro g more along same walked minted
    obtain ⟨less, is⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    obtain ⟨_, _, stood⟩ := along.stands
    have held : h ∈ g.tcps := (stood.with_.state_now (minted h rfl) stands).1
    have not_ : state ≠ .Listen := by
      rcases ready with ⟨rfl, -⟩ | ⟨⟨-, no, -⟩, -⟩
      · nofun
      · exact no
    obtain ⟨reads, -, stands₀⟩ := (walked h held).still stands not_
    refine ⟨fun _ => False, g, {}, [], _, true, by rwa [Records.and_nothing], .refl, by rw [Records.and_nothing]; exact .start,
      nofun, nofun, rfl, rfl, rfl,
      ⟨by rw [is]; rfl, rfl, minted h rfl, with₀.ready_shows (minted h rfl) stands₀ ?_⟩, fun _ _ _ => .none⟩
    exact ready.imp (.imp_right reads.nothing_to_hand_over.symm.trans) (.imp_right reads.syn_acknowledged.symm.trans)
  | @waits ss last before next h left less slot refused state answer is stands waits follows _ ih =>
    intro g more along same walked minted
    obtain ⟨_, _, stood⟩ := along.stands
    have held : h ∈ g.tcps := (stood.with_.state_now (minted h rfl) stands).1
    obtain rfl := Library.ok_inj (follows.symm.trans (stood.with_.program.next_of (minted h rfl) stands.row))
    obtain ⟨on, told, later, passed, rest, ready, done⟩ :=
      ih along same walked fun k is => stood.with_.table.tagged.next_of (is ▸ follows)
    refine ⟨on, told, later, h :: passed, rest, ready, { done with
      within := fun k is => (done.within k is).imp_left (List.mem_cons_of_mem _)
      has := List.forall_mem_cons.mpr ⟨held, done.has⟩
      list := ?_
      ends := done.ends.cons
      passes := fun {_ _ _ _ rest} onward end_ apart =>
        .waits held ?_ (done.passes onward end_ (List.forall_mem_cons.mp apart).2) }⟩
    · rw [is, Program.socketsFrom, Option.elim_some, ite_eq_left held, List.cons_append, ← done.list]; rfl
    · by_cases listens : state = .Listen
      · subst listens
        rcases walked h held with ⟨reads, named⟩ | ⟨-, nm, named, opened⟩
        · have row := reads.row_of.symm.trans stands.row
          obtain ⟨-, nm, has, now⟩ := with₀.waits_shows (minted h rfl)
            ⟨row, (reads.state_at row).symm.trans stands.state⟩ (.inl rfl)
          exact ⟨nm, named.trans has, .inr now⟩
        · exact ⟨nm, named, .inl (by have := opened.later (later.and rest); simpa only [Records.and_and] using this)⟩
      · obtain ⟨reads, named, stands₀⟩ := (walked h held).still stands listens
        obtain ⟨-, nm, has, now⟩ := with₀.waits_shows (minted h rfl) stands₀
          (waits.imp_right (.imp_right (.imp_right reads.syn_acknowledged.symm.trans)))
        exact ⟨nm, named.trans has, .inr now⟩
  | @again ss last table before next h left less slot refused listened answer is stands nothing listen follows _ ih =>
    intro g more along same walked minted
    obtain ⟨_, _, stood⟩ := along.stands
    have held : h ∈ g.tcps := (stood.with_.state_now (minted h rfl) stands).1
    obtain ⟨later₁, told₁, along₁, onward₁, parts₁, tcps₁, follows₁, row₁, cant, opened, listens⟩ :=
      along.listen_closed one (minted h rfl) stands listen
    obtain ⟨_, _, stood₁⟩ := along₁.stands
    obtain rfl := Library.ok_inj (follows.symm.trans (stood₁.with_.program.next_of (minted h rfl) row₁))
    have still := (walked h held).still stands nofun
    have walked₁ : ∀ k ∈ told₁.tcps, Walked r ss₀ { ss with tcp := table } g₀ told₁ (more.and later₁) k := fun k has => by
      by_cases on : k = h ∧ listened = .Ok ()
      · obtain ⟨rfl, rfl⟩ := on
        obtain ⟨listens, nm, named, ⟨new, is⟩⟩ := opened rfl
        exact .inr ⟨⟨_, listens⟩, nm, named, fun old => new (TcpLayerTopJoin.named_append old), is⟩
      · exact (walked k (tcps₁ ▸ has)).onward onward₁ (tcps₁ ▸ has) on
    obtain ⟨on, told, later₂, passed, rest, ready, done⟩ :=
      ih along₁ (tcps₁.trans same) walked₁ fun k is => stood₁.with_.table.tagged.next_of (is ▸ follows)
    have onward₂ : ListenerOnward s ((r.and more).and later₁) on _ _ last told₁ told later₂ := Records.and_and ▸ done.onward
    refine ⟨_, told, later₁.and later₂, h :: passed, rest, decide (listened = .Ok ()) && ready, Records.and_and ▸ done.stands,
      (onward₁.trans onward₂).mono (fun _ => id) (by simp), Records.and_and ▸ parts₁.trans done.parts, ?_,
      List.forall_mem_cons.mpr ⟨held, fun k there => tcps₁ ▸ done.has k there⟩, done.tcps.trans tcps₁,
      done.follows.trans follows₁, ?_, ?_, ?_⟩
    · rintro k (⟨rfl, rfl⟩ | here)
      · exact ⟨List.mem_cons_self, fun cant => nomatch cant.refused stands listen⟩
      · obtain ⟨member, can⟩ := done.within k here
        have ne : k ≠ h := fun is => can (is ▸ cant)
        exact ⟨List.mem_cons_of_mem _ member, fun cant =>
          can (cant.over along held (tcps₁ ▸ done.has k member) ne listen)⟩
    · rw [is, Program.socketsFrom, Option.elim_some, ite_eq_left held, List.cons_append, ← done.list,
        Program.socketsFrom_congr tcps₁ follows₁]
      exact congrArg (h :: g.socketsFrom · less.val) (congrFun follows₁ h).symm
    · have ends := done.ends.cons (before := before)
      cases listened <;> cases refused <;> simpa using ends
    · intro also linked b end_ rest onward end_ apart
      obtain ⟨apart, apart_⟩ := List.forall_mem_cons.mp apart
      have events : userCalls (later₁.and later₂).tcpEvents = userCalls later₁.tcpEvents ++ userCalls later₂.tcpEvents := by
        obtain ⟨_, is⟩ := onward₂.events
        rw [show (later₁.and later₂).tcpEvents = later₁.tcpEvents ++ later₂.tcpEvents from rfl, is, userCalls_append_callEvents]
      rw [← Records.and_and (r := more)] at onward end_ ⊢
      rw [events]
      obtain ⟨closed, e, kind, no⟩ := with₀.closed_shows (minted h rfl) still.2.2
        (still.1.nothing_to_hand_over.symm.trans nothing)
      have named : g.nm h = (g₀.heard {} step began.tcpNow).nm h := still.2.1
      have same_ {state : sockets.tcp.State} (now : TcpStateNow codeOffsets s r (g₀.heard {} step began.tcpNow) h state) :
          TcpStateNow codeOffsets s r g h state := by
        unfold TcpStateNow at now ⊢
        rwa [named]
      refine .again (same_ closed) ⟨e, kind, ?_⟩ ?_ (done.passes onward end_ apart_)
      · cases no with
        | handle unknown => exact absurd (same ▸ held) unknown
        | never none_ => exact .never (named.trans none_)
        | listens waits => exact .listens (same_ waits)
        | over _ nm why has rest gives reads => exact .over _ nm why (named.trans has) rest gives reads
        | none_ => rcases kind with is | is | is <;> cases is
        | count _ said => cases said
      · have told := listens (done.onward.trans (by simpa only [Records.and_and] using onward)) (Records.and_and ▸ end_)
          (fun is => is.elim (fun is => (done.within h is).2 cant) apart)
        simpa only [Records.and_and] using told

end StackAccept
