import StackProofs.Top.Accept.ListenerFresh
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Accept.TcpNoPlace

/-! # The run in which a listener takes its sockets has the law `Fills`

One step is a socket taken (`ListenerFresh.lean`) and the write that puts it behind the last. `ListenerAlong.fill` has the whole
run: what stands after it, what it leaves of the program's other sockets, and `Fills` with any later records that make no
place and set no options on a socket it took. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss last : p.Sockets} {began g : Program}
  {r more : Records} {step : Step} {listener kept : sockets.listener.Listening}

/-- The storage answers the same whichever device there is. -/
theorem TcpStorageDenies.on {D : Type} (driver : device.Device D) {asked left : p.TcpTable} {what : Denied}
    (no : TcpStorageDenies asked left what) : TcpStorageDenies (p := p.on driver) asked left what := by
  cases no with
  | place atOpen ran => exact .place atOpen ran
  | buffers atOpen table ran => exact TcpStorageDenies.buffers (p := p.on driver) atOpen table ran

theorem NoTcpPlace.mono {denied also : Denied → Prop} {buffers} (no : NoTcpPlace s r g denied buffers)
    (weaker : ∀ what, denied what → also what) : NoTcpPlace s r g also buffers := by
  cases no with
  | taken all stays => exact .taken all fun yes => (stays yes).imp_left (weaker _)
  | memory atOpen places asked no => exact .memory atOpen places asked (weaker _ no)
  | misfit no => exact .misfit no

/-- What comes after the fill, at the records `r`, makes no place, gives none other memory where places have theirs from the start,
and sets no options on a socket that `took` holds of. -/
structure AfterFill (s : Settings) (took : sockets.TcpHandle → Prop) (told : Program) (r rest : Records) : Prop where
  events : ∃ asked : List (TcpSettleCall × TcpSettleAnswer), rest.tcpEvents = TcpTop.callEvents asked
  places : tcpPlacesNow s (r.and rest) = tcpPlacesNow s r
  quiet : s.tcpAtOpen = false → ∀ e ∈ rest.tcpLog, ∀ slot, e.fitted slot = none
  unset : ∀ h nm, took h → told.nm h = some nm → NoSetOn nm (userCalls rest.tcpEvents)

theorem AfterFill.nothing {took : sockets.TcpHandle → Prop} {told : Program} : AfterFill s took told r {} :=
  ⟨⟨[], rfl⟩, by rw [Records.and_nothing], fun _ _ here => (nomatch here), fun _ _ _ _ => NoSetOn.nothing _⟩

/-- What stands after the run, and what it told. -/
structure Filled (s : Settings) (n : Nat) (i : p.Iface) (began : Program) (r : Records) (step : Step) (ss last : p.Sockets)
    (g : Program) (more : Records) (listener kept : sockets.listener.Listening) (told : Program) (later : Records) : Prop where
  stands : ListenerAlong s n i began r step last told (more.and later)
  onward : ListenerOnward s (r.and more) (· ∉ g.tcps) (listener.last = some ·) ss last g told later
  has : g.tcps ⊆ told.tcps
  parts : ListenerParts s r (TakesPart listener) g more told (more.and later)
  fills : ∀ rest, AfterFill s (· ∉ g.tcps) told (r.and (more.and later)) rest →
    Fills codeOffsets s (r.and ((more.and later).and rest)) step (userCalls later.tcpEvents) g listener told kept

/-- **The law of `fill`.** The listener has a port and no hop limit of zero. `denies` says that the step has what the storage
refused, last of all that the run did, and of the first socket already where one was wanted alone. -/
theorem ListenerAlong.fill (along : ListenerAlong s n i began r step ss g more)
    (run : FillRun p.tcp p.udp ss listener last kept) (port : listener.«local».port ≠ 0#u16)
    (hop : listener.options.hop_limit ≠ some 0#u8) (at_ : AtInterface i step)
    (denies : ∀ asked what, listener.held < listener.backlog → (listener.backlog.val ≤ listener.held.val + 1 → asked = ss.tcp) →
      TcpStorageDenies asked last.tcp what → step.denied what) :
    ∃ told later, Filled s n i began r step ss last g more listener kept told later := by
  induction run generalizing g more with
  | whole enough =>
    exact ⟨g, {}, by rwa [Records.and_nothing], .refl, fun _ => id, by rw [Records.and_nothing]; exact .start, fun _ _ => .whole (not_lt.mp enough)⟩
  | @refused ss last listener short fresh =>
    cases fresh with
    | noName none_ =>
      refine ⟨g, {}, by rwa [Records.and_nothing], .refl, fun _ => id, by rw [Records.and_nothing]; exact .start, fun rest _ => .names short ?_⟩
      obtain ⟨_, _, stood⟩ := along.stands
      obtain ⟨_, said, left⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
      cases Library.ok_inj (none_.symm.trans said)
      have used := stood.with_.counted.used stood.with_.reached stood.with_.records (UScalar.eq_of_val_eq (by simpa using left))
      rw [Records.and_nothing, ← Records.and_and]
      exact used.and rest
    | full _ add =>
      obtain ⟨dev, _, -⟩ := along.stands
      obtain ⟨part, later, told, shown, tells, after⟩ := along.call (driver := p.driver) (device := dev) (.addTcp _ _ _ add) rfl at_
      have onward := along.onward _ rfl shown tells
      have no := tells.tells
      rw [shown.said] at no onward
      obtain ⟨none_, rfl, no⟩ := no
      refine ⟨told, later, after, onward.mono (fun _ => nofun) (fun _ => nofun), fun _ => id,
        .one tells (.inl ⟨_, shown.said⟩), fun rest then_ => ?_⟩
      rw [none_, ← Records.and_and]
      exact .place short ((no.later then_.places then_.quiet).mono fun what no =>
        denies _ what short (fun _ => rfl) ((congrFun shown.denied what).mp no))
  | @socket ss mid last table listener kept h held short fresh link one _ ih =>
    obtain ⟨listens, first, takes, along₁, onward₁, parts₁, new, tcps⟩ := along.fresh fresh port hop at_
    obtain ⟨along₂, onward₂⟩ : ListenerAlong s n i began r step { mid with tcp := table } (listens.joined listener h) (more.and first) ∧
        ListenerOnward s (r.and (more.and first)) (fun _ => False) (listener.last = some ·) mid { mid with tcp := table } listens
          (listens.joined listener h) {} := by
      cases last : listener.last with
      | none =>
        rw [last] at link
        cases link
        simp only [Program.joined, last]
        exact ⟨along₁, .refl⟩
      | some _ =>
        rw [last] at link
        cases link with
        | after ran =>
          obtain ⟨_, _, stood⟩ := along₁.stands
          have tagged : ∀ k, some h = some k → k.tag ≠ 0#u64 := fun k is => by
            have := (tcpNamedTagged_names (udp := p.udp) p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory).fresh fresh
              along.stands.choose_spec.choose_spec.with_.table.tagged
            exact this.2 k is
          simp only [Program.joined, last]
          exact ⟨along₁.linked tagged ran, (along₁.onward_linked ran).mono (by simp) (by simp [eq_comm])⟩
    obtain ⟨told, later, end_, onward₃, has, parts₃, fills⟩ := ih along₂ port hop fun asked what more alone =>
      denies asked what short fun few => absurd more (by simp only; scalar_tac)
    have has' : g.tcps ⊆ listens.tcps := tcps ▸ List.subset_cons_self _ _
    refine ⟨told, first.and later, Records.and_and ▸ end_, ?_, fun _ here => has (has' here),
      Records.and_and ▸ (parts₁.linked (listens.joined listener h).follows).trans parts₃, fun rest then_ => ?_⟩
    · rw [← Records.and_nothing (r.and (more.and first))] at onward₃
      rw [← Records.and_and] at onward₂ onward₃
      refine (onward₁.trans (onward₂.trans onward₃)).mono ?_ ?_
      · rintro _ (rfl | ⟨⟨⟩⟩ | other)
        · exact new
        · exact fun is => other (has' is)
      · rintro _ (⟨⟨⟩⟩ | here | ⟨⟨⟩⟩)
        · exact .inr here
        · exact .inl new
    · have mine : h ∈ (listens.joined listener h).tcps := tcps ▸ List.mem_cons_self
      have left := onward₃.others h mine (not_not_intro mine)
      obtain ⟨asked, later_⟩ := onward₃.events
      obtain ⟨also, rest_⟩ := then_.events
      obtain ⟨_, _, _, _, is, add, options, listen⟩ := takes.later (rest := later.and rest) (asked := asked ++ also)
        (by rw [show (later.and rest).tcpEvents = later.tcpEvents ++ rest.tcpEvents from rfl, later_, rest_]
            simp only [TcpTop.callEvents, List.flatMap_append])
        (fun keeps e member slot => (List.mem_append.mp member).elim (onward₃.memory keeps e · slot) (then_.quiet keeps e · slot))
        (fun nm named c member => by
          rw [show (later.and rest).tcpEvents = later.tcpEvents ++ rest.tcpEvents from rfl, rest_,
            userCalls_append_callEvents, ← rest_] at member
          exact (List.mem_append.mp member).elim (left.unset nm named c) (then_.unset h nm new (left.named.trans named) c))
      have events : userCalls (first.and later).tcpEvents = userCalls first.tcpEvents ++ userCalls later.tcpEvents := by
        rw [show (first.and later).tcpEvents = first.tcpEvents ++ later.tcpEvents from rfl, later_, userCalls_append_callEvents]
      have fills := fills rest { then_ with
        places := by simpa only [Records.and_and] using then_.places
        unset := fun k nm other => then_.unset k nm fun is => other (has' is) }
      simp only [Records.and_and] at fills add options listen ⊢
      rw [events, is]
      exact .socket short one add options listen fills

end StackAccept
