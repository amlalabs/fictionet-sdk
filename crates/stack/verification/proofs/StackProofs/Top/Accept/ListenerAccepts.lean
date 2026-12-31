import StackProofs.Top.Accept.AcceptPasses
import StackProofs.Top.Accept.ListenerFills

/-! # The law of `accept`

`ListenerAlong.accepts`: `accept` passes over sockets (`AcceptPasses.lean`), the socket it hands over leaves the list
(`ListenerAlong.unlinks`), and the listener is filled again (`ListenerFills.lean`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss mid last : p.Sockets} {began g : Program}
  {r more : Records} {step : Step} {h : sockets.TcpHandle} {listener less kept : sockets.listener.Listening}
  {before : Option sockets.TcpHandle}

/-- What comes after a write of which socket follows another. -/
private theorem ListenerOnward.after_write {on also linked linked' : sockets.TcpHandle → Prop} {a b c : p.Sockets}
    {told ended : Program} {rest : Records} (first : ListenerOnward s r on linked a b g told {})
    (then_ : ListenerOnward s r also linked' b c told ended rest) :
    ListenerOnward s r (fun h => on h ∨ also h) (fun h => linked h ∨ linked' h) a c g ended rest :=
  first.trans (rest := rest) (by rwa [Records.and_nothing])

/-- The socket `h`, which came after `before`, leaves the list. -/
theorem ListenerAlong.unlinks (along : ListenerAlong s n i began r step ss g more) (minted : h.tag ≠ 0#u64) (has : h ∈ g.tcps)
    (run : UnlinkRun p.tcp ss listener before h mid less) :
    ∃ held : Usize, listener.held.val = held.val + 1 ∧ less = leftBy g listener before h held ∧
      ListenerAlong s n i began r step mid (g.parted before h) more ∧
      ListenerOnward s (r.and more) (fun _ => False) (fun k => k = h ∨ before = some k) ss mid g (g.parted before h) {} := by
  cases run with
  | @left next alone table held follows ends linked one =>
    obtain ⟨_, _, stood⟩ := along.stands
    obtain ⟨slot, row⟩ : ∃ slot, sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok slot) := by
      obtain ⟨found, row⟩ := tcp_row_of_returns ss.tcp h
      cases found with
      | Ok slot => exact ⟨slot, row⟩
      | Err _ => exact (stood.with_.program.tcp_not_refused has row).elim
    obtain rfl : next = g.follows h := Library.ok_inj (follows.symm.trans (stood.with_.program.next_of minted row))
    have along₁ := along.linked (by nofun) ends
    have onward₁ := along.onward_linked ends
    refine ⟨held, one, by cases before <;> rfl, ?_⟩
    cases linked with
    | first => exact ⟨along₁, onward₁.mono (fun _ => id) fun _ is => .inr (.inl is)⟩
    | after run =>
      have tagged k (is : g.follows h = some k) := stood.with_.table.tagged.next_of (is ▸ follows)
      exact ⟨along₁.linked tagged run, (onward₁.after_write (along₁.onward_linked run)).mono (by simp) (by simp [eq_comm])⟩

private theorem Filled.events {told : Program} {later : Records}
    (filled : Filled s n i began r step mid last g more listener kept told later) :
    userCalls (more.and later).tcpEvents = userCalls more.tcpEvents ++ userCalls later.tcpEvents := by
  obtain ⟨_, is⟩ := filled.onward.events
  rw [show (more.and later).tcpEvents = more.tcpEvents ++ later.tcpEvents from rfl, is, userCalls_append_tcpHostEvents]

/-- What `accept` told, and what it was made of. -/
structure Accepted (s : Settings) (n : Nat) (i : p.Iface) (began g : Program) (r : Records) (step : Step) (ss last : p.Sockets)
    (listener kept : sockets.listener.Listening) (answer : core.result.Result (Option sockets.TcpHandle)
      sockets.listener.AcceptError) (told : Program) (later : Records) : Prop where
  stands : ListenerAlong s n i began r step last told later
  onward : ListenerOnward s r (fun h => h ∈ g.socketsOf listener ∨ h ∉ g.tcps) (listener.last = some ·) ss last g told later
  parts : ListenerParts s r (fun call => TakesPart listener call ∨ ListensPart listener.«local» call) g {} told later
  accepts : Accepts codeOffsets s (r.and later) step r (userCalls later.tcpEvents) g told listener kept answer

/-- **The law of `accept`.** The listener has a port and no hop limit of zero. `denies` says that the step has what the storage
refused, last of all that the run did. -/
theorem ListenerAlong.accepts (start : ListenerAlong s n i began r step ss g {}) (one : AtInterface i step) {answer}
    (run : AcceptRun p.tcp p.udp ss listener answer last kept) (minted : ∀ h, listener.first = some h → h.tag ≠ 0#u64)
    (port : listener.«local».port ≠ 0#u16) (hop : listener.options.hop_limit ≠ some 0#u8)
    (denies : ∀ asked what, TcpStorageDenies asked last.tcp what → step.denied what) :
    ∃ told later, Accepted s n i began g r step ss last listener kept answer told later := by
  have walk {mid answer} (made : MadeRun p.tcp p.udp listener.«local» ss none listener.first listener.held false answer mid) :=
    start.passes one made start rfl (fun _ _ => .inl ⟨.refl _, rfl⟩) minted
  -- What the walk was on is on the list.
  have onList {on : sockets.TcpHandle → Prop} {passed rest} (list : g.socketsOf listener = passed ++ rest)
      (within : ∀ h, on h → h ∈ passed) : ∀ h, on h → h ∈ g.socketsOf listener ∨ h ∉ g.tcps :=
    fun h is => .inl (list ▸ List.mem_append_left _ (within h is))
  cases run with
  | @refused why _ made =>
    obtain ⟨_, told, later, passed, rest, ready, done⟩ := walk made
    have onward := Records.and_nothing r ▸ done.onward
    refine ⟨told, later, done.stands, onward.mono (onList done.list fun h is => (done.within h is).1) nofun,
      done.parts.mono fun _ => .inr, passed, rest, _, [], told, ready, done.list, (List.append_nil _).symm, ?_, ?_⟩
    · have passes := done.passes (linked := fun _ => False) .refl ((Records.and_nothing _).symm ▸ done.stands)
        (fun _ _ => id : ∀ h ∈ passed, ¬ False)
      rw [Records.and_nothing] at passes
      exact passes
    · have ends := done.ends
      cases why
      · exact ⟨ends, rfl, rfl, rfl⟩
      · exact ⟨ends.1, by simpa using ends.2, rfl, rfl, rfl⟩
  | @none mid _ kept made fill =>
    obtain ⟨_, middle, first, passed, rest, ready, done⟩ := walk made
    obtain ⟨told, last_, filled⟩ := done.stands.fill fill port hop one fun asked what _ _ => denies asked what
    have onward := Records.and_nothing r ▸ done.onward
    have gone : ∀ h ∉ middle.tcps, h ∉ g.tcps := fun _ => by rw [done.tcps]; exact id
    refine ⟨told, first.and last_, filled.stands, (onward.trans filled.onward).mono ?_ fun _ is => .inr (is.resolve_left id),
      (done.parts.mono fun _ => .inr).trans (filled.parts.mono fun _ => .inl), passed, rest, _, _, middle, ready, done.list,
      filled.events,
      done.passes filled.onward filled.stands fun h here => not_not_intro (done.tcps ▸ done.has h here), done.ends.1,
      by simpa using done.ends.2, ?_⟩
    · exact fun h is => is.elim (onList done.list (fun h is => (done.within h is).1) h) fun new => .inr (gone h new)
    · have fills := filled.fills {} .nothing
      rw [Records.and_nothing] at fills
      exact fills
  | @client mid without _ less kept before h made unlink fill =>
    obtain ⟨_, middle, first, passed, rest, ready, done⟩ := walk made
    obtain ⟨head, rfl, tag, has, client⟩ := done.ends
    rw [Option.or_none] at unlink
    have has' : h ∈ middle.tcps := done.tcps.symm ▸ has
    obtain ⟨held, count, rfl, along, onward₁⟩ := done.stands.unlinks tag has' unlink
    obtain ⟨told, last_, filled⟩ := along.fill fill port hop one fun asked what _ _ => denies asked what
    have onward := Records.and_nothing r ▸ done.onward
    have rest_ := onward₁.after_write filled.onward
    refine ⟨told, first.and last_, filled.stands, (onward.trans rest_).mono ?_ ?_,
      ((done.parts.mono fun _ => .inr).linked _).trans (filled.parts.mono fun _ => .inl), passed, rest, _, _, middle, ready,
      done.list, filled.events,
      done.passes rest_ filled.stands fun k here => not_or.mpr ⟨id, not_not_intro (done.tcps ▸ done.has k here)⟩,
      head, has, client, held, count, ?_⟩
    · rintro k (is | ⟨⟨⟩⟩ | new)
      · exact onList done.list (fun h is => (done.within h is).1) k is
      · exact .inr fun old => new (done.tcps ▸ old)
    · have listed {k} (is : k ∈ passed ∨ k ∈ rest) : k ∈ g.socketsOf listener := by
        rw [show g.socketsOf listener = passed ++ rest from done.list]
        exact List.mem_append.mpr is
      rintro k (⟨⟨⟩⟩ | (rfl | is) | is)
      · exact .inl (.inl (listed (.inr (List.mem_of_mem_head? head))))
      · exact .inl (.inl (listed (.inl (List.mem_of_getLast? is))))
      · simp only [leftBy] at is
        split at is
        · exact .inl (.inl (listed (.inl (List.mem_of_getLast? is))))
        · exact .inr is
    · have fills := filled.fills {} .nothing
      rw [Records.and_nothing] at fills
      exact fills

end StackAccept
