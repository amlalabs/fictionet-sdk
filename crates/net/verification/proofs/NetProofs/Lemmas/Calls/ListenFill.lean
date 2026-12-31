import NetProofs.Lemmas.Calls.ListenJoined
import NetProofs.Lemmas.Calls.TcpNoRoom

/-! # The sockets that `listen` takes until it has its backlog

`Filled.run`: when the listener stops short of its backlog, no row is left that suits, or no name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {asked listener kept : sockets.listener.Listening}
  {back : Prop} {hs : List sockets.TcpHandle} {ss last : p.Sockets}

/-- The listener has the sockets `hs`, and their rows are those a listener should have taken. -/
structure Filled (n : NetOf p) (dev : p.D) (asked : sockets.listener.Listening) (hs : List sockets.TcpHandle) (ss : p.Sockets)
    (listener : sockets.listener.Listening) : Prop extends ListenSockets n dev asked False hs ss where
  is : listener = { asked with first := hs.head?, last := hs.getLast?, held := listener.held }
  held : listener.held.val = hs.length
  within : hs.length ≤ asked.backlog.val
  picked : TcpPicked n asked.buffers (hs.map (·.row.val))

/-- They are all sockets of the listener that `listen` answers. -/
theorem Filled.sockets (filled : Filled n dev asked hs ss listener) : SocketsOf (withSockets n ss) ⟨listener⟩ hs :=
  ⟨filled.nodup.of_map _, filled.held, congrArg (·.first) filled.is, congrArg (·.last) filled.is, filled.next⟩

/-- Where the memory is there from the start, a row suits still if it did before and is none of the listener's. -/
theorem ListenSockets.suits (held : ListenSockets n dev asked False hs ss) (start : Between (stateOf n dev) m)
    (keeps : p.tcp.AT_OPEN = ok false) {buffers : TcpBuffers} (r : Nat) :
    (TcpSuits (withSockets n ss) buffers r ↔ TcpSuits n buffers r ∧ r ∉ hs.map (·.row.val)) ∧
      (TcpSuits n buffers r → tcpMemoryOf (withSockets n ss) r = tcpMemoryOf n r) := by
  obtain ⟨was, now, read, readNow, -, length, each⟩ := held.entries
  have memory {e} (here : was.val[r]? = some e) : tcpMemoryOf (withSockets n ss) r = tcpMemoryOf n r := by
    obtain ⟨i, rfl⟩ := index_of here
    obtain ⟨_, slot⟩ := start.table.seated.row was read i e ((slice_getElem?_eq_val _ _).trans here)
    exact (held.passed.memory keeps i _ slot).2
  refine ⟨⟨?_, ?_⟩, fun ⟨es, e, again, here, _⟩ => memory (Library.ok_inj (read.symm.trans again) ▸ here)⟩
  · rintro ⟨es, e, again, here, free, more, suits⟩
    cases Library.ok_inj (readNow.symm.trans again)
    obtain ⟨old, there⟩ : ∃ old, was.val[r]? = some old :=
      ⟨_, List.getElem?_eq_getElem ((List.getElem?_eq_some_iff.mp here).1.trans_eq (length keeps))⟩
    have took := each r e here
    rw [there] at took
    unfold EntryTook at took
    split at took
    · exact nomatch free.symm.trans took.2.1
    · obtain ⟨state, -, number⟩ := took.resolve_right (·.1)
      rw [memory there] at suits
      exact ⟨⟨was, old, read, there, state.symm.trans free, number ▸ more, suits⟩, ‹_›⟩
  · rintro ⟨⟨es, old, again, there, free, more, suits⟩, away⟩
    cases Library.ok_inj (read.symm.trans again)
    obtain ⟨e, here⟩ : ∃ e, now.val[r]? = some e :=
      ⟨_, List.getElem?_eq_getElem ((List.getElem?_eq_some_iff.mp there).1.trans_eq (length keeps).symm)⟩
    have took := each r e here
    rw [there, EntryTook, ite_eq_right away] at took
    obtain ⟨state, -, number⟩ := took.resolve_right (·.1)
    rw [← memory there] at suits
    exact ⟨now, e, readNow, here, state.trans free, number ▸ more, suits⟩

/-- The next socket has the smallest row of those that are left. -/
private theorem Filled.picks (filled : Filled n dev asked hs ss listener) (start : Between (stateOf n dev) m) {row : Nat}
    (picked : TcpPicked (withSockets n ss) asked.buffers [row]) : TcpPicked n asked.buffers (hs.map (·.row.val) ++ [row]) := by
  intro keeps r mem
  have suits := filled.toListenSockets.suits start keeps (buffers := asked.buffers)
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨can, first⟩ := filled.picked keeps r mem
    exact ⟨can, fun other there away => first other there fun mem => away (List.mem_append_left _ mem)⟩
  · cases List.mem_singleton.mp mem
    obtain ⟨can, first⟩ := picked keeps row mem
    have old := ((suits row).1.mp can).1
    refine ⟨old, fun other there away => ?_⟩
    rw [List.mem_append, not_or] at away
    have less := first other ((suits other).1.mpr ⟨there, away.1⟩) away.2
    simpa only [(suits row).2 old, (suits other).2 there] using less

theorem Filled.run (filled : Filled n dev asked hs ss listener) (start : Between (stateOf n dev) m)
    (port : asked.«local».port ≠ 0#u16) (hop : asked.options.hop_limit ≠ some 0#u8)
    (run : FillRun p.tcp p.udp ss listener last kept) : ∃ hs, Filled n dev asked hs last kept ∧
      (kept.held < kept.backlog → NoNames (withSockets n last) ∨ ∀ r, TcpSuits n asked.buffers r → r ∈ hs.map (·.row.val)) := by
  induction run generalizing hs with
  | whole enough => exact ⟨hs, filled, fun short => (enough short).elim⟩
  | refused short fresh =>
    cases fresh with
    | noName none_ => exact ⟨hs, filled, fun _ => .inl none_⟩
    | full _ add =>
      obtain ⟨_, stands⟩ := filled.stands
      have sized := stands.table.seated.sized
      have buffers := congrArg (·.buffers) filled.is
      refine ⟨hs, { filled with
        toListenSockets := filled.pass (stands.step (.add add)).1 (stands.add_passed add) (add_tcp_refused_to stands.table add)
          fun _ _ row used => socketSet_add_tcp_others p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized row used add },
        fun _ => .inr fun r suits => ?_⟩
      obtain ⟨whether, is⟩ := p.storage.tcpMemory.atOpen
      cases whether with
      | true => exact (start.none_suits is r suits).elim
      | false =>
        by_contra away
        exact stands.no_room (n := withSockets n _) (buffers ▸ add) r
          ((filled.toListenSockets.suits start is r).1.mpr ⟨suits, away⟩)
  | @socket ss mid last table listener kept h held short fresh link one _ ih =>
    obtain ⟨_, stands⟩ := filled.stands
    have is := filled.is
    have held_ := filled.held
    generalize listener.held = count at *
    subst is
    have new := listen_fresh stands (by exact port) (by exact hop) fresh
    refine ih
      { toListenSockets := filled.join { new with } link
        is := by cases hs <;> simp [List.getLast?_cons]
        held := by simp [one, held_]
        within := by have : count.val < asked.backlog.val := short; rw [List.length_append, List.length_singleton]; omega
        picked := by simpa using filled.picks start new.picked }

end NetAccept
