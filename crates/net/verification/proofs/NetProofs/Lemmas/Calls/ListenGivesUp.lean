import NetProofs.Lemmas.Calls.ListenSockets
import StackProofs.Top.Glue.PollTcpListenerRemoved

/-! # The sockets that `listen` gives back when it can't have them all -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (handleRow_val)
open StackGlue.Poll StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {asked : sockets.listener.Listening} {hs : List sockets.TcpHandle}
  {ss last : p.Sockets} {table : p.TcpTable} {h : sockets.TcpHandle}

theorem ListenSockets.giving (held : ListenSockets n dev asked False hs ss) : ListenSockets n dev asked True hs ss :=
  { held with
    entries := held.entries.mono fun r old new took => by
      unfold EntryTook at took ⊢
      split at took
      · rwa [ite_eq_left ‹_›]
      · exact (ite_eq_right ‹_›).mpr (.inl (took.resolve_right (·.1))) }

/-- The first of the sockets is removed, and its row is free again. -/
private theorem ListenSockets.remove (held : ListenSockets n dev asked True (h :: hs) ss) {row : Usize}
    (stands_ : sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok row))
    (run : sockets.tcp.TcpSockets.remove p.tcp ss.tcp row = ok table) :
    ListenSockets n dev asked True hs { ss with tcp := table } ∧ table.host.generation = ss.tcp.host.generation := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have entries := p.storage.tcpEntries
  obtain ⟨_, stands⟩ := held.stands
  have listens := held.listens h List.mem_cons_self
  cases Library.ok_inj (stands_.symm.trans listens.row)
  have remove := remove_tcp_of_row (udp := p.udp) listens.row run
  obtain ⟨es, _, read, -⟩ := entries ss.tcp.entries
  obtain ⟨owed, number, es', read', length, each⟩ := socketSet_remove_tcp_listening stands.reached.tcpLive
    stands.table.toTcpRowsNumbered stands.table.ready.entries listens.tag listens.row listens.state remove read
  obtain ⟨after, stays⟩ := stands.step (.remove listens.tag remove)
  obtain ⟨gone, nodup⟩ := List.nodup_cons.mp held.nodup
  have others k (mem : k ∈ hs) : TcpSocketSame p.tcp p.udp k ss { ss with tcp := table } :=
    have mem' := List.mem_cons_of_mem _ mem
    socketSet_remove_tcp_others laws memory entries stands.table.seated.sized (held.listens k mem').row
      (fun _ found => by
        cases Library.ok_inj (listens.row.symm.trans found)
        obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
        exact held.apart (i := i + 1) (j := 0) here rfl nofun) remove
  refine ⟨
    { stands := after
      passed := held.passed.trans
        { onlyTcp := rfl
          clock := ((Kept.remove_tcp_leaves (.refl _)).of_run remove).clock
          owed
          others := fun i used => tcpSockets_remove_other laws memory entries (fun is => by
            obtain ⟨es, _, read, -⟩ := entries n.sockets.tcp.entries
            obtain ⟨_, here, inUse⟩ := used es read
            exact inUse ((held.free List.mem_cons_self).free read (is ▸ here))) run
          memory := stays }
      entries := held.entries.trans (second := fun r mid new => new.generation = mid.generation ∧
          if r = h.row.val then new.state = .Free else new.state = mid.state ∧ new.tag = mid.tag)
        ⟨es, es', read, read', length.ge, fun _ => length, fun r new here => ?_⟩ (fun r old mid new took rel => ?_)
        fun es r new read outside rel => ?_
      nodup
      listens := fun k mem => (held.listens k (List.mem_cons_of_mem _ mem)).still (others k mem).toTcpSocketStill
      next := fun i k here => (others k (List.mem_of_getElem? here)).next_of.trans (held.next (i + 1) k here) }, number⟩
  · obtain ⟨i, rfl⟩ := index_of here
    rw [← slice_getElem?_eq_val] at here ⊢
    obtain ⟨old, there⟩ := beside length.symm here
    obtain ⟨generation, rel⟩ := each i old new there here
    rw [there, Option.getD_some]
    exact ⟨generation, by simpa only [UScalar.eq_equiv, handleRow_val] using rel⟩
  · obtain ⟨number, rel⟩ := rel
    by_cases own : r = h.row.val
    · subst own
      rw [ite_eq_left rfl] at rel
      rw [EntryTook, ite_eq_left (by simp)] at took
      exact (ite_eq_right gone).mpr (.inr ⟨trivial, took.1, rel, number ▸ took.2.2⟩)
    · rw [ite_eq_right own] at rel
      simpa only [EntryTook, List.map_cons, List.mem_cons, own, false_or] using took.stays ⟨rel.1, rel.2, number⟩
  · have away := held.absent read outside
    rw [List.map_cons, List.mem_cons, not_or] at away
    rw [ite_eq_right away.1] at rel
    exact .of_stays away.2 ⟨rel.2.1, rel.2.2, rel.1⟩

theorem ListenSockets.give_up {left : Usize} {answer} (held : ListenSockets n dev asked True hs ss) (all : left.val = hs.length)
    (run : GiveUpRun p.tcp false ss hs.head? left answer last) :
    ListenSockets n dev asked True [] last ∧ last.tcp.host.generation = ss.tcp.host.generation := by
  generalize first : hs.head? = here at run
  generalize gently : false = kind at run
  induction run generalizing hs with
  | end_ over =>
    have none_ : hs = [] := over.elim (fun zero => List.length_eq_zero_iff.mp (all.symm.trans (congrArg _ zero)))
      fun none_ => List.head?_eq_none_iff.mp (first.trans none_)
    exact ⟨none_ ▸ held, rfl⟩
  | stale _ row =>
    exact nomatch Library.ok_inj (row.symm.trans (held.listens _ (List.mem_of_head? first)).row)
  | release _ gentle => cases gently.trans gentle
  | remove one row _ follows run _ ih =>
    obtain _ | ⟨h, hs⟩ := hs
    · cases first
    cases first
    obtain ⟨rest, number⟩ := held.remove row run
    obtain ⟨end_, same⟩ := ih rest (by simp only [List.length_cons] at all; omega)
      (by have := Library.ok_inj ((held.next 0 _ rfl).symm.trans follows); simpa [List.head?_eq_getElem?] using this)
    exact ⟨end_, same.trans number⟩

end NetAccept
