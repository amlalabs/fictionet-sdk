import NetProofs.Lemmas.Calls.ListenSockets

/-! # A new socket joins those of its listener

The last socket names the new one, which names none yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (handleRow_val)
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {asked : sockets.listener.Listening} {hs : List sockets.TcpHandle}
  {ss mid : p.Sockets} {table : p.TcpTable} {h : sockets.TcpHandle}

/-- To write what comes after `last` changes nothing but that. -/
private structure Linked (n : NetOf p) (dev : p.D) (h : sockets.TcpHandle) (last : Option sockets.TcpHandle) (one two : p.Sockets) : Prop where
  stands : ∃ m, Between (stateOf (withSockets n two) dev) m
  passed : ∀ used, Passed used one two
  entries : TcpEntriesMetaEq p.tcp one.tcp two.tcp
  still : ∀ k slot, sockets.tcp.TcpSockets.row_of p.tcp one.tcp k = ok (.Ok slot) → TcpSocketStill p.tcp p.udp k one two
  next : ∀ k slot, sockets.tcp.TcpSockets.row_of p.tcp one.tcp k = ok (.Ok slot) → last = some k →
    sockets.tcp_calls.TcpSockets.next_of p.tcp two.tcp k = ok (some h)
  other : ∀ k slot, sockets.tcp.TcpSockets.row_of p.tcp one.tcp k = ok (.Ok slot) →
    (∀ l, last = some l → slot ≠ UScalar.cast .Usize l.row) →
    sockets.tcp_calls.TcpSockets.next_of p.tcp two.tcp k = sockets.tcp_calls.TcpSockets.next_of p.tcp one.tcp k

private theorem linked_after {last : Option sockets.TcpHandle} (stands : ∃ m, Between (stateOf (withSockets n mid) dev) m)
    (tag : h.tag ≠ 0#u64) (link : LinkedAfter p.tcp mid.tcp (some h) last table) : Linked n dev h last mid { mid with tcp := table } := by
  cases link with
  | first => exact ⟨stands, fun _ => .refl _ _, .refl _ _, fun _ _ _ => .refl _, nofun, fun _ _ _ _ => rfl⟩
  | after run =>
    obtain ⟨_, stands⟩ := stands
    have laws := p.storage.tcpLayer
    have entries := p.storage.tcpEntries
    have sized := stands.table.seated.sized
    obtain ⟨after, memory⟩ := stands.step (.next (fun k is => Option.some.inj is ▸ tag) run)
    exact
      { stands := after
        passed := fun _ => ⟨rfl, by rw [set_next_only run], by rw [set_next_only run],
          fun i _ => tcpSockets_set_next_frame entries i run, memory⟩
        entries := tcpSockets_set_next_metaEq entries run
        still := fun _ _ row => tcpSockets_set_next_still laws entries sized row run
        next := fun _ _ row is => tcpSockets_next_of_written entries (Option.some.inj is ▸ run) row
        other := fun _ _ row other => (tcpSockets_set_next_others (udp := p.udp) laws p.storage.tcpMemory entries sized row
          (fun _ found => by obtain ⟨_, _, -, rfl, -⟩ := tcpSockets_row_of_ok_iff.mp found; exact other _ rfl) run).next_of }

private theorem EntryTook.joined {rows : List Nat} {row r : Nat} {old mid new : sockets.TcpEntry}
    (took : EntryTook False rows r old mid) (away : row ∉ rows)
    (rel : if r = row then EntryTaken mid new else EntryStays mid new) : EntryTook False (rows ++ [row]) r old new := by
  by_cases own : r = row
  · subst own
    rw [ite_eq_left rfl] at rel
    rw [EntryTook, ite_eq_right away] at took
    exact (ite_eq_left (by simp)).mpr ((took.resolve_right (·.1)).taken rel)
  · rw [ite_eq_right own] at rel
    simpa only [EntryTook, List.mem_append, List.mem_singleton, own, or_false] using took.stays rel

theorem ListenSockets.join (held : ListenSockets n dev asked False hs ss) (fresh : FreshSocket n dev asked h ss mid)
    (link : LinkedAfter p.tcp mid.tcp (some h) hs.getLast? table) :
    ListenSockets n dev asked False (hs ++ [h]) { mid with tcp := table } := by
  have linked := linked_after fresh.stands fresh.listens.tag link
  have same k (mem : k ∈ hs) := fresh.others k _ (held.listens k mem).row (held.used mem)
  have row k (mem : k ∈ hs) := (same k mem).row_of.trans (held.listens k mem).row
  have apart k (mem : k ∈ hs) : k.row.val ≠ h.row.val := fun is => by
    obtain ⟨_, _, _, read, -, -, rel⟩ := fresh.entries.named fresh.listens.row
    obtain ⟨_, here, inUse⟩ := held.used mem _ read
    rw [slice_getElem?_eq_val, handleRow_val, is] at here
    rw [ite_eq_left rfl, here] at rel
    exact inUse rel.1
  have rows : (hs ++ [h]).map (·.row.val) = hs.map (·.row.val) ++ [h.row.val] := by simp
  have new : h.row.val ∉ hs.map (·.row.val) := fun mem => have ⟨k, mem, is⟩ := List.mem_map.mp mem; apart k mem is
  exact
    { stands := linked.stands
      passed := (held.passed.trans (fresh.passed.mono fun _ => held.still_used)).trans (linked.passed _)
      entries := by
        rw [rows]
        exact (held.entries.trans fresh.entries (fun _ _ _ _ took => took.joined new) fun _ _ _ read outside =>
          (EntryTook.of_stays (held.absent read outside) ⟨rfl, rfl, rfl⟩).joined new).stays linked.entries
            fun _ _ _ _ took => took.stays
      nodup := by rw [rows]; exact List.nodup_append.mpr ⟨held.nodup, List.nodup_singleton _, fun _ mem _ is same =>
        new (List.mem_singleton.mp is ▸ same ▸ mem)⟩
      listens := fun k mem => by
        rcases List.mem_append.mp mem with mem | mem
        · exact ((held.listens k mem).still (same k mem).toTcpSocketStill).still (linked.still k _ (row k mem))
        · cases List.mem_singleton.mp mem
          exact fresh.listens.still (linked.still h _ fresh.listens.row)
      next := fun i k here => by
        rcases lt_trichotomy i hs.length with less | rfl | more
        · rw [List.getElem?_append_left less] at here
          have mem := List.mem_of_getElem? here
          by_cases last : i + 1 = hs.length
          · rw [List.getElem?_append_right last.ge, last, Nat.sub_self]
            exact linked.next k _ (row k mem) (by rw [List.getLast?_eq_getElem?, ← last]; exact here)
          · rw [List.getElem?_append_left (by omega), ← held.next i k here, ← (same k mem).next_of]
            exact linked.other k _ (row k mem) fun l is =>
              held.apart here (List.getLast?_eq_getElem? ▸ is) (by omega)
        · rw [List.getElem?_append_right le_rfl, Nat.sub_self] at here
          cases here
          rw [List.getElem?_eq_none (by simp), ← fresh.alone]
          refine linked.other h _ fresh.listens.row fun l is same => apart l (List.mem_of_getLast? is) ?_
          simpa only [handleRow_val] using (congrArg (·.val) same).symm
        · rw [List.getElem?_eq_none (by simp; omega)] at here
          cases here }

end NetAccept
