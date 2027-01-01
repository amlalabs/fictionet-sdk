import StackProofs.Effect.AddTcp
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Glue.PollPublicNetListenerAdd

/-! # The ledger after a free row was named

`add_tcp` answering `Ok h` writes a new socket's entry at a free row. The ledger with `h` added (the text's
`.tcpAdd (.Ok h)`) is true of the new entries.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpRowTaken newTcpEntry)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {g : Program} {r : Records} {set : p.Sockets}

/-- The ledger with the socket `h`, whose row has the memory `memory`. -/
noncomputable def Program.withTcp (g : Program) (h : sockets.TcpHandle) (memory : TcpProtoSpec.HostCalls.RowPlaces) : Program :=
  { g.withoutTcp h with
    tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows, tcpMemory := put g.tcpMemory h memory }

theorem Program.withTcp_others {h : sockets.TcpHandle} (memory : TcpProtoSpec.HostCalls.RowPlaces) :
    Program.SameOthers h g (g.withTcp h memory) := by
  constructor <;> intro k ne <;> simp_all [Program.withTcp, Program.withoutTcp, put]

private theorem new_socket {h : sockets.TcpHandle} {generation : U32} {memory : TcpProtoSpec.HostCalls.RowPlaces} :
    TcpSocketOf set (g.withTcp h memory) h (newTcpEntry generation h.tag) := by
  obtain ⟨opened, listen, icmp, abandoned, room, follows, ack, stamps, nagle, hop, tos, algorithm, timeout, alive⟩ :=
    tcpEntry_empty_fields
  constructor <;> simp only [newTcpEntry, Program.withTcp, Program.withoutTcp, put, ↓reduceIte, opened, listen, icmp,
    abandoned, room, follows]
  · rfl
  · rfl
  · rfl
  · exact ⟨by simp [ack, newTcpOptions, wholeMs, ClockEnd.micros, U64.max_eq], stamps, nagle, hop, tos, algorithm, by rw [timeout]; rfl, by rw [alive]; rfl⟩
  · simp
  · exact fun some_ => (some_ rfl).elim

/-- The handle is new, its row is no held socket's, and the ledger with it is true of the new entries. -/
theorem TcpTableOf.named (table : TcpTableOf o s set g r) {h : sockets.TcpHandle}
    {last} {count : Usize} {entries final : Slice sockets.TcpEntry} {old : sockets.TcpEntry} {generation : U32}
    (taken : TcpRowTaken p.tcp set.tcp { set.tcp with entries := last, count } h entries final old generation)
    (memory : TcpProtoSpec.HostCalls.RowPlaces) :
    h ∉ g.tcps ∧ (∀ k ∈ g.tcps, k.row ≠ h.row) ∧
      TcpNamed { set with tcp := { set.tcp with entries := last, count } } h (newTcpEntry generation h.tag) ∧
      TcpTableOf o s { set with tcp := { set.tcp with entries := last, count } } (g.withTcp h memory) r := by
  have oldAt : TcpEntryAt set h.row old := (tcpEntryAt_iff taken.read).2 taken.was
  have newAt : TcpEntryAt { set with tcp := { set.tcp with entries := last, count } } h.row (newTcpEntry generation h.tag) :=
    (tcpEntryAt_iff taken.left).2 taken.now
  have others {row : U32} {e} (ne : row ≠ h.row) :
      TcpEntryAt { set with tcp := { set.tcp with entries := last, count } } row e ↔ TcpEntryAt set row e := by
    rw [tcpEntryAt_iff taken.left, tcpEntryAt_iff taken.read, taken.others _ fun same => ne (UScalar.eq_of_val_eq (by
      rw [← handleRow_val row, same, handleRow_val]))]
  have apart : ∀ k ∈ g.tcps, k.row ≠ h.row := by
    intro k held same
    obtain ⟨e, minted, at_, tag⟩ := (table.tcps k).1 held
    have named := (table.tcp k e ⟨minted, at_, tag⟩).named
    rw [same] at at_
    cases at_.unique oldAt
    cases taken.free.symm.trans named
  have fresh : h ∉ g.tcps := fun held => apart h held rfl
  have alike := Program.withTcp_others (g := g) (h := h) memory
  have unnamed : (g.withTcp h memory).nm h = none := by simp [Program.withTcp, Program.withoutTcp, put]
  have on_row {k e} (named : TcpNamed { set with tcp := { set.tcp with entries := last, count } } k e)
      (row : k.row = h.row) : k = h ∧ e = newTcpEntry generation h.tag := by
    obtain ⟨-, at_, tag⟩ := named
    rw [row] at at_
    obtain rfl := at_.unique newAt
    refine ⟨?_, rfl⟩
    cases k; cases h; simp_all [newTcpEntry]
  have off_row {k : sockets.TcpHandle} {e} (row : k.row ≠ h.row) :
      TcpNamed { set with tcp := { set.tcp with entries := last, count } } k e ↔ TcpNamed set k e :=
    and_congr_right fun _ => and_congr_left fun _ => others row
  refine ⟨fresh, apart, ⟨taken.tag, newAt, rfl⟩,
    { tcps := fun k => ?_
      tcpOnce := List.nodup_cons.mpr ⟨fresh, table.tcpOnce⟩
      unheld := fun k out => ?_
      tcp := fun k e named => ?_
      leaving := fun row e at_ left => ?_
      tcpRows := fun row e at_ => ?_
      over := fun {how} k nm is has => ?_
      shown := fun k => ?_
      ahead := fun k e nm named has => ?_
      runs := fun k nm has => ?_ }⟩
  · by_cases row : k.row = h.row
    · refine ⟨fun in_ => ?_, fun ⟨_, named⟩ => (on_row named row).1 ▸ List.mem_cons_self⟩
      obtain rfl := (List.mem_cons.mp in_).resolve_right fun held => apart k held row
      exact ⟨_, taken.tag, newAt, rfl⟩
    · rw [alike.tcps k fun is => row (is ▸ rfl), table.tcps k]
      exact exists_congr fun _ => (off_row row).symm
  · by_cases is : k = h
    · subst is; exact unnamed
    · exact (alike.nm k is).trans (table.unheld k (mt (alike.tcps k is).2 out))
  · by_cases row : k.row = h.row
    · obtain ⟨rfl, rfl⟩ := on_row named row
      exact new_socket
    · exact { (table.tcp k e ((off_row row).1 named)).others alike fun is => row (is ▸ rfl) with }
  · by_cases on : row = h.row
    · subst on
      cases at_.unique newAt
      cases left
    · obtain ⟨x, mem, is, had⟩ := table.leaving row e ((others on).1 at_) left
      exact ⟨x, alike.leaving x mem, is, had⟩
  · change _ = (h.row :: g.tcpRows).count row
    by_cases on : row = h.row
    · subst on
      cases at_.unique newAt
      rw [List.count_cons_self, ← table.tcpRows _ old oldAt]
      exact taken.grown
    · rw [List.count_cons_of_ne (Ne.symm on)]
      exact table.tcpRows row e ((others on).1 at_)
  · by_cases eq : k = h
    · subst eq; cases unnamed.symm.trans has
    · rw [alike.over k eq] at is
      rw [alike.nm k eq] at has
      exact table.over k nm is has
  · by_cases eq : k = h
    · simp [ShownWaits, Program.withTcp, Program.withoutTcp, put, eq]
    · rw [alike.nm k eq, alike.shown k eq]
      exact table.shown k
  · by_cases row : k.row = h.row
    · obtain ⟨rfl, -⟩ := on_row named row
      cases unnamed.symm.trans has
    · have eq : k ≠ h := fun is => row (is ▸ rfl)
      rw [alike.nm k eq] at has
      rw [alike.shown k eq]
      exact table.ahead k e nm ((off_row row).1 named) has
  · by_cases eq : k = h
    · subst eq; cases unnamed.symm.trans has
    · rw [alike.nm k eq] at has
      rw [alike.options k eq]
      exact table.runs k nm has

end StackAccept
