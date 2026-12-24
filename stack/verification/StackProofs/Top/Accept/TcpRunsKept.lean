import StackProofs.Top.Accept.ProgramOfTcpTable
import StackProofs.Top.Accept.TcpRunsWith

/-! # The options of the other connections, over the host calls of one TCP call

A TCP call sets options on the connection of its own row only, so every other connection runs with the
options it had. Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- Calls that set nothing on `nm` leave the options it runs with. -/
theorem RunsWith.and_calls {prior calls : List UserCall} {nm : TcpName} {options : sockets.tcp.TcpOptions}
    (runs : RunsWith prior nm options) (none_ : NoSetOn nm calls) : RunsWith (prior ++ calls) nm options where
  ackDelay := by rw [settingNow_append, none_.settingNow]; exact runs.ackDelay
  timestamps := by rw [settingNow_append, none_.settingNow]; exact runs.timestamps
  nagle := by rw [settingNow_append, none_.settingNow]; exact runs.nagle
  hopLimit := by rw [settingNow_append, none_.settingNow]; exact runs.hopLimit
  tos := by rw [settingNow_append, none_.settingNow]; exact runs.tos
  cubic := by rw [settingNow_append, none_.settingNow]; exact runs.cubic
  userTimeout := by rw [settingNow_append, none_.settingNow]; exact runs.userTimeout
  keepAlive := by rw [settingNow_append, none_.settingNow]; exact runs.keepAlive

/-- Host calls with no SET on `nm` are user calls with none. -/
theorem noSetOn_hostCalls {nm : TcpName} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (none_ : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n ≠ nm) :
    NoSetOn nm (userCalls (tcpHostEvents calls)) := by
  induction calls with
  | nil => intro _ mem; cases mem
  | cons head rest ih =>
    have tail := ih fun c mem => none_ c (List.mem_cons_of_mem _ mem)
    have first := none_ head (List.mem_cons_self ..)
    obtain ⟨asked, answer⟩ := head
    rcases asked with ⟨call, data⟩ | asked
    · rcases answer with ⟨answer, out⟩ | answer
      · intro c mem setting
        rw [userCalls_tcpHostEvents_cons_inl] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · constructor <;> intro is <;> cases call <;> cases answer <;> simp [userCallOf] at is <;>
            exact first _ _ _ rfl (by simp_all)
        · exact tail c mem setting
      · intro c mem setting
        rcases List.mem_cons.mp (show c ∈ UserCall.unanswered call :: userCalls (tcpHostEvents rest) from mem) with
          rfl | mem
        · exact ⟨nofun, nofun⟩
        · exact tail c mem setting
    · exact tail

variable {o : Offsets} {s : Settings} {set : p.Sockets} {g : Program} {r : Records}

/-- A handle with a connection is held, and its connection is on its row. -/
theorem TcpTableOf.name_row (table : TcpTableOf o s set g r) {h : sockets.TcpHandle} {nm : TcpName}
    (has : g.nm h = some nm) : h ∈ g.tcps ∧ nm.row = UScalar.cast .Usize h.row := by
  have held : h ∈ g.tcps := by
    by_contra not_
    rw [table.unheld h not_] at has; cases has
  obtain ⟨e, named⟩ := (table.tcps h).mp held
  have is := (table.tcp h e named).nm
  rw [has] at is
  cases opened : e.opened with
  | none => rw [opened] at is; cases is
  | some generation => rw [opened] at is; cases Option.some.inj is; exact ⟨held, rfl⟩

/-- Two handles the program holds are on two rows. -/
theorem TcpTableOf.rows_apart (table : TcpTableOf o s set g r) {h k : sockets.TcpHandle}
    (held : h ∈ g.tcps) (held' : k ∈ g.tcps) (ne : k ≠ h) : k.row ≠ h.row := by
  intro same
  obtain ⟨e, -, ⟨es, read, here⟩, tag⟩ := (table.tcps h).mp held
  obtain ⟨e', -, ⟨es', read', here'⟩, tag'⟩ := (table.tcps k).mp held'
  obtain rfl := Library.ok_inj (read.symm.trans read')
  rw [same] at here'
  obtain rfl := Option.some.inj (here.symm.trans here')
  apply ne
  cases h; cases k
  simp_all

/-- The connection of another handle is not on the row of `h`. -/
theorem TcpTableOf.others_apart (table : TcpTableOf o s set g r) {h k : sockets.TcpHandle} (held : h ∈ g.tcps)
    (ne : k ≠ h) {nm : TcpName} (has : g.nm k = some nm) : nm.row ≠ UScalar.cast .Usize h.row := fun same => by
  obtain ⟨heldK, rowK⟩ := table.name_row has
  refine table.rows_apart held heldK ne (UScalar.eq_of_val_eq ?_)
  rw [← handleRow_val k.row, ← handleRow_val h.row, ← rowK, same]

/-- After a call that set options on the row of `h` alone, every connection runs with the options of its
socket, when that of `h` does. -/
theorem TcpTableOf.runs_after (table : TcpTableOf o s set g r) {g' : Program} {r' : Records}
    {h : sockets.TcpHandle} (held : h ∈ g.tcps) {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (sets : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = UScalar.cast .Usize h.row)
    (others : ∀ k, k ≠ h → g'.nm k = g.nm k ∧ g'.options k = g.options k)
    (here : ∀ nm, g'.nm h = some nm → RunsWith (userCalls r'.tcpEvents) nm (g'.options h)) :
    ∀ k nm, g'.nm k = some nm → RunsWith (userCalls r'.tcpEvents) nm (g'.options k) := by
  intro k nm has
  by_cases eq : k = h
  · subst eq; exact here nm has
  rw [(others k eq).1] at has
  rw [(others k eq).2, events, userCalls_append_tcpHostEvents]
  refine (table.runs k nm has).and_calls (noSetOn_hostCalls ?_)
  rintro c mem _ setting data is rfl
  exact table.others_apart held eq has (sets c mem _ setting data is)

#print axioms TcpTableOf.runs_after

end StackAccept
