import StackProofs.Top.Accept.TellsOne

/-! # The rows a call told the program of

The program learns of a new row of TCP only when a socket is opened on it, and that row is one of the table's places
(`TellsOne.tcpRows`). Its other sockets keep the memory they have. A place is taken after the call only when it was before,
or when the call opened a socket on it (`TcpRowsGiven`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The rows the program was given: those of its sockets, of the connections it left, and those of before. -/
def Program.tcpGiven (g : Program) : List U32 := g.tcps.map (·.row) ++ g.leaving.map (·.1) ++ g.tcpRows

/-- Since `g`, the program was given the rows `new`, and no other place got taken. -/
structure TcpRowsGiven (g told : Program) (new : List U32) : Prop where
  rows : told.tcpRows = new ++ g.tcpRows
  taken : ∀ row, TcpPlaceTaken told row → TcpPlaceTaken g row ∨ row ∈ new

/-- `told` has no row that `g` did not have but places of the table, and a socket is new, with memory that a new one may
have, or it keeps its own. -/
structure TcpRowsTold (s : Settings) (r : Records) (asked : Option sockets.layout.TcpBuffers) (g told : Program) : Prop where
  rows : ∀ row ∈ told.tcpGiven, row ∈ g.tcpGiven ∨ row.val < tcpPlacesNow s r
  memory : ∀ h ∈ told.tcps, h ∈ g.tcps ∧ told.tcpMemory h = g.tcpMemory h ∨
    h ∉ g.tcps ∧ ∃ buffers, asked = some buffers ∧ TcpMemoryAt s r h.row buffers (told.tcpMemory h)
  opened : ∃ new, TcpRowsGiven g told new

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program}
  {asked : Option sockets.layout.TcpBuffers}

/-- The program has the same sockets, on the same memory. -/
theorem TcpRowsTold.same (tcps : told.tcps = g.tcps) (leaving : told.leaving = g.leaving) (rows : told.tcpRows = g.tcpRows)
    (memory : told.tcpMemory = g.tcpMemory) : TcpRowsTold s r asked g told where
  rows _ has := .inl (by simpa only [Program.tcpGiven, tcps, leaving, rows] using has)
  memory h has := .inl ⟨tcps ▸ has, by rw [memory]⟩
  opened := ⟨[], rows, fun row has => .inl (by simpa only [TcpPlaceTaken, tcps, leaving, rows] using has)⟩

/-- It gave a socket up. -/
theorem TcpRowsTold.without {h : sockets.TcpHandle} (had : h ∈ g.tcps) : TcpRowsTold s r asked g (g.withoutTcp h) where
  rows row has := by
    refine .inl ?_
    simp only [Program.tcpGiven, Program.withoutTcp, List.mem_append, List.mem_map, List.mem_filter, Option.mem_toList,
      Option.map_eq_some_iff] at has ⊢
    rcases has with (⟨k, ⟨mine, -⟩, is⟩ | ⟨_, left | ⟨_, -, rfl⟩, is⟩) | old
    · exact .inl (.inl ⟨k, mine, is⟩)
    · exact .inl (.inr ⟨_, left, is⟩)
    · exact .inl (.inl ⟨h, had, is⟩)
    · exact .inr old
  memory k has := .inl ⟨(List.mem_filter.mp has).1, rfl⟩
  opened := by
    refine ⟨[], rfl, fun row has => .inl ?_⟩
    rcases has with ⟨k, mine, is⟩ | ⟨x, left, is⟩ | spent
    · exact .inl ⟨k, (List.mem_filter.mp mine).1, is⟩
    · rcases List.mem_append.mp left with old | new
      · exact .inr (.inl ⟨x, old, is⟩)
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp new)
        exact .inl ⟨h, had, is⟩
    · exact .inr (.inr spent)

/-- It has the new socket `h`. -/
theorem TcpRowsTold.added {h : sockets.TcpHandle} (fresh : h ∉ g.tcps) (inside : h.row.val < tcpPlacesNow s r)
    {buffers : sockets.layout.TcpBuffers}
    (memory : TcpMemoryAt s r h.row buffers (told.tcpMemory h)) (tcps : told.tcps = h :: g.tcps)
    (leaving : ∀ x ∈ told.leaving, x ∈ g.leaving ∨ x.1 = h.row) (rows : told.tcpRows = h.row :: g.tcpRows)
    (others : ∀ k ≠ h, told.tcpMemory k = g.tcpMemory k) : TcpRowsTold s r (some buffers) g told where
  rows row has := by
    simp only [Program.tcpGiven, tcps, rows, List.mem_append, List.mem_map, List.mem_cons] at has ⊢
    rcases has with (⟨k, rfl | mine, rfl⟩ | ⟨x, left, rfl⟩) | rfl | old
    · exact .inr inside
    · exact .inl (.inl (.inl ⟨k, mine, rfl⟩))
    · exact (leaving x left).imp (fun old => .inl (.inr ⟨x, old, rfl⟩)) (fun is : x.1 = h.row => is ▸ inside)
    · exact .inr inside
    · exact .inl (.inr old)
  memory k has := by
    rcases List.mem_cons.mp (tcps ▸ has) with rfl | old
    · exact .inr ⟨fresh, _, rfl, memory⟩
    · exact .inl ⟨old, others k fun is => fresh (is ▸ old)⟩
  opened := by
    refine ⟨[h.row], rows, fun row has => or_iff_not_imp_right.mpr fun other => ?_⟩
    have other : h.row ≠ row := fun is => other (List.mem_singleton.mpr is.symm)
    rcases has with ⟨k, mine, is⟩ | ⟨x, left, is⟩ | spent
    · exact .inl ⟨k, (List.mem_cons.mp (tcps ▸ mine)).resolve_left fun new => other ((congrArg _ new.symm).trans is), is⟩
    · exact .inr (.inl ⟨x, (leaving x left).resolve_right fun new => other (new.symm.trans is), is⟩)
    · exact .inr (.inr (by rwa [rows, List.count_cons_of_ne other] at spent))

theorem TellsOne.tcpRows {step : Step} (tells : TellsOne o s r more g told step) :
    TcpRowsTold s (r.and more) (tcpBuffersAsked step.call) g told := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface
  cases call <;> try (obtain rfl := interface rfl; exact .same rfl rfl rfl rfl)
  case tcpAdd _ answer => cases answer with
    | Err _ => exact tcp.2.1 ▸ .same rfl rfl rfl rfl
    | Ok h =>
      obtain ⟨-, fresh, -, inside, memory, brings, rfl⟩ := tcp
      refine .added fresh inside (by simpa [put] using brings) rfl (fun x left => ?_) rfl fun k ne => by simp [put, ne]
      refine (List.mem_append.mp left).imp_right fun new => ?_
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp new)
      rfl
  case tcpRelease h answer => cases answer with
    | Ok _ => exact tcp.2.1 ▸ .without tcp.1
    | Err _ => exact tcp.2.2 ▸ .same rfl rfl rfl rfl
  case tcpRemove h answer => cases answer with
    | Ok _ => exact tcp.2.2 ▸ .without tcp.1
    | Err _ => exact tcp.2.2 ▸ .same rfl rfl rfl rfl
  case tcpClose h answer => cases answer <;> apply TcpRowsTold.same <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tcp udp
      apply TcpRowsTold.same <;> grind [Program.opened, Program.ending, Program.withoutUdp]

end StackAccept
