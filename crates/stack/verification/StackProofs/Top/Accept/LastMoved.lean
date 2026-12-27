import StackProofs.Acceptance.Late

/-! # The words of the first keep-alive and of what waits in the text, against TCP's

`lastMoved` of the text is the latest time of a segment sent or received or of a user call, so none is
after it. The text names a CLOSE call as TCP's rules do (`closeCall_eq`), and so what waits (`waits_in_tcp`). -/

open TcpProtoSpec

set_option autoImplicit false

namespace StackAccept

private theorem le_foldl_max {l : List Nat} {v a : Nat} (h : v ≤ a ∨ v ∈ l) : v ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using h
  | cons b l ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · exact .inl (by omega)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (by omega)
      · exact .inr h

private theorem foldl_max_le {l : List Nat} {a b : Nat} (first : a ≤ b) (each : ∀ v ∈ l, v ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact first
  | cons v l ih =>
    exact ih (Nat.max_le.mpr ⟨first, each v List.mem_cons_self⟩) fun u there => each u (List.mem_cons_of_mem v there)

variable {log : TcpEntries}

/-- A time that no segment and no user call is after is not before the time the connection last moved. -/
theorem lastMoved_le {b : Nat} (sent : ∀ x more, .sent x more ∈ log → x.t ≤ b)
    (received : ∀ x more, .received x more ∈ log → x.t ≤ b) (called : ∀ at_ call, .user at_ call ∈ log → at_ ≤ b) :
    lastMoved log ≤ b := by
  refine foldl_max_le (Nat.zero_le b) fun v inside => ?_
  obtain ⟨e, there, eq⟩ := List.mem_filterMap.mp inside
  cases e with
  | sent x more => exact Option.some.inj eq ▸ sent x more there
  | received x more => exact Option.some.inj eq ▸ received x more there
  | user at_ call => exact Option.some.inj eq ▸ called at_ call there
  | _ => cases eq

theorem sent_le_lastMoved {x : Tx} {more : SendMore} (there : .sent x more ∈ log) : x.t ≤ lastMoved log :=
  le_foldl_max (.inr (List.mem_filterMap.mpr ⟨_, there, rfl⟩))

theorem received_le_lastMoved {x : Rx} {more : RecvMore} (there : .received x more ∈ log) :
    x.t ≤ lastMoved log :=
  le_foldl_max (.inr (List.mem_filterMap.mpr ⟨_, there, rfl⟩))

theorem user_le_lastMoved {at_ : Nat} {call : TcpProtoSpec.UserCall} (there : .user at_ call ∈ log) : at_ ≤ lastMoved log :=
  le_foldl_max (.inr (List.mem_filterMap.mpr ⟨_, there, rfl⟩))

/-- The text names a CLOSE call as TCP's rules do. -/
theorem closeCall_eq : (fun e : Entry fictionet_interface_datagrams.IcmpMessage =>
    match e with | .user _ .close => true | _ => false) = Entry.closeCall :=
  funext fun e => by cases e with | user _ call => cases call <;> rfl | _ => rfl

theorem waits_in_tcp {a : Agreed} (waits : Waits a log) : established a (proj log) = true ∧
    (sndState a (proj log)).una = (sndState a (proj log)).nxt ∧
      (0 < queued a log ∨ (log.any Entry.closeCall = true ∧ ourFinSeq (proj log) = none)) :=
  ⟨waits.1, waits.2.1, waits.2.2.imp_right fun fin => ⟨closeCall_eq ▸ fin.1, fin.2⟩⟩

end StackAccept
