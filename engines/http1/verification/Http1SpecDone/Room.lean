import Http1Satisfiable.Octets

/-! RFC 9112 8-9: terminal receive events need descriptor room, but carry no
content octets. These bounds complement the head and content room theorems. -/

namespace HttpSpec.SpecDone

open HttpSpec.Interface

set_option autoImplicit false

/-- Finishing a graceful close adds at most the final closure notifications. -/
theorem grows_finishClosure (s : State) : Grows s (finishClosure s) 2 1 := by
  unfold finishClosure
  split
  · exact grows_close s
  · exact (Grows.refl s).mono (by omega) (by omega)

/-- A failed body adds at most its diagnosis, incompleteness, recovery and
closure notifications. A server retains its ordered error response instead. -/
theorem grows_failBody (s : State) (rd : Receiving) (reason : Error) (status : Nat) :
    Grows s (failBody s rd reason status) 4 1 := by
  unfold failBody
  split
  · exact Grows.emit_after (u := 4) (x := 1) (u1 := 0) (x1 := 0)
      (by simp) (by simp) (by simp [UserOut.octets]) (by simp)
      ((Grows.refl s).same rfl rfl (by simp [update]))
  · refine Grows.after (grows_close _) (grows_emit s (u := 2) (x := 0) ?_ (by simp) ?_ (by simp))
      (by omega) (by omega)
    · split <;> simp
    · split <;> simp [UserOut.octets]

/-- A timer can append at most one body-producer notification. -/
theorem grows_tick (s : State) (elapsed : Nat) : Grows s (tick s elapsed) 1 0 := by
  unfold tick
  dsimp only
  split
  · split
    · split
      · exact Grows.emit_after (u := 1) (x := 0) (u1 := 0) (x1 := 0)
          (by simp) (by simp) (by simp [UserOut.octets]) (by simp)
          ((Grows.refl s).same rfl rfl (Nat.le_refl _))
      · exact ((Grows.refl s).mono (by omega) (by omega)).same rfl rfl (Nat.le_refl _)
    · exact ((Grows.refl s).mono (by omega) (by omega)).same rfl rfl (Nat.le_refl _)
  · exact ((Grows.refl s).mono (by omega) (by omega)).same rfl rfl (Nat.le_refl _)

/-- The non-content receive events whose effects fit the descriptor reserve. -/
def terminalInput : Input → Bool
  | .endBody _ | .brokenBody _ | .eof _ _ | .blank => true
  | _ => false

/-- Terminal receive events have room when the output queues are drained and
one pending slot remains. The slot covers the optional error for a truncated
request head; a client EOF reports every outstanding request. -/
theorem terminal_room {cfg : Config} {facts : ApplicationFacts} {s : State} {i : Input}
    (hi : terminalInput i = true) (hf : QueueFits cfg s)
    (hu : s.user = []) (hx : s.transport = [])
    (hp : s.pending.length < cfg.queues.pending) : InputRoom cfg facts s i := by
  have huser := cfg.queues.userRoom
  have hpend := cfg.queues.pendingRoom
  have hwire := cfg.queues.transportRoom
  have h4 : s.user.length + 4 ≤ cfg.queues.user := by rw [hu]; simp only [List.length_nil]; omega
  have h1 : s.transport.length + 1 ≤ cfg.queues.transport := by rw [hx]; simp only [List.length_nil]; omega
  intro o t ht
  obtain ⟨_, _, hm⟩ := transition_move ht (by rintro rfl; cases hi) (by rintro rfl; cases hi)
  cases hm
  case serverBlank => exact hf
  case clientBlank => exact hf
  case receiveEnd =>
    exact Grows.fits ((grows_finishReceive (active s) _ _).mono (by omega) (by omega)) hf h4 h1
  case receiveEndSelected =>
    exact Grows.fits ((grows_finishReceive (active s) _ _).mono (by omega) (by omega)) hf h4 h1
  case bodyFailure => exact Grows.fits (grows_failBody s _ _ _) hf h4 h1
  case serverEof => exact hf
  case serverPartialError =>
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
      hf.2.1, hf.2.2.1, hf.2.2.2⟩
  case bodyEof =>
    exact Grows.fits ((grows_failBody s _ _ _).same rfl rfl (Nat.le_refl _)) hf h4 h1
  case serverBodyEofWithoutError =>
    refine Grows.fits (Grows.emit_after (u := 4) (x := 1) (u1 := 0) (x1 := 0)
      (by simp) (by simp) (by simp [UserOut.octets]) (by simp)
      ((Grows.refl s).same rfl rfl (List.length_filter_le _ _))) hf h4 h1
  case closeBodyEof =>
    exact Grows.fits (Grows.after (grows_close _)
      (grows_emit { s with peerEnded := true, read := .ended }
        (wire := []) (user := [.endMessage _ []]) (u := 1) (x := 0)
        (by simp) (by simp) (by simp [UserOut.octets]) (by simp))
      (by omega) (by omega)) hf h4 h1
  case closeBodyBroken =>
    exact Grows.fits (grows_failBody { s with peerEnded := true } _ _ _) hf h4 h1
  case discardEof =>
    exact Grows.fits ((grows_finishClosure { s with read := .ended, peerEnded := true }).mono
      (by omega) (by omega)) hf h4 h1
  case pausedEof => exact hf
  case clientEof =>
    refine Grows.fits (Grows.after (u := s.pending.length + 2) (x := 1) (grows_close _)
      (Grows.emit_after (b := { s with peerEnded := true }) (wire := [])
        (user := s.pending.map (fun e => .error e.number .incomplete))
        (u1 := 0) (x1 := 0) (u := s.pending.length) (x := 0) ?_ (by simp) ?_ (by simp)
        ((Grows.refl s).same rfl rfl (Nat.le_refl _))) ?_ ?_) hf ?_ h1
    · simp
    · simp only [List.map_map, Function.comp_def, UserOut.octets]
      have zero (xs : List Exchange) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
        induction xs <;> simp_all
      exact zero _
    · omega
    · omega
    · rw [hu]; simp only [List.length_nil]; omega
  all_goals cases hi

#print axioms terminal_room
#print axioms grows_tick

end HttpSpec.SpecDone
