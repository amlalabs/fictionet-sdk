import Http1Satisfiable.Position
import Http1Satisfiable.Engine

/-!
# Steps the lower layer's inputs take

For every input `Next` lists, the spec has a move, and that move adds only
closing outputs to the transport FIFO, which the encoder takes in any state
(`stepOk_of_closeWrites`). Field lemmas for the transition helpers come first.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## Fields of the helpers -/

@[simp] theorem emit_server (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).server = s.server := rfl
@[simp] theorem emit_live (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).live = s.live := rfl
@[simp] theorem emit_read (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).read = s.read := rfl
@[simp] theorem emit_stopRequests (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).stopRequests = s.stopRequests := rfl
@[simp] theorem emit_pending (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).pending = s.pending := rfl
@[simp] theorem emit_transport (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).transport = s.transport ++ a := rfl
@[simp] theorem active_server (s : State) : (active s).server = s.server := rfl
@[simp] theorem active_live (s : State) : (active s).live = s.live := rfl
@[simp] theorem active_read (s : State) : (active s).read = s.read := rfl
@[simp] theorem active_stopRequests (s : State) : (active s).stopRequests = s.stopRequests := rfl
@[simp] theorem active_pending (s : State) : (active s).pending = s.pending := rfl
@[simp] theorem active_transport (s : State) : (active s).transport = s.transport := rfl
@[simp] theorem update_server (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).server = s.server := rfl
@[simp] theorem update_live (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).live = s.live := rfl
@[simp] theorem update_read (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).read = s.read := rfl
@[simp] theorem update_stopRequests (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).stopRequests = s.stopRequests := rfl
@[simp] theorem update_transport (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).transport = s.transport := rfl

theorem close_server (s : State) : (close s).server = s.server := by
  unfold close; dsimp only; split <;> rfl
theorem close_live (s : State) : (close s).live = false := by
  unfold close; dsimp only; split <;> rfl
theorem close_read (s : State) : (close s).read = .ended := by
  unfold close; dsimp only; split <;> rfl
theorem halfClose_server (s : State) : (halfClose s).server = s.server := rfl
theorem halfClose_live (s : State) : (halfClose s).live = s.live := rfl
theorem halfClose_read (s : State) : (halfClose s).read = .ended ∨ (halfClose s).read = .discard := by
  unfold halfClose emit; dsimp only; split <;> simp
theorem finishClosure_cases (s : State) : finishClosure s = close s ∨ finishClosure s = s := by
  unfold finishClosure; split
  · exact .inl rfl
  · exact .inr rfl
theorem finishClosure_server (s : State) : (finishClosure s).server = s.server := by
  rcases finishClosure_cases s with h | h <;> rw [h]; exact close_server s
theorem handOver_server (s : State) (h : Handoff) : (handOver s h).server = s.server := rfl
theorem handOver_live (s : State) (h : Handoff) : (handOver s h).live = false := rfl

/-- A state that reads nothing more as HTTP: draining, ended, or no longer live. -/
def Quiet (t : State) : Prop := t.read = .discard ∨ t.read = .ended ∨ t.live = false

theorem quiet_close (s : State) : Quiet (close s) := .inr (.inr (close_live s))
theorem quiet_halfClose (s : State) : Quiet (halfClose s) := by
  rcases halfClose_read s with h | h
  · exact .inr (.inl h)
  · exact .inl h
theorem quiet_finishClosure {s : State} (h : Quiet s) : Quiet (finishClosure s) := by
  rcases finishClosure_cases s with h' | h' <;> rw [h']
  · exact quiet_close s
  · exact h
theorem quiet_handOver (s : State) (h : Handoff) : Quiet (handOver s h) := .inr (.inr rfl)
theorem quiet_closing (s : State) : Quiet (finishClosure (halfClose s)) :=
  quiet_finishClosure (quiet_halfClose s)

/-! ## Closing writes of the helpers -/

theorem cw_congr {s u t : State} (h : CloseWrites s u) (he : t.transport = u.transport) :
    CloseWrites s t := by
  obtain ⟨k, a, e, hk, ha⟩ := h
  exact ⟨k, a, he.trans e, hk, ha⟩

theorem cw_cancel (s : State) : CloseWrites s (cancelRequests s) := by
  refine ⟨(cancelRequests s).transport, [], by simp, ?_, by simp⟩
  unfold cancelRequests; exact List.filter_sublist

theorem cw_close (s : State) : CloseWrites s (close s) := by
  unfold close
  dsimp only
  split
  · exact CloseWrites.append [.close] (by simp [Closing]) (by simp)
  · refine (cw_cancel s).trans (CloseWrites.append [.close] (by simp [Closing]) ?_)
    simp

theorem cw_halfClose (s : State) : CloseWrites s (halfClose s) := by
  unfold halfClose
  refine CloseWrites.append (if s.write == .ended then [] else [.halfClose]) ?_ (by simp)
  split <;> simp [Closing]

theorem cw_finishClosure (s : State) : CloseWrites s (finishClosure s) := by
  rcases finishClosure_cases s with h | h <;> rw [h]
  · exact cw_close s
  · exact CloseWrites.refl s

theorem cw_stopBody (s : State) : CloseWrites s (stopBody s) := by
  unfold stopBody
  dsimp only
  split
  · exact (cw_cancel s).trans (CloseWrites.append [.halfClose] (by simp [Closing]) (by simp))
  · exact cw_cancel s

theorem cw_emit (s : State) (u : List UserOut) : CloseWrites s (emit s [] u) :=
  CloseWrites.of_eq (by simp)

theorem cw_finishReceive (s : State) (rd : Receiving) (tr : List Field) :
    CloseWrites s (finishReceive s rd tr) := by
  unfold finishReceive
  dsimp only
  split
  · exact (CloseWrites.of_eq (by simp [update])).trans (cw_close _)
  · exact CloseWrites.of_eq (by simp [update])

theorem cw_failBody (s : State) (rd : Receiving) (x : Error) (st : Nat) :
    CloseWrites s (failBody s rd x st) := by
  unfold failBody
  split
  · exact CloseWrites.of_eq (by simp [update])
  · exact (cw_emit s _).trans (cw_close _)

theorem cw_with_read {s u : State} (h : CloseWrites s u) (r : ReadState) :
    CloseWrites s { u with read := r } := cw_congr h rfl

theorem cw_ite_stopBody {s u : State} (b : Bool) (h : u.transport = s.transport) :
    CloseWrites s (if b = true then stopBody u else u) := by
  split
  · exact (CloseWrites.of_eq h).trans (cw_stopBody u)
  · exact CloseWrites.of_eq h

theorem cw_receiveResponse (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) (persist : Bool) :
    CloseWrites s (receiveResponse cfg s e rest r kind persist) := by
  unfold receiveResponse
  dsimp only
  split
  · exact ((cw_ite_stopBody _ (by simp)).trans (cw_emit _ _)).trans (cw_finishReceive _ _ _)
  · exact cw_with_read ((cw_ite_stopBody _ (by simp)).trans (cw_emit _ _)) _

theorem cw_acceptUpgrade (s : State) (h : Handoff) : CloseWrites s (acceptUpgrade s h) := by
  unfold acceptUpgrade handOver
  dsimp only
  split <;> exact CloseWrites.of_eq (by simp)

theorem receiveInterim_transport (cfg : Config) (s : State) (e : Exchange) (r : Response)
    (d : Bool) : (receiveInterim cfg s e r d).transport = s.transport := by
  unfold receiveInterim
  dsimp only
  split
  · split
    · split <;> simp
    · simp
  · simp

theorem cw_receiveInterim (cfg : Config) (s : State) (e : Exchange) (r : Response) (d : Bool) :
    CloseWrites s (receiveInterim cfg s e r d) :=
  CloseWrites.of_eq (receiveInterim_transport cfg s e r d)

/-! ## Each offered input has a step -/

theorem persists_exists (v : Version) (fs : List Field) : ∃ keep, Persists v fs keep := by
  unfold Persists
  split
  · exact ⟨false, rfl⟩
  · split
    · exact ⟨true, rfl⟩
    · split
      · exact ⟨true, trivial⟩
      · exact ⟨false, rfl⟩

/-- A status the engine may send for each diagnosis (RFC 9112 2.2-8; RFC 9110 15). -/
def errStatus : Error → Nat
  | .lengthRequired => 411
  | .expectationFailed => 417
  | .methodTooLong | .unknownCoding => 501
  | .targetTooLong => 414
  | .contentTooLarge => 413
  | .redirect _ => 301
  | _ => 400

theorem errorStatus_exists (x : Error) : ∃ s, ErrorStatus x s :=
  ⟨errStatus x, by cases x <;> simp [ErrorStatus, errStatus]⟩

theorem move_step {cfg : Config} {facts : ApplicationFacts} {s t : State} {i : Input}
    (hl : s.live = true) (hm : Move cfg facts s i t) (hc : CloseWrites s t) :
    ∃ o t, Transition cfg facts s i o t ∧ CloseWrites s t :=
  ⟨.silent, t, .move s t i hl hm, hc⟩

/-- Every input `Next` lists has a step that adds only closing writes. -/
theorem next_step {cfg : Config} {facts : ApplicationFacts} {s : State} {w : Wire} {i : Input}
    (hinv : Inv s w) (hl : s.live = true) (hn : Next s w i) :
    ∃ o t, Transition cfg facts s i o t ∧ CloseWrites s t := by
  cases hn with
  | blank hr _ _ =>
    cases hs : s.server
    · exact move_step hl (.clientBlank s hs hr) (CloseWrites.of_eq rfl)
    · exact move_step hl (.serverBlank s hs hr) (CloseWrites.of_eq rfl)
  | requestHead r kind hs hr _ hc ht hk =>
    obtain ⟨p, hp⟩ := persists_exists r.version r.headers
    exact move_step hl (.serverHead s r kind p hs hr (hinv.stop hl hs hr) hc ht hp hk.1 hk.2.1 hk.2.2)
      (CloseWrites.of_eq (by simp [receiveRequest]))
  | rejectedRequest r kind x hs hr _ hk =>
    obtain ⟨p, hp⟩ := persists_exists r.version r.headers
    obtain ⟨st, hst⟩ := errorStatus_exists x
    exact move_step hl (.serverRejectedFramed s r kind x st p true hs hr (hinv.stop hl hs hr) hst hp
      (fun _ => rfl) hk.1 hk.2.1 hk.2.2) (CloseWrites.of_eq rfl)
  | serverRejected x m hs hr =>
    obtain ⟨st, hst⟩ := errorStatus_exists x
    exact move_step hl (.serverRejected s x m st hs hr (hinv.stop hl hs hr) hst) (CloseWrites.of_eq rfl)
  | responseHead e rest r kind hs hr _ hp _ hc ht hk =>
    rcases hk with ⟨hinf, h101, rfl⟩ | ⟨h101, rfl⟩ | ⟨hm, h200, h300, rfl⟩ | ⟨hinf, hk1, hk2, hcs⟩
    · refine move_step hl (.clientInterim s e rest r true hs hr hp hinf h101) ?_
      split
      · exact (CloseWrites.of_eq (by simp [receiveInterim_transport])).trans (cw_close _)
      · exact cw_receiveInterim _ _ _ _ _
    · by_cases hu : UpgradeReceived e r
      · exact move_step hl (.clientUpgrade s e rest r hs hr hp hu)
          ((CloseWrites.of_eq (by simp)).trans (cw_acceptUpgrade _ _))
      · exact move_step hl (.clientInvalidUpgrade s e rest r hs hr hp h101 hu)
          ((cw_emit _ _).trans (cw_close _))
    · exact move_step hl (.clientTunnel s e rest r .tunnel hs hr hp hm h200 h300 ⟨h200, h300, rfl⟩)
        (CloseWrites.of_eq (by simp [handOver]))
    · obtain ⟨p, hpp⟩ := persists_exists r.version r.headers
      exact move_step hl (.clientFinal s e rest r kind p hs hr hp hinf hk1 hk2 hcs hc ht hpp)
        (cw_receiveResponse _ _ _ _ _ _ _)
  | clientRejected e rest x m hs hr hp =>
    exact move_step hl (.clientRejected s e rest x m hs hr hp) ((cw_emit _ _).trans (cw_close _))
  | extra d hs hr hp =>
    exact move_step hl (.extra s d true hs hr hp) ((cw_emit _ _).trans (cw_close _))
  | eofHead c l hr =>
    cases hs : s.server
    · exact move_step hl (.clientEof s c l hs hr)
        ((CloseWrites.of_eq (by simp)).trans (cw_close _))
    · exact move_step hl (.serverEof s c l hs hr) (CloseWrites.of_eq rfl)
  | content rd d hr hcan _ =>
    exact move_step hl (.receiveData s rd d hr hcan) (CloseWrites.of_eq (by simp))
  | endBody rd t hr hcan _ =>
    exact move_step hl (.receiveEnd s rd t hr hcan)
      ((CloseWrites.of_eq rfl).trans (cw_finishReceive _ _ _))
  | broken rd x hr =>
    obtain ⟨st, hst⟩ := errorStatus_exists x
    exact move_step hl (.bodyFailure s rd x st hr hst) (cw_failBody _ _ _ _)
  | eofBody rd c hr =>
    have hib := hinv.body hl rd hr
    cases hs : s.server
    · cases hcd : closeDelimited rd.kind
      · exact move_step hl (.bodyEof s rd c false hr hcd) (cw_congr (cw_failBody _ _ _ _) rfl)
      · cases c
        · exact move_step hl (.closeBodyBroken s rd hs hr hcd)
            ((CloseWrites.of_eq rfl).trans (cw_failBody _ _ _ _))
        · exact move_step hl (.closeBodyEof s rd hs hr hcd)
            ((CloseWrites.of_eq (by simp)).trans (cw_close _))
    · obtain ⟨_, _, _, _, _, _, _, hcd⟩ := hib
      exact move_step hl (.bodyEof s rd c false hr (hcd hs)) (cw_congr (cw_failBody _ _ _ _) rfl)
  | discardContent d hr =>
    exact move_step hl (.discard s d hr) (CloseWrites.of_eq rfl)
  | discardEof c l hr =>
    exact move_step hl (.discardEof s c l hr) ((CloseWrites.of_eq rfl).trans (cw_finishClosure _))
  | pausedEof c l hr =>
    exact move_step hl (.pausedEof s c l hr) (CloseWrites.of_eq rfl)

end HttpSpec.Interface
