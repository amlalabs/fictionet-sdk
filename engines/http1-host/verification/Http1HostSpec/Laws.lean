import Http1HostSpec

/-! # The HTTP/1.1 host keeps its laws (`Http1HostSpec.laws`)

Every move of the host changes its trace only by recording what it took or
gave, and keeps `Kept`: the slots, each row a reachable state of its role's
HTTP/1.1 machine (by `Http1Machine.laws`), and what waits to go up or down
is what the host may give. So every event given up is promised and every
call given down is a byte-stream command through `callOf`. -/

namespace Http1HostSpec

open Machines

variable {ε : Type} (cfg : Config ε)

/-! ## Slots -/

theorem row_mem {a : State ε} {i : Nat} {r : Row ε} (h : a.row i = some r) : some r ∈ a.rows := by
  unfold State.row at h
  cases e : a.rows[i]? with
  | none => simp [e] at h
  | some s =>
    simp only [e, Option.join_some] at h
    subst h
    exact List.mem_of_getElem? e

variable {cfg}

theorem Kept.setRow {a : State ε} (k : Kept cfg a) (i : Nat) {s : Option (Row ε)}
    (hs : ∀ r, s = some r → (connSpec cfg r.role).Inv r.conn) : Kept cfg (a.setRow i s) where
  rows := by simp [State.setRow, k.rows]
  conns := fun r m => by
    rcases List.mem_or_eq_of_mem_set m with m | e
    · exact k.conns r m
    · exact hs r e.symm
  parked := k.parked
  told := k.told
  order := k.order

/-- A row moved by its machine's step, give or pull, still in its slot. -/
theorem Kept.moved {a : State ε} (k : Kept cfg a) (i : Nat) {r : Row ε}
    (h : a.row i = some r) {r' : Row ε} (role : r'.role = r.role)
    (inv : (connSpec cfg r.role).Inv r.conn → (connSpec cfg r.role).Inv r'.conn) :
    Kept cfg (a.setRow i (some r')) :=
  k.setRow i (fun _ e => by
    cases e
    rw [role]
    exact inv (k.conns r (row_mem h)))

theorem Kept.parkRow {a : State ε} (k : Kept cfg a) (p : Option Parked)
    (hp : ∀ e, p = some (.up e) → Promised cfg e) : Kept cfg { a with parked := p } :=
  { k with parked := hp }

/-- A move that changes no trace and keeps `Kept`. -/
abbrev Moves (b a : State ε) : Prop := a.trace = b.trace ∧ (Kept cfg b → Kept cfg a)

theorem Moves.refl (a : State ε) : Moves (cfg := cfg) a a := ⟨rfl, id⟩

theorem Moves.trans {a b c : State ε} (h₁ : Moves (cfg := cfg) a b) (h₂ : Moves (cfg := cfg) b c) :
    Moves (cfg := cfg) a c :=
  ⟨h₂.1.trans h₁.1, fun k => h₂.2 (h₁.2 k)⟩

/-- A first move to `c`, then the moves `h` from `c`. `h` comes first so
that it fixes `c`. -/
theorem Moves.of {b c a : State ε} (h : Moves (cfg := cfg) c a) (k : Kept cfg b → Kept cfg c)
    (t : c.trace = b.trace) : Moves (cfg := cfg) b a :=
  Moves.trans ⟨t, k⟩ h

/-! ## Each move -/

theorem after_moves {b a : State ε} {j : Nat} (h : After cfg b j a) : Moves (cfg := cfg) b a := by
  cases h with
  | keep => exact Moves.refl _
  | remove => exact ⟨rfl, fun k => k.setRow _ (fun _ e => by cases e)⟩

theorem rowBelow_moves {b a : State ε} {i : Nat} {now : Aeneas.Std.U64} {xs : List StreamEvent}
    (h : RowBelow cfg b i now xs a) : Moves (cfg := cfg) b a := by
  cases h with
  | missing => exact Moves.refl _
  | step hr t af =>
    exact Moves.of (after_moves af) (fun k => k.moved _ hr rfl
      (fun inv => (Http1Machine.laws _).inv_takeBelow inv t)) rfl

theorem service_moves {now : Aeneas.Std.U64} {i : Nat} {b a : State ε} {did : Bool}
    (h : Service cfg now i b did a) : Moves (cfg := cfg) b a := by
  induction h with
  | done => exact Moves.refl _
  | skip _ _ _ ih => exact ih
  | wake _ _ s _ ih => exact (rowBelow_moves s).trans ih

theorem deliver_moves {b a : State ε} {now : Aeneas.Std.U64} {did : Bool} (h : Deliver cfg b now did a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | stay => exact Moves.refl _
  | gone => exact ⟨rfl, fun k => k.parkRow _ (fun _ e => by cases e)⟩
  | handed p hr ph af =>
    exact Moves.of (after_moves af) (fun k => k.parkRow _ (fun _ e => by cases e; trivial)) rfl
  | @http i e _ _ p hr ph room rb =>
    have m := Moves.of (rowBelow_moves rb) (fun k => k.parkRow none (fun _ e => by cases e)) rfl
    refine ⟨m.1, fun k => (m.2 k).parkRow _ (fun x hx => ?_)⟩
    cases s : (split cfg.segment e).2 <;> simp [s] at hx

theorem drain_moves {b a : State ε} {now : Aeneas.Std.U64} {did : Bool} (h : Drain cfg b now did a) :
    Moves (cfg := cfg) b a := by
  induction h with
  | stop => exact Moves.refl _
  | more d _ ih => exact (deliver_moves d).trans ih

theorem make_moves {b a : State ε} {pair : SocketPair} {role : Role} {j : Option Nat}
    (h : Make cfg b pair role j a) : Moves (cfg := cfg) b a := by
  cases h with
  | full => exact Moves.refl _
  | made v af =>
    exact Moves.of (after_moves af) (fun k => k.setRow _ (fun _ e => by
      cases e
      exact (Http1Machine.laws _).inv_init rfl)) rfl

theorem connected_moves {b a : State ε} {res : Except ConnectError SocketPair}
    (h : Connected cfg b res a) : Moves (cfg := cfg) b a := by
  cases h with
  | unasked => exact Moves.refl _
  | refused => exact ⟨rfl, fun k => { k with parked := fun _ e => by cases e; trivial }⟩
  | known => exact ⟨rfl, fun k => { k with parked := fun _ e => by cases e; trivial }⟩
  | made h f m =>
    have mm := (make_moves m)
    exact ⟨mm.1, fun k => (mm.2 { k with }).parkRow _ (fun _ e => by cases e; trivial)⟩
  | full => exact ⟨rfl, fun k => { k with parked := fun _ e => by cases e; trivial }⟩

theorem takeAnswer_moves {b a : State ε} {x : Answer} (h : TakeAnswer cfg b x a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | bound => exact ⟨rfl, fun k => { k with parked := fun _ e => by cases e; trivial }⟩
  | unbound => exact ⟨rfl, fun k => { k with parked := fun _ e => by cases e; trivial }⟩
  | connected c => exact connected_moves c
  | taken => exact Moves.refl _
  | @goneRow pair i r f hr =>
    exact ⟨rfl, fun k => (k.moved (r' := { r with link := .gone }) i hr rfl id).parkRow _
      (fun _ e => by cases e)⟩
  | goneNone => exact Moves.refl _
  | notACall => exact Moves.refl _
  | busyRow => exact ⟨rfl, fun k => k.parkRow _ (fun _ e => by cases e)⟩
  | busyNone => exact Moves.refl _
  | source => exact Moves.refl _
  | maxSizes => exact Moves.refl _
  | advised => exact Moves.refl _

theorem unknown_moves {b a : State ε} {pair : SocketPair} {e : TcpSpec.Effect}
    (h : Unknown cfg b pair e a) : Moves (cfg := cfg) b a := by
  cases h with
  | ignored => exact Moves.refl _
  | client o m => exact make_moves m
  | clientFull => exact ⟨rfl, fun k => { k with }⟩
  | stranger => exact Moves.refl _
  | noRoom => exact ⟨rfl, fun k => { k with }⟩
  | accepted nc l z m =>
    have mm := make_moves m
    exact ⟨mm.1, fun k => (mm.2 k).parkRow _ (fun _ e => by cases e; trivial)⟩
  | acceptFull => exact ⟨rfl, fun k => { k with }⟩

theorem noted_conn (r : Row ε) (e : TcpSpec.Effect) :
    (noted r e).conn = r.conn ∧ (noted r e).role = r.role := by
  cases e <;> exact ⟨rfl, rfl⟩

theorem notice_moves {b a : State ε} {pair : SocketPair} {e : TcpSpec.Effect}
    (h : Notice cfg b pair e a) : Moves (cfg := cfg) b a := by
  cases h with
  | unknown f u => exact unknown_moves u
  | @row i r f hr =>
    refine ⟨?_, fun k => ?_⟩
    · unfold parkFor
      split <;> rfl
    · have k₁ := k.moved i hr (noted_conn r e).2 (fun inv => by rw [(noted_conn r e).1]; exact inv)
      unfold parkFor
      split
      · exact k₁.parkRow _ (fun _ e => by cases e)
      · exact k₁

theorem take_moves {b a : State ε} {x : HostUp} (h : Take cfg b x a) : Moves (cfg := cfg) b a := by
  cases h with
  | answer t => exact takeAnswer_moves t
  | notice n => exact notice_moves n

theorem connect_moves {b a : State ε} {remote : Socket} (h : Connect b remote a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | held => exact ⟨rfl, fun k => { k with }⟩
  | full => exact ⟨rfl, fun k => { k with told := fun _ e => by cases e; trivial }⟩
  | asked => exact ⟨rfl, fun k => { k with order := fun _ e => by cases e; trivial }⟩

theorem exec_moves {b a : State ε} {now : Aeneas.Std.U64} {w : Command} (h : Exec cfg b now w a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | connect c => exact connect_moves c
  | httpUnknown => exact ⟨rfl, fun k => { k with told := fun _ e => by cases e; trivial }⟩
  | httpHeld => exact ⟨rfl, fun k => { k with }⟩
  | http f hr room t af =>
    exact Moves.of (after_moves af) (fun k => k.moved _ hr rfl
      (fun inv => (Http1Machine.laws _).inv_takeAbove inv t)) rfl
  | streamUnknown => exact ⟨rfl, fun k => { k with told := fun _ e => by cases e; trivial }⟩
  | streamHttp => exact ⟨rfl, fun k => { k with told := fun _ e => by cases e; trivial }⟩
  | streamHeld => exact ⟨rfl, fun k => { k with }⟩
  | @stream _ c _ _ f hr ph o =>
    exact ⟨rfl, fun k => { k with order := fun _ e => by cases e; exact ⟨c, rfl⟩ }⟩

theorem retry_moves {b a : State ε} {now : Aeneas.Std.U64} {did : Bool} (h : Retry cfg b now did a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | none => exact Moves.refl _
  | some hh e =>
    exact Moves.of (exec_moves e) (fun k => { k with }) rfl

theorem advance_moves {b a : State ε} {now : Aeneas.Std.U64} {did : Bool} (h : Advance cfg b now did a) :
    Moves (cfg := cfg) b a := by
  cases h with
  | mk s d r =>
    exact Moves.of ((service_moves s).trans ((drain_moves d).trans (retry_moves r)))
      (fun k => { k with }) rfl

/-! ## Steps -/

theorem takesBelow_trace {now : Aeneas.Std.U64} {b a : State ε} {xs : List HostUp}
    (h : TakesBelow cfg now b xs a) :
    a.trace = { b.trace with below := b.trace.below ++ xs } ∧ (Kept cfg b → Kept cfg a) := by
  induction h with
  | nil => exact ⟨by simp, id⟩
  | cons room t dr _ ih =>
    have m := (take_moves t).trans (drain_moves dr)
    refine ⟨?_, fun k => ih.2 (m.2 { k with })⟩
    rw [ih.1, m.1]
    simp

theorem takesAbove_trace {now : Aeneas.Std.U64} {b a : State ε} {ws : List Command}
    (h : TakesAbove cfg now b ws a) :
    a.trace = { b.trace with above := b.trace.above ++ ws } ∧ (Kept cfg b → Kept cfg a) := by
  induction h with
  | nil => exact ⟨by simp, id⟩
  | cons room e _ ih =>
    have m := exec_moves e
    refine ⟨?_, fun k => ih.2 (m.2 { k with })⟩
    rw [ih.1, m.1]
    simp

theorem giveUp_trace {a a' : State ε} {o : Option Event} (h : GiveUp cfg a o a') :
    a'.trace = { a.trace with up := a.trace.up ++ o.toList } ∧
      (Kept cfg a → Kept cfg a' ∧ ∀ e ∈ o.toList, Promised cfg e) := by
  cases h with
  | parked hp =>
    exact ⟨rfl, fun k => ⟨{ k with parked := fun _ e => by cases e }, by
      simpa using k.parked _ hp⟩⟩
  | told np ht =>
    exact ⟨rfl, fun k => ⟨{ k with told := fun _ e => by cases e }, by
      simpa using k.told _ ht⟩⟩
  | @row j r e c' _ np nt first hr g af =>
    refine ⟨rfl, fun k => ?_⟩
    have inv := k.conns r (row_mem hr)
    have inv' := (Http1Machine.laws _).inv_giveUp inv g
    have tr := (Http1Machine.laws _).giveUp g
    have k₁ := (after_moves af).2 (k.moved j hr rfl (fun _ => inv'))
    refine ⟨{ k₁ with }, ?_⟩
    simp only [Option.toList_some, List.mem_singleton, forall_eq]
    have inv'' : Http1Machine.Inv (cfg.setup r.role) c' := inv'
    obtain ⟨-, -, ups, -⟩ := inv''
    refine ⟨r.role, ups e ?_⟩
    change c'.trace = _ at tr
    rw [tr]
    simp
  | none => exact ⟨by simp, fun k => ⟨k, by simp⟩⟩

theorem giveDown_trace {a a' : State ε} {o : Option TcpCommand} (h : GiveDown cfg a o a') :
    a'.trace = { a.trace with down := a.trace.down ++ o.toList } ∧
      (Kept cfg a → Kept cfg a' ∧ ∀ d ∈ o.toList, FromStream d) := by
  cases h with
  | abort ha =>
    exact ⟨rfl, fun k => ⟨{ k with }, by
      simp only [Option.toList_some, List.mem_singleton, forall_eq]
      exact ⟨.abort, rfl⟩⟩⟩
  | order na ho =>
    exact ⟨rfl, fun k => ⟨{ k with order := fun _ e => by cases e }, by
      simpa using k.order _ ho⟩⟩
  | @row j r c c' _ na no first hr g af =>
    refine ⟨rfl, fun k => ?_⟩
    have inv' := (Http1Machine.laws _).inv_giveDown (k.conns r (row_mem hr)) g
    have k₁ := (after_moves af).2 (k.moved j hr rfl (fun _ => inv'))
    exact ⟨{ k₁ with }, by
      simp only [Option.toList_some, List.mem_singleton, forall_eq]
      exact ⟨c, rfl⟩⟩
  | none => exact ⟨by simp, fun k => ⟨k, by simp⟩⟩

/-! ## The guarantees -/

/-- Calls that are each a byte-stream command through `callOf` are, on each
pair, one run of them. -/
theorem callsFor_called (pair : SocketPair) :
    ∀ ds : List TcpCommand, (∀ d ∈ ds, FromStream d) →
      ∃ cs : List StreamCommand, callsFor pair ds = cs.map callOf
  | [], _ => ⟨[], rfl⟩
  | d :: ds, h => by
    obtain ⟨cs, e⟩ := callsFor_called pair ds (fun d m => h d (by simp [m]))
    have hd := h d (by simp)
    cases d with
    | call p c =>
      obtain ⟨s, rfl⟩ := hd
      by_cases q : p = pair
      · exact ⟨s :: cs, by simpa [callsFor, q] using e⟩
      · exact ⟨cs, by simpa [callsFor, q] using e⟩
    | bind => exact ⟨cs, by simpa [callsFor] using e⟩
    | connect => exact ⟨cs, by simpa [callsFor] using e⟩

theorem initial_kept : Kept cfg (initial cfg) where
  rows := by simp [initial]
  conns := fun r m => by simp [initial] at m
  parked := fun _ e => by simp [initial] at e
  told := fun _ e => by simp [initial] at e
  order := fun x e => by
    cases hl : cfg.listen <;> simp [initial, hl] at e
    subst e
    trivial

/-- The HTTP/1.1 host keeps core's laws. -/
theorem laws (cfg : Config ε) : (spec cfg).Laws where
  init_trace := by
    intro a h
    subst h
    rfl
  takeBelow := by
    rintro a now xs did a' ⟨d, a₁, adv, t, -⟩
    show a'.trace = { a.trace with below := a.trace.below ++ xs }
    rw [(takesBelow_trace t).1, (advance_moves adv).1]
  takeAbove := by
    rintro a now ws did a' ⟨d, a₁, adv, t, -⟩
    show a'.trace = { a.trace with above := a.trace.above ++ ws }
    rw [(takesAbove_trace t).1, (advance_moves adv).1]
  giveUp := fun h => (giveUp_trace h).1
  giveDown := fun h => (giveDown_trace h).1
  inv_init := by
    intro a h
    subst h
    show HostInv cfg (initial cfg)
    exact ⟨initial_kept, by simp [initial], by simp [initial]⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨k, up, down⟩ ⟨d, a₁, adv, t, -⟩
    have tr := (takesBelow_trace t).1
    have ta := (advance_moves adv).1
    show HostInv cfg a'
    refine ⟨(takesBelow_trace t).2 ((advance_moves adv).2 k), ?_, ?_⟩
    · rw [tr, ta]
      exact up
    · rw [tr, ta]
      exact down
  inv_takeAbove := by
    rintro a now ws did a' ⟨k, up, down⟩ ⟨d, a₁, adv, t, -⟩
    have tr := (takesAbove_trace t).1
    have ta := (advance_moves adv).1
    show HostInv cfg a'
    refine ⟨(takesAbove_trace t).2 ((advance_moves adv).2 k), ?_, ?_⟩
    · rw [tr, ta]
      exact up
    · rw [tr, ta]
      exact down
  inv_giveUp := by
    rintro a o a' ⟨k, up, down⟩ h
    obtain ⟨tr, kk⟩ := giveUp_trace h
    obtain ⟨k', new⟩ := kk k
    show HostInv cfg a'
    refine ⟨k', ?_, ?_⟩
    · rw [tr]
      intro u m
      rcases List.mem_append.mp m with m | m
      · exact up u m
      · exact new u m
    · rw [tr]
      exact down
  inv_giveDown := by
    rintro a o a' ⟨k, up, down⟩ h
    obtain ⟨tr, kk⟩ := giveDown_trace h
    obtain ⟨k', new⟩ := kk k
    show HostInv cfg a'
    refine ⟨k', ?_, ?_⟩
    · rw [tr]
      exact up
    · rw [tr]
      intro d m
      rcases List.mem_append.mp m with m | m
      · exact down d m
      · exact new d m
  guarantees := by
    rintro a ⟨-, up, down⟩
    refine ⟨up, fun pair => ?_⟩
    obtain ⟨cs, e⟩ := callsFor_called pair _ down
    refine ⟨[cs], ?_⟩
    change callsFor pair a.trace.down = _
    simpa using e

#print axioms laws

end Http1HostSpec
