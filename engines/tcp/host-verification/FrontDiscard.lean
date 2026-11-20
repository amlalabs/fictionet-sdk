import Engine

/-! # What goes to IP, read where it lies

The host hands what goes to IP to its caller in one of two ways. A pull
(`Source<IpOutput>::next`) moves the item out. `front` reads the same item
where it lies, and `discard` then drops it there. Both are one function
over the translation, `TcpHost::hand`, with `Hand::Move` or `Hand::Drop`.

Two theorems over the Aeneas translation of `engines/tcp/src/host/mod.rs`:

- `discard_next`: `discard` leaves the host exactly as `next` does.
- `front_next`: when `next` gives an item, `front` gives the same item,
  seen in place (`frontOf`).

Both hold for every host whose connections' IP queues each hold a list
(`Queues`); `Rel.queues` derives that from the host relation. `front_next`
also takes the list the queue of rows holds. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

set_option linter.unusedSimpArgs false

namespace TcpHostProofs

variable {B Wt : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
variable {P : Type} {N M H : Usize}
variable (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
  (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World Wt B)

/-- A connection's engine. -/
abbrev Conn (B Wt : Type) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :=
  Tcp B (host.Keyed Wt) SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER

/-- The host's table of connections. -/
abbrev Conns (B Wt : Type) (M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :=
  table.Table host.SocketPair
    (host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)) M

/-- Every connection's queue toward IP holds a list. -/
def Queues (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) : Prop :=
  ∀ (i : Usize) (k : host.SocketPair)
    (row : host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B)),
    t.rows.val[i.val]? = some (some (k, row)) → ∃ xs, QueueProofs.Holds row.engine.ip xs

/-- What `front` reads of the table: each row's key and engine. -/
def rowsView (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    List (Option (host.SocketPair × Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)) :=
  t.rows.val.map (Option.map fun p => (p.1, p.2.engine))

/-- An item of `next`, seen in place: `host.front_of` as a function. -/
def frontOf : host.IpOutput B → host.Front B
  | .Send pair request diffserv receiverLimit => .Send pair request diffserv receiverLimit
  | .Advise a => .Advise a

theorem front_of_spec (o : host.IpOutput B) : host.front_of o = ok (frontOf o) := by
  cases o <;> rfl

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    exfalso
    have : (Result.vis i k >>= f) = Result.vis i (fun x => k x >>= f) := bind_tc_vis i k f
    rw [this] at h
    exact vis_not_ok h
  | div =>
    exfalso
    have : (Result.div >>= f) = Result.div := bind_tc_div f
    rw [this] at h
    exact div_not_ok h

theorem bind_congr_fun {α β : Type} (m : Result α) {f g : α → Result β} (h : ∀ a, f a = g a) :
    (m >>= f) = (m >>= g) := by
  rw [funext h]

/-! ## The connection engine's queue toward IP -/

section EngineQueue

variable (services : types.Services (host.Keyed Wt) B)

theorem engine_holds (e : Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (xs : List (types.IpOutput B)) (h : QueueProofs.Holds e.ip xs) :
    Tcp.Insts.Fictionet_coreHoldsDownIpOutput.holds asRef asMut clone services e =
      ok (!decide (xs = [])) := by
  simp [Tcp.Insts.Fictionet_coreHoldsDownIpOutput.holds, QueueProofs.is_empty_spec e.ip xs h]

theorem engine_next_nil (e : Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : QueueProofs.Holds e.ip []) :
    Tcp.Insts.Fictionet_coreSourceDownIpOutput.next asRef asMut clone services e = ok (none, e) := by
  have hz : e.ip.len = 0#usize := by have := h.1; simp at this; scalar_tac
  simp [Tcp.Insts.Fictionet_coreSourceDownIpOutput.next, queue.Queue.pop, hz]

theorem engine_next_cons (e : Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.IpOutput B) (xs : List (types.IpOutput B)) (h : QueueProofs.Holds e.ip (x :: xs)) :
    ∃ q, Tcp.Insts.Fictionet_coreSourceDownIpOutput.next asRef asMut clone services e =
        ok (some x, { e with ip := q }) ∧
      Tcp.ip_discard asRef asMut clone services e = ok { e with ip := q } ∧
      QueueProofs.Holds q xs := by
  obtain ⟨q, hpop, held⟩ := QueueProofs.pop_spec e.ip (x :: xs) h
  refine ⟨q, ?_, ?_, by simpa using held⟩
  · simp [Tcp.Insts.Fictionet_coreSourceDownIpOutput.next, hpop]
  · simp [Tcp.ip_discard, QueueProofs.discard_eq_pop, hpop]

theorem engine_front (e : Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (xs : List (types.IpOutput B)) (h : QueueProofs.Holds e.ip xs) :
    Tcp.ip_front asRef asMut clone services e = ok xs.head? := by
  simp [Tcp.ip_front, QueueProofs.get_spec e.ip xs h, List.head?_eq_getElem?]

end EngineQueue

/-! ## The table, row by row -/

section Rows

theorem row_of_value (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize) (row : host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (types.Command B))
    (value : (t.rows.val[at_.val]?).bind TableProofs.valueOf = some row) :
    ∃ k, t.rows.val[at_.val]? = some (some (k, row)) := by
  cases r : t.rows.val[at_.val]? with
  | none => simp [r] at value
  | some o =>
    cases o with
    | none => simp [r, TableProofs.valueOf] at value
    | some e =>
      simp only [r, Option.bind_some, TableProofs.valueOf, Option.some.injEq] at value
      exact ⟨e.1, by rw [← value]⟩

theorem table_ext (t u : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : t.rows.val = u.rows.val) : t = u := by
  cases t
  cases u
  simp only at h
  congr 1
  exact (Std.Array.eq_iff _ _).mpr h

/-- A vacant row written back vacant leaves the table as it was. -/
theorem back_none (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize) (back : Option (host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (types.Command B)) → Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (rows : ∀ x, (back x).rows.val = t.rows.val.modify at_.val (TableProofs.putValue x)) :
    back none = t := by
  apply table_ext
  rw [rows]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_modify]
  split
  · cases t.rows.val[j] with
    | none => rfl
    | some e => rfl
  · rfl

/-- A row written back with its engine queue replaced by one that holds a
list keeps `Queues`. -/
theorem queues_put (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (qs : Queues t) (at_ : Usize)
    (back : Option (host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (types.Command B)) → Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (rows : ∀ x, (back x).rows.val = t.rows.val.modify at_.val (TableProofs.putValue x))
    (row : host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B))
    (ys : List (types.IpOutput B)) (h : QueueProofs.Holds row.engine.ip ys) :
    Queues (back (some row)) := by
  unfold Queues
  intro i k row' found
  rw [rows, List.getElem?_modify] at found
  by_cases e : at_.val = i.val
  · rw [← e] at found
    cases r : t.rows.val[at_.val]? with
    | none => simp [r] at found
    | some o =>
      cases o with
      | none => simp [r, TableProofs.putValue] at found
      | some e' =>
        simp [r, TableProofs.putValue] at found
        obtain ⟨-, rfl⟩ := found
        exact ⟨ys, h⟩
  · simp [e] at found
    exact qs i k row' found

/-- A row written back with the same engine keeps what `front` reads of the table. -/
theorem view_put (t : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize)
    (back : Option (host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (types.Command B)) → Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (rows : ∀ x, (back x).rows.val = t.rows.val.modify at_.val (TableProofs.putValue x))
    (row row' : host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B))
    (value : (t.rows.val[at_.val]?).bind TableProofs.valueOf = some row)
    (same : row'.engine = row.engine) :
    rowsView (back (some row')) = rowsView t := by
  obtain ⟨k, found⟩ := row_of_value t at_ row value
  unfold rowsView
  rw [rows]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_modify]
  split
  · rename_i e
    subst e
    rw [List.getElem?_eq_getElem (by simpa using h2)] at found
    simp only [Option.some.injEq] at found
    simp [found, TableProofs.putValue, same]
  · rfl

/-- Two tables with one rowsView give the same key at every row. -/
theorem view_key {t u : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    (same : rowsView t = rowsView u) (at_ : Usize) :
    (t.rows.val[at_.val]?).bind TableProofs.keyOf = (u.rows.val[at_.val]?).bind TableProofs.keyOf := by
  have h := congrArg (fun l => l[at_.val]?) same
  simp only [rowsView, List.getElem?_map] at h
  cases a : t.rows.val[at_.val]? <;> cases b : u.rows.val[at_.val]? <;> rw [a, b] at h <;>
    simp at h
  all_goals (try (rename_i x y; cases x <;> cases y)) <;> simp_all [TableProofs.keyOf]

/-- Two tables with one rowsView hold the same engine at every row. -/
theorem view_engine {t u : Conns B Wt M SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    (same : rowsView t = rowsView u) (at_ : Usize) :
    ((t.rows.val[at_.val]?).bind TableProofs.valueOf).map (·.engine) =
      ((u.rows.val[at_.val]?).bind TableProofs.valueOf).map (·.engine) := by
  have h := congrArg (fun l => l[at_.val]?) same
  simp only [rowsView, List.getElem?_map] at h
  cases a : t.rows.val[at_.val]? <;> cases b : u.rows.val[at_.val]? <;> rw [a, b] at h <;>
    simp at h
  all_goals (try (rename_i x y; cases x <;> cases y)) <;> simp_all [TableProofs.valueOf]

end Rows

/-! ## One hand-off of a row's request -/

section Hand

/-- `pair_at` is the row's key. -/
theorem pair_at_spec (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize) :
    host.TcpHost.pair_at ip asRef asMut clone world s at_ =
      ok ((s.connections.rows.val[at_.val]?).bind TableProofs.keyOf) := by
  unfold host.TcpHost.pair_at
  rw [TableProofs.key_spec]
  simp only [bind_ok]
  cases (s.connections.rows.val[at_.val]?).bind TableProofs.keyOf <;> rfl

/-- `leaving` reads only the row's engine. -/
theorem leaving_view (s u : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (same : rowsView s.connections = rowsView u.connections) (at_ : Usize) :
    host.TcpHost.leaving ip asRef asMut clone world s at_ =
      host.TcpHost.leaving ip asRef asMut clone world u at_ := by
  have engines := view_engine same at_
  unfold host.TcpHost.leaving
  rw [TableProofs.get_spec, TableProofs.get_spec]
  simp only [bind_ok]
  cases a : (s.connections.rows.val[at_.val]?).bind TableProofs.valueOf <;>
    cases b : (u.connections.rows.val[at_.val]?).bind TableProofs.valueOf <;>
    rw [a, b] at engines <;> simp at engines
  all_goals simp_all

/-- `hand_request` on a row whose queue toward IP holds nothing: nothing is
handed, `out` is kept, the row is no longer queued for IP, and its engine
is as it was. -/
theorem hand_request_none (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize) (pair : host.SocketPair) (ds : U8) (lim : U32)
    (out : Option (host.IpOutput B))
    (empty : ∀ row, (s.connections.rows.val[at_.val]?).bind TableProofs.valueOf = some row →
      QueueProofs.Holds row.engine.ip []) :
    ∃ t, (∀ how, host.TcpHost.hand_request ip asRef asMut clone world s at_ how pair ds lim out =
        ok (false, { s with connections := t }, out)) ∧
      rowsView t = rowsView s.connections ∧ (Queues s.connections → Queues t) := by
  obtain ⟨back, hgm, rows⟩ := TableProofs.get_mut_spec s.connections at_
  cases hv : (s.connections.rows.val[at_.val]?).bind TableProofs.valueOf with
  | none =>
    refine ⟨s.connections, fun how => ?_, rfl, id⟩
    simp [host.TcpHost.hand_request, hgm, hv, back_none s.connections at_ back rows]
  | some row =>
    have held := empty row hv
    refine ⟨back (some { row with sending := false }), fun how => ?_,
      view_put s.connections at_ back rows row _ hv rfl, fun qs => ?_⟩
    · cases how <;> simp [host.TcpHost.hand_request, hgm, hv,
        engine_next_nil asRef asMut clone _ row.engine held,
        engine_holds asRef asMut clone _ row.engine [] held]
    · exact queues_put s.connections qs at_ back rows _ [] held

/-- `hand_request` on a row whose queue toward IP holds `x` first: a move
builds the request into `out`, a drop leaves `out`, and both leave the host
alike. -/
theorem hand_request_cons (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (at_ : Usize) (pair : host.SocketPair) (ds : U8) (lim : U32) (out : Option (host.IpOutput B))
    (row : host.Row (Conn B Wt SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Command B))
    (value : (s.connections.rows.val[at_.val]?).bind TableProofs.valueOf = some row)
    (x : types.IpOutput B) (xs : List (types.IpOutput B)) (held : QueueProofs.Holds row.engine.ip (x :: xs)) :
    ∃ m : Result (State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
      host.TcpHost.hand_request ip asRef asMut clone world s at_ .Move pair ds lim out =
        (do let s' ← m; ok (true, s', some (.Send pair x ds lim))) ∧
      host.TcpHost.hand_request ip asRef asMut clone world s at_ .Drop pair ds lim out =
        (do let s' ← m; ok (true, s', out)) := by
  obtain ⟨back, hgm, rows⟩ := TableProofs.get_mut_spec s.connections at_
  obtain ⟨iq, hnext, hdis, hiq⟩ := engine_next_cons asRef asMut clone
    (host.Keyed.Insts.Fictionet_engine_tcpTypesServices world) row.engine x xs held
  have more := engine_holds asRef asMut clone (host.Keyed.Insts.Fictionet_engine_tcpTypesServices world)
    { row.engine with ip := iq } xs hiq
  have first := engine_holds asRef asMut clone (host.Keyed.Insts.Fictionet_engine_tcpTypesServices world)
    row.engine (x :: xs) held
  by_cases hx : xs = []
  · let t := back (some { row with engine := { row.engine with ip := iq }, sending := false })
    refine ⟨ok { s with connections := t }, ?_, ?_⟩
    · simp [host.TcpHost.hand_request, hgm, value, hnext, more, hx, t]
    · simp [host.TcpHost.hand_request, hgm, value, first, hdis, more, hx, t]
  · let t := back (some { row with engine := { row.engine with ip := iq }, sending := true })
    refine ⟨do let (_, q') ← queue.Queue.push s.sending at_; ok { s with connections := t, sending := q' },
      ?_, ?_⟩
    · simp [host.TcpHost.hand_request, hgm, value, hnext, more, hx, t]
      apply bind_congr_fun
      rintro ⟨_, q⟩
      simp
    · simp [host.TcpHost.hand_request, hgm, value, first, hdis, more, hx, t]
      apply bind_congr_fun
      rintro ⟨_, q⟩
      simp


end Hand


/-! ## From the host relation -/

/-- Every connection the host relation relates, live or retired, has a
queue toward IP that holds a list. -/
theorem Rel.queues {E : Env B Wt} {source : TcpSpec.IssSource} (view : B → Slice U8)
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView)
    (rel : Rel ip E source view s h) : Queues s.connections := by
  intro r k row found
  have key : keyAt s r = some k := by simp [keyAt, found, TableProofs.keyOf]
  have value : rowAt s r = some row := by simp [rowAt, found, TableProofs.valueOf]
  cases hr : row.retired with
  | false =>
    obtain ⟨start, a, c, rowRel, -⟩ := rel.engines.live k r row key value hr
    obtain ⟨xs, held, -⟩ := rowRel.outlets.ip
    exact ⟨xs, held⟩
  | true =>
    obtain ⟨_, xs, _, held, -⟩ := rel.engines.retired k r row key value hr
    exact ⟨xs, held⟩

/-! ## The loops -/

theorem pred_usize (left : Usize) (n : Nat) (h : left.val = n + 1) :
    left > 0#usize ∧ ∃ l1, left - 1#usize = ok l1 ∧ l1.val = n := by
  refine ⟨by scalar_tac, ?_⟩
  obtain ⟨l1, e, v⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize)
    (by scalar_tac))
  exact ⟨l1, e, by scalar_tac⟩

theorem succ_usize (i : Usize) (bound : i.val < Usize.max) :
    ∃ i2, i + 1#usize = ok i2 ∧ i2.val = i.val + 1 := by
  obtain ⟨i2, e, v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
    (by scalar_tac))
  exact ⟨i2, e, by scalar_tac⟩

/-- The last of a hand-off, the reset for a closed port: a drop leaves the
host as a move does. -/
theorem hand_last_report_drop
    (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (out : Option (host.IpOutput B)) :
    host.TcpHost.hand_last_report ip asRef asMut clone world s .Drop out =
      (do let r ← host.TcpHost.hand_last_report ip asRef asMut clone world s .Move out;
          ok (r.1, out)) := by
  unfold host.TcpHost.hand_last_report host.TcpHost.hand_report
  cases s.report <;> simp [core.option.Option.take, core.option.Option.is_some]

/-- The rows in turn: a drop leaves the host as a move does, from any count. -/
theorem hand_rows_loop_drop (n : Nat) :
    ∀ (left : Usize) (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (out : Option (host.IpOutput B)), left.val = n → Queues s.connections →
      host.TcpHost.hand_rows_loop ip asRef asMut clone world s .Drop out left =
        (do let r ← host.TcpHost.hand_rows_loop ip asRef asMut clone world s .Move out left;
            ok (r.1, out)) := by
  induction n with
  | zero =>
    intro left s out h _
    have hz : ¬ left > 0#usize := by scalar_tac
    rw [host.TcpHost.hand_rows_loop, host.TcpHost.hand_rows_loop]
    simp only [hz, ↓reduceIte]
    exact hand_last_report_drop ip asRef asMut clone world s out
  | succ n ih =>
    intro left s out h qs
    obtain ⟨hp, l1, hl1, vl1⟩ := pred_usize left n h
    rw [host.TcpHost.hand_rows_loop, host.TcpHost.hand_rows_loop]
    simp only [hp, ↓reduceIte, hl1, bind_ok, Std.bind_assoc]
    apply bind_congr_fun
    rintro ⟨o, q⟩
    cases o with
    | none => simp
    | some at_ =>
      simp [pair_at_spec]
      cases (s.connections.rows.val[at_.val]?).bind TableProofs.keyOf with
      | none => simpa using ih l1 { s with sending := q } out vl1 qs
      | some pair =>
        simp only [Std.bind_assoc]
        apply bind_congr_fun
        rintro ⟨ds, lim⟩
        cases hv : (s.connections.rows.val[at_.val]?).bind TableProofs.valueOf with
        | none =>
          obtain ⟨t, hall, -, tq⟩ := hand_request_none ip asRef asMut clone world
            { s with sending := q } at_ pair ds lim out (by simp [hv])
          simp [hall]
          exact ih l1 _ out vl1 (tq qs)
        | some row =>
          obtain ⟨k, found⟩ := row_of_value s.connections at_ row hv
          obtain ⟨xs, held⟩ := qs at_ k row found
          cases xs with
          | nil =>
            obtain ⟨t, hall, -, tq⟩ := hand_request_none ip asRef asMut clone world
              { s with sending := q } at_ pair ds lim out (by
                intro row' h'
                simp [hv] at h'
                subst h'
                exact held)
            simp [hall]
            exact ih l1 _ out vl1 (tq qs)
          | cons x more =>
            obtain ⟨m, hmove, hdrop⟩ := hand_request_cons ip asRef asMut clone world
              { s with sending := q } at_ pair ds lim out row (by simpa using hv) x more held
            simp [hmove, hdrop]

/-- A drop leaves the host as a move does. -/
theorem hand_drop (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (qs : Queues s.connections) (out : Option (host.IpOutput B)) :
    host.TcpHost.hand ip asRef asMut clone world s .Drop out =
      (do let r ← host.TcpHost.hand ip asRef asMut clone world s .Move out; ok (r.1, out)) := by
  unfold host.TcpHost.hand
  cases s.pending with
  | some a => simp [core.option.Option.take]
  | none =>
    simp [core.option.Option.take]
    apply bind_congr_fun
    intro empty
    split
    · unfold host.TcpHost.hand_report
      simp [core.option.Option.take]
    · unfold host.TcpHost.hand_rows
      simp only [queue.Queue.impl.len, bind_ok]
      exact hand_rows_loop_drop ip asRef asMut clone world _ _ _ out rfl qs

/-- `discard` leaves the host exactly as `next` does. -/
theorem discard_next (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (qs : Queues s.connections) :
    host.TcpHost.discard ip asRef asMut clone world s =
      (do let r ← host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next ip asRef asMut clone world s;
          ok r.2) := by
  unfold host.TcpHost.discard host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next
  rw [hand_drop ip asRef asMut clone world s qs none]
  simp only [Std.bind_assoc, bind_ok]
  apply bind_congr_fun
  rintro ⟨s', o⟩
  simp

/-- `front`'s scan of the rows in turn gives what `next`'s pops give. The
scan reads host `s`'s queue of rows at `i`. The pops run on host `u`, whose
queue of rows holds what `s`'s holds past its first `i`, whose rows changed
only in whether they are queued, and whose reset is `s`'s. -/
theorem front_rows_hand (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (ys : List Usize) (hs : QueueProofs.Holds s.sending ys) (n : Nat) :
    ∀ (i left : Usize) (u : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
      u.report = s.report → QueueProofs.Holds u.sending (ys.drop i.val) →
      i.val + left.val = ys.length → left.val = n →
      Queues u.connections → rowsView u.connections = rowsView s.connections →
      ∀ r, host.TcpHost.hand_rows_loop ip asRef asMut clone world u .Move none left = ok r →
        host.TcpHost.front_rows_loop ip asRef asMut clone world s i = ok (r.2.map frontOf) := by
  induction n with
  | zero =>
    intro i left u report hq sum hl _ _ r run
    have hz : ¬ left > 0#usize := by scalar_tac
    have hi : ¬ i < s.sending.len := by have := hs.1; scalar_tac
    rw [host.TcpHost.hand_rows_loop] at run
    simp only [hz, ↓reduceIte] at run
    rw [host.TcpHost.front_rows_loop]
    simp only [queue.Queue.impl.len, bind_ok, hi, ↓reduceIte]
    unfold host.TcpHost.hand_last_report host.TcpHost.hand_report at run
    unfold host.TcpHost.front_report
    rw [report] at run
    cases hr : s.report with
    | none =>
      simp [hr, core.option.Option.is_some] at run
      subst run
      simp
    | some out =>
      simp [hr, core.option.Option.is_some, core.option.Option.take] at run
      subst run
      simp [front_of_spec]
  | succ n ih =>
    intro i left u report hq sum hl qt tv r run
    obtain ⟨hp, l1, hl1, vl1⟩ := pred_usize left n hl
    have hiv : i.val < ys.length := by omega
    have hi : i < s.sending.len := by have := hs.1; scalar_tac
    obtain ⟨i2, hi2, vi2⟩ := succ_usize i (by have := hs.2.1; scalar_tac)
    obtain ⟨q1, hpop, hq1⟩ := QueueProofs.pop_spec u.sending (ys.drop i.val) hq
    have head : (ys.drop i.val).head? = some ys[i.val] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hiv]
    have tail : (ys.drop i.val).tail = ys.drop i2.val := by
      rw [vi2, List.tail_drop]
    rw [head] at hpop
    rw [tail] at hq1
    have sum1 : i2.val + l1.val = ys.length := by omega
    rw [host.TcpHost.hand_rows_loop] at run
    simp [hp, hl1, hpop, pair_at_spec] at run
    rw [host.TcpHost.front_rows_loop]
    simp only [queue.Queue.impl.len, bind_ok, hi, ↓reduceIte, QueueProofs.get_spec s.sending ys hs i,
      List.getElem?_eq_getElem hiv, TableProofs.key_spec]
    rw [view_key tv ys[i.val]] at run
    cases hk : (s.connections.rows.val[ys[i.val].val]?).bind TableProofs.keyOf with
    | none =>
      simp [hk] at run
      simp [hi2]
      exact ih i2 l1 { u with sending := q1 } (by simpa using report) (by simpa using hq1) sum1 vl1
        qt tv r run
    | some pair =>
      simp [hk] at run
      have leave := leaving_view ip asRef asMut clone world { u with sending := q1 } s
        (by simpa using tv) ys[i.val]
      simp only [leave] at run
      obtain ⟨⟨ds, lim⟩, hleave, run⟩ := bind_ok_inv run
      simp only [hleave, bind_ok, TableProofs.get_spec]
      have engines := view_engine tv ys[i.val]
      cases hv : (u.connections.rows.val[ys[i.val].val]?).bind TableProofs.valueOf with
      | none =>
        rw [hv] at engines
        cases hvs : (s.connections.rows.val[ys[i.val].val]?).bind TableProofs.valueOf with
        | some _ => rw [hvs] at engines; simp at engines
        | none =>
          obtain ⟨t', hall, tv', tq⟩ := hand_request_none ip asRef asMut clone world
            { u with sending := q1 } ys[i.val] pair ds lim none (by simp [hv])
          simp [hall] at run
          simp [hi2]
          exact ih i2 l1 _ (by simpa using report) (by simpa using hq1) sum1 vl1 (tq qt)
            (by rw [← tv]; simpa using tv') r run
      | some row =>
        rw [hv] at engines
        cases hvs : (s.connections.rows.val[ys[i.val].val]?).bind TableProofs.valueOf with
        | none => rw [hvs] at engines; simp at engines
        | some rows =>
          rw [hvs] at engines
          simp only [Option.map_some, Option.some.injEq] at engines
          obtain ⟨k, found⟩ := row_of_value u.connections ys[i.val] row hv
          obtain ⟨xs, held⟩ := qt ys[i.val] k row found
          have held' : QueueProofs.Holds rows.engine.ip xs := by rw [← engines]; exact held
          simp only [bind_ok]
          rw [engine_front asRef asMut clone _ rows.engine xs held']
          cases xs with
          | nil =>
            obtain ⟨t', hall, tv', tq⟩ := hand_request_none ip asRef asMut clone world
              { u with sending := q1 } ys[i.val] pair ds lim none (by
                intro row' h'
                simp [hv] at h'
                subst h'
                exact held)
            simp [hall] at run
            simp [hi2]
            exact ih i2 l1 _ (by simpa using report) (by simpa using hq1) sum1 vl1 (tq qt)
              (by rw [← tv]; simpa using tv') r run
          | cons x more =>
            obtain ⟨m, hmove, -⟩ := hand_request_cons ip asRef asMut clone world
              { u with sending := q1 } ys[i.val] pair ds lim none row
              (by simpa using hv) x more held
            simp [hmove] at run
            obtain ⟨s', -, run⟩ := bind_ok_inv run
            obtain ⟨s2, -, run⟩ := bind_ok_inv run
            simp only [ok.injEq] at run
            subst run
            simp [frontOf]

/-- When `next` gives an item, `front` gives the same item, read where it
lies. -/
theorem front_next (s : State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (qs : Queues s.connections) (ys : List Usize) (hs : QueueProofs.Holds s.sending ys)
    (r : Option (host.IpOutput B) ×
      State P B Wt N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (pulled : host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next ip asRef asMut clone world s =
      ok r) :
    host.TcpHost.front ip asRef asMut clone world s = ok (r.1.map frontOf) := by
  unfold host.TcpHost.Insts.Fictionet_coreSourceIpOutput.next host.TcpHost.hand at pulled
  unfold host.TcpHost.front
  cases hp : s.pending with
  | some a =>
    simp [hp, core.option.Option.take] at pulled
    subst pulled
    simp [frontOf]
  | none =>
    simp only [hp, core.option.Option.take, QueueProofs.is_empty_spec s.sending ys hs,
      bind_ok] at pulled ⊢
    split at pulled
    · rename_i first
      simp only [first, ↓reduceIte]
      unfold host.TcpHost.hand_report at pulled
      unfold host.TcpHost.front_report
      simp [core.option.Option.take] at pulled
      cases hr : s.report with
      | none => simp [hr, core.option.Option.is_some] at first
      | some out =>
        rw [hr] at pulled
        subst pulled
        simp [front_of_spec]
    · rename_i first
      simp only [first, ↓reduceIte]
      unfold host.TcpHost.hand_rows at pulled
      simp [core.option.Option.take, queue.Queue.impl.len] at pulled
      obtain ⟨r', run, done⟩ := bind_ok_inv pulled
      obtain ⟨s1, o⟩ := r'
      simp at done
      subst done
      exact front_rows_hand ip asRef asMut clone world s ys hs s.sending.len.val 0#usize
        s.sending.len { s with pending := none } rfl (by simpa using hs) (by have := hs.1; simp; omega) rfl qs rfl
        (s1, o) run

#print axioms Rel.queues
#print axioms hand_drop
#print axioms discard_next
#print axioms front_rows_hand
#print axioms front_next

end TcpHostProofs
