import DnsEngine.Lemmas.Resolver.ReleaseUnsent
import DnsEngine.Effect.Slots.TakeFree
import DnsEngine.Effect.Lib.DnsBegin
import DnsEngine.Effect.Lookup.Begin
import DnsEngine.Effect.Lib.DnsAdmit
import DnsEngine.Effect.Dns.Lookup
import DnsEngine.Effect.Lib.DnsRemoveOpening
import DnsEngine.Effect.Lib.DnsEstablished
import DnsEngine.Effect.Lookup.Lose
import DnsEngine.Effect.Lookup.LoseAll
import DnsEngine.Effect.Lib.DnsLoseConnection
import DnsEngine.Effect.Lib.DnsAbortConnection
import DnsEngine.Effect.Lib.DnsReduceUdp
import DnsEngine.Effect.Lookup.ReduceAllowed
import DnsEngine.Effect.Lib.DnsReduceRow
import DnsEngine.Effect.Lib.DnsCancel
import DnsEngine.Effect.Lookup.RemoveHandle
import DnsEngine.Lemmas.Resolver.LookupValid



/-! # The invariant through every call

`step_contract`: every call of `Dns::step` (`engines/dns/src/lib.rs`) from a
state that keeps `Inv` keeps it, with the draw the call hands over added to
the draws, and returns only an output `RunOk` allows (`OutOk`).
`take_reply_contract`: so does every call of `Dns::take_reply`
(`engines/dns/src/reply.rs`), which returns no output. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-- An output `RunOk` allows: what `QueuedOk` says of the queued one. -/
def OutOk (cfg : Config P X) (d : List (U16 × U16)) : Output → Prop
  | .Query _ route id question opt => QueryOk cfg d route id question opt
  | .Failed _ why => why ≠ .NoData ∧ why ≠ .NameError
  | .Connect _ _ => True
  | .Close _ => True

/-- The entropy draw an input hands over, if any. -/
def drawsOf : Input S → List (U16 × U16)
  | .Entropy id port => [(id, port)]
  | _ => []

/-! ## A new lookup -/

/-- RFC 1035 2.3.4, 4.2.1: a request `lookup::valid` accepts asks a valid
name and no zone transfer. -/
theorem valid_row (req : Lookup S) (hv : lookup.valid req = ok true) :
    NameOk req.question.name ∧ req.question.qtype.val ≠ 252 := by
  obtain ⟨hn, hax, -, -⟩ := DnsEngineRetry.lookup_valid_rfc req hv
  refine ⟨hn, fun h252 => ?_⟩
  have := hax {
    header := Dns.decodeHeader [],
    question := [{ qname := [], qtype := ⟨req.question.qtype.val, by scalar_tac⟩, qclass := ⟨0, by decide⟩ }],
    answer := [],
    authority := [],
    additional := [] }
    { qname := [], qtype := ⟨req.question.qtype.val, by scalar_tac⟩, qclass := ⟨0, by decide⟩ } rfl rfl
  exact this ⟨_, List.mem_singleton_self _, by simpa [Dns.RRType.axfr] using h252⟩ rfl

theorem begin_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (hv : lookup.valid req = ok true) (h : Inv cfg d s) :
    Ok (Dns.begin s req) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_begin_effect s s' req).mp h' with
  | .full .. => exact h
  | .begun (slot := slot) (unreachable := unr) (row := row) (row' := row') (sl := sl)
      (start := start) (take := take) .. =>
    obtain ⟨hn, hq⟩ := valid_row req hv
    rw [DnsEffect.Lookup.begin_eq, ok_eq_ok] at start
    subst start
    have hrow : RowOk cfg (DnsEffect.Lookup.begun row req s.now s.config.work_limit
        s.config.udp_receive unr) := by
      refine {
        current := rfl,
        name_ok := hn,
        not_axfr := hq,
        udp_size_le := ?_,
        count_ok := {
          work := ?_, udp_le := fun j => ?_, tcp_le := fun j => ?_,
          udp_eq := fun j hj => ?_, tcp_eq := fun j hj => ?_ } }
      · simp only [DnsEffect.Lookup.begun]
        rw [h.config]
      · simp only [DnsEffect.Lookup.begun]; rw [h.config]; simp
      all_goals simp [DnsEffect.Lookup.begun, recordOf, sendsIn]
    have hrows := ((DnsEffect.Slots.take_free_effect _ _ _).mp take).rows
    exact h.rows' rfl rfl (by rw [hrows]; exact rowsOk_set h.rows slot hrow) rfl

theorem admit_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.admit s req) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_admit_effect s s' req).mp h' with
  | .invalid (fail := fail) .. =>
    exact enqueue_inv _ (Queued.Failed req.handle .BadRequest) h
      (by constructor <;> intro h <;> cases h) s' fail
  | .late (fail := fail) .. =>
      exact enqueue_inv _ (Queued.Failed req.handle .Timeout) h timeout_ok s' fail
  | .begun (valid := valid) (start := start) .. => exact begin_inv s req valid h s' start

theorem lookup_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.lookup s req) (fun r => Inv cfg d r.2 ∧ ∀ x, r.1 = some x → OutOk cfg d x) := by
  rintro ⟨out, s'⟩ h'
  match (DnsEffect.Dns.lookup_effect s s' req out).mp h' with
  | .inUse .. => exact ⟨h, fun x hx => by cases hx⟩
  | .busy .. =>
    refine ⟨h, fun x hx => ?_⟩
    simp only [Option.some.injEq] at hx
    subst hx
    constructor <;> intro h <;> cases h
  | .admitted (admit := admit) .. => exact ⟨admit_inv s req h s' admit, fun x hx => by cases hx⟩

/-! ## Connections -/

theorem remove_opening_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (Dns.remove_opening s loc remote) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Lib.dns_remove_opening_effect s s' loc remote).mp h' with
  | run _ => exact h.same rfl rfl rfl rfl

theorem established_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (c : Connection) (h : Inv cfg d s) :
    Ok (Dns.established s c) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_established_effect s s' c).mp h' with
  | .added (settle := settle) .. =>
    refine remove_opening_inv _ _ _ ?_ s' settle
    exact h.same rfl rfl rfl rfl
  | .kept (settle := settle) .. => exact remove_opening_inv _ _ _ h s' settle

theorem lose_same (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameKey p) := by
  intro p' h
  cases (DnsEffect.Lookup.lose_effect p p' key now).mp h <;> exact ⟨rfl, rfl, rfl⟩

theorem lose_count (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameCount p) := by
  intro p' h
  cases (DnsEffect.Lookup.lose_effect p p' key now).mp h <;>
    exact SameCount.refl' rfl rfl rfl rfl rfl

/-- `lose_all`'s walk keeps every row `RowOk`. -/
private theorem lose_from_rows {cfg : Config P X} {key now : U64}
    {sl : slots.Slots (Pending S A) L} {at_ : Usize} {rows : Array (Pending S A) L}
    (run : DnsEffect.Lookup.LoseFrom key now sl at_ rows) (hs : RowsOk cfg sl.rows) :
    RowsOk cfg rows := by
  match run with
  | .done .. => exact hs
  | .past (rest := rest) .. => exact lose_from_rows rest hs
  | .stale (rest := rest) .. => exact lose_from_rows rest hs
  | .lose (row := row) (lost := lost) (rest := rest) .. =>
    obtain ⟨hsl, rfl⟩ := rows_index _ _ _ row
    exact lose_from_rows rest (rowsOk_set hs _ (rowOk_of_same (rowsOk_get hs _ hsl) (lose_same _ _ _ _ lost)
      (lose_count _ _ _ _ lost)))

/-- `Unsend1` keeps every row `RowOk` and the table's order and count. -/
theorem unsend1_rows {cfg : Config P X} (key : U64) (remote : Endpoint) (hA : cfg.work_limit.val ≤ A.val)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L)
    (h : Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl') (hr : RowsOk cfg sl.rows) :
    RowsOk cfg sl'.rows ∧ sl'.order = sl.order ∧ sl'.count = sl.count := by
  cases h with
  | skip _ same => subst same; exact ⟨hr, rfl, rfl⟩
  | unsend t0 t _ e1 ht e2 =>
    subst e1 e2
    match (DnsEffect.Lib.dns_unsend_effect t0 t _ remote).mp ht with
    | .missing .. => exact ⟨hr, rfl, rfl⟩
    | .outside .. => exact ⟨hr, rfl, rfl⟩
    | .unsent (slot := slot) (server := sv) (row' := row') (read := read) (unsend := unsend) .. =>
      obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
      exact ⟨rowsOk_set hr slot (unsend_row _ sv (rowsOk_get hr slot hsL) hA row' unsend).1, rfl, rfl⟩

theorem unsends_rows {cfg : Config P X} (key : U64) (remote : Endpoint) (hA : cfg.work_limit.val ≤ A.val) :
    ∀ (xs : List Queued) (sl sl' : slots.Slots (Pending S A) L), Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl xs sl' →
      RowsOk cfg sl.rows → RowsOk cfg sl'.rows ∧ sl'.order = sl.order ∧ sl'.count = sl.count := by
  intro xs
  induction xs with
  | nil => intro sl sl' h hr; unfold Unsends at h; subst h; exact ⟨hr, rfl, rfl⟩
  | cons x xs ih =>
    intro sl sl' h hr
    obtain ⟨sl1, h1, h2⟩ := h
    obtain ⟨r1, o1, c1⟩ := unsend1_rows (C := C) (Q := Q) key remote hA sl x sl1 h1 hr
    obtain ⟨r2, o2, c2⟩ := ih sl1 sl' h2 r1
    exact ⟨r2, o2.trans o1, c2.trans c1⟩

theorem release_unsent_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.release_unsent s key) (Inv cfg d) := by
  intro s' h'
  obtain ⟨xs, hxs, hall⟩ := h.queue
  cases release_unsent_spec s key xs hxs s' h' with
  | unknown _ same => subst same; exact h
  | @released remote sl q hrel =>
    have hq := hrel.holds; have hus := hrel.unsends
    obtain rfl := hrel.state
    exact Inv.frame h [.dns .output, .dns .lookups, .rows] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      · exact ⟨xs, hq, hall⟩
      · exact (unsends_rows key remote h.dims.2 xs _ _ hus h.rows).1)


theorem lose_connection_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.lose_connection s key) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_lose_connection_effect s s' key).mp h' with
  | .run (s1 := s1) (q := q) (release := release) (drop := drop) (lose := lose) .. =>
    have h1 := release_unsent_inv s key h s1 release
    obtain ⟨rows, walk, rfl⟩ := (DnsEffect.Lookup.lose_all_effect _ _ _ _).mp lose
    exact Inv.frame h1 [.dns .connectionCount, .dns .output, .dns .lookups, .dns .connections, .rows]
      (by inv_same) (by
        intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
        · exact drop_where_good _ _ _ h1.queue q drop
        · exact lose_from_rows walk h1.rows)

theorem abort_connection_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.abort_connection s key) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_abort_connection_effect s s' key).mp h' with
  | .closed (s1 := s1) (lose := lose) (close := close) .. =>
    exact enqueue_inv _ (Queued.Close key) (lose_connection_inv s key h s1 lose) trivial s' close
  | .kept .. => exact h

/-! ## The caller's other inputs -/

theorem reduce_udp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : Inv cfg d s) :
    Ok (Dns.reduce_udp s handle size) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_reduce_udp_effect s s' handle size).mp h' with
  | .missing .. => exact h
  | .outside .. => exact h
  | .refused .. => exact h
  | .reduced (slot := slot) (row := row) (read := read) (allow := allow) (reduce := reduce) .. =>
    obtain ⟨hsl, hrw⟩ := rows_index _ _ _ read
    have hrow : RowOk cfg row := by rw [hrw]; exact rowsOk_get h.rows slot hsl
    rw [DnsEffect.Lookup.reduce_allowed_eq, ok_eq_ok] at allow
    have hlt : size.val < row.udp_size.val := by
      unfold DnsEffect.Lookup.reduceAllowed at allow
      simp only [Bool.and_eq_true, decide_eq_true_eq] at allow
      scalar_tac
    cases (DnsEffect.Lib.dns_reduce_row_effect s s' slot size).mp reduce with
    | run read0 spend =>
      rw [read, ok_eq_ok] at read0
      subst read0
      refine spend_inv _ slot ?_ s' spend
      refine h.row slot _ ?_ rfl rfl rfl rfl
      have hud := hrow.udp_size_le
      exact {
        current := hrow.current,
        name_ok := hrow.name_ok,
        not_axfr := hrow.not_axfr,
        udp_size_le := (by simp only [DnsEffect.Lib.reducedRow]; omega),
        count_ok := countOk_of_same hrow.count_ok
          { sent := rfl, sent_count := rfl, udp_sends := rfl, tcp_sends := rfl,
            remaining_le := le_refl _ } }

theorem cancel_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (h : Inv cfg d s) :
    Ok (Dns.cancel s handle) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Lib.dns_cancel_effect s s' handle).mp h' with
  | .refunded (sl := sl) (q := q) (remove := remove) (drop := drop) .. =>
    obtain ⟨_, -, walk⟩ := (DnsEffect.Lookup.remove_handle_effect _ _ _ _).mp remove
    have hrows : sl.rows = s.lookups.rows := walk.rows
    exact Inv.frame h [.dns .clientCredits, .dns .output, .dns .lookups] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      exact drop_where_good _ _ _ h.queue q drop)
  | .owned (sl := sl) (q := q) (remove := remove) (drop := drop) .. =>
    obtain ⟨_, -, walk⟩ := (DnsEffect.Lookup.remove_handle_effect _ _ _ _).mp remove
    have hrows : sl.rows = s.lookups.rows := walk.rows
    exact Inv.frame h [.dns .output, .dns .lookups] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      exact drop_where_good _ _ _ h.queue q drop)

end DnsResolverInv
