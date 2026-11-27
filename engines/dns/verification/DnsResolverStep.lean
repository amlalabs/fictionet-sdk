import DnsResolverTick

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

/-- An output `RunOk` allows: what `QueuedOk` says of the queued one. -/
def OutOk {P X : Usize} (cfg : Config P X) (d : List (U16 × U16)) : Output → Prop
  | .Query _ route id question opt => QueryOk cfg d route id question opt
  | .Failed _ why => why ≠ .NoData ∧ why ≠ .NameError
  | .Connect _ _ => True
  | .Close _ => True

/-- The entropy draw an input hands over, if any. -/
def drawsOf {S : Usize} : Input S → List (U16 × U16)
  | .Entropy id port => [(id, port)]
  | _ => []

/-! ## A new lookup -/

/-- RFC 1035 2.3.4, 4.2.1: a request `lookup::valid` accepts asks a valid
name and no zone transfer. -/
theorem valid_row {S : Usize} (req : Lookup S) (hv : lookup.valid req = ok true) :
    NameOk req.question.name ∧ req.question.qtype.val ≠ 252 := by
  obtain ⟨hn, hax, -, -⟩ := DnsEngineRetry.lookup_valid_rfc req hv
  refine ⟨hn, fun h252 => ?_⟩
  have := hax ⟨Dns.decodeHeader [], [⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩],
      [], [], []⟩ ⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩ rfl rfl
  exact this ⟨_, List.mem_singleton_self _, by simpa [Dns.RRType.axfr] using h252⟩ rfl

theorem take_free_rows {T : Type} {N : Usize} (inst : core.marker.Copy T) (s : slots.Slots T N) :
    Ok (slots.Slots.take_free inst s) (fun s' => s'.rows = s.rows) := by
  intro s' h
  unfold slots.Slots.take_free at h
  split at h
  · ok_simp h
    obtain ⟨_, -, rfl⟩ := h
    rfl
  · rw [ok_eq_ok] at h; subst h; rfl

theorem begin_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (hv : lookup.valid req = ok true) (h : Inv cfg d s) :
    Ok (Dns.begin s req) (Inv cfg d) := by
  intro s' h'
  unfold Dns.begin at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨unr, -, p, back, hmut, p1, hp1, sl, hsl, i, -, i1, -, i2, -, i3, -, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hn, hq⟩ := valid_row req hv
    have hrow : RowOk cfg p1 := by
      unfold lookup.begin at hp1
      ok_simp hp1
      obtain ⟨em, edns, -, rfl⟩ := hp1
      refine ⟨rfl, hn, hq, ?_, ?_, fun j => ⟨⟨?_, ?_⟩, fun hj => ⟨?_, ?_⟩⟩⟩
      · simp only
        rw [h.config]
      · simp only; rw [h.config]; simp
      all_goals simp [recordOf, sendsIn]
    have hrows := take_free_rows _ _ sl hsl
    exact h.rows' rfl rfl (by rw [hrows]; exact rowsOk_set h.rows slot hrow) rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem admit_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.admit s req) (Inv cfg d) := by
  intro s' h'
  unfold Dns.admit at h'
  ok_simp h'
  obtain ⟨b, hb, h'⟩ := h'
  split at h'
  · split at h'
    · exact enqueue_inv _ (Queued.Failed req.handle .Timeout) h timeout_ok s' h'
    · rename_i hbt _
      subst hbt
      exact begin_inv s req hb h s' h'
  · exact enqueue_inv _ (Queued.Failed req.handle .BadRequest) h
      (by constructor <;> intro h <;> cases h) s' h'

theorem lookup_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : Inv cfg d s) :
    Ok (Dns.lookup s req) (fun r => Inv cfg d r.2 ∧ ∀ x, r.1 = some x → OutOk cfg d x) := by
  intro r h'
  unfold Dns.lookup at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨h, fun x hx => by cases hx⟩
  · ok_simp h'
    obtain ⟨b1, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact ⟨admit_inv s req h s1 hs1, fun x hx => by cases hx⟩
    · rw [ok_eq_ok] at h'; subst h'
      refine ⟨h, fun x hx => ?_⟩
      simp only [Option.some.injEq] at hx
      subst hx
      constructor <;> intro h <;> cases h

/-! ## Connections -/

theorem remove_opening_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (Dns.remove_opening s loc remote) (Inv cfg d) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl rfl

theorem established_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (c : Connection) (h : Inv cfg d s) :
    Ok (Dns.established s c) (Inv cfg d) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  obtain ⟨i, a, -, h'⟩ := h'
  refine remove_opening_inv _ _ _ ?_ s' h'
  exact h.same rfl rfl rfl rfl

theorem lose_same {S A : Usize} (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameKey p) := by
  intro p' h
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem lose_count {S A : Usize} (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameCount p) := by
  intro p' h
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem lose_all_loop_rows {L S A P X : Usize} {cfg : Config P X} (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsOk cfg sl.rows → RowsOk cfg r.1) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ sl at_, Ok (f sl at_) (fun r => RowsOk cfg sl.rows → RowsOk cfg r.1))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsOk cfg sl.rows → RowsOk cfg r.1)
  · intro f ih sl at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, -, h⟩ := h
      refine ih _ at1 r h ?_
      show RowsOk cfg a
      split at ha
      · ok_simp ha
        obtain ⟨i, -, slot, -, ha⟩ := ha
        split at ha
        · ok_simp ha
          obtain ⟨p, back, hmut, p1, hp1, rfl⟩ := ha
          obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
          exact rowsOk_set hs slot (rowOk_of_same (rowsOk_get hs slot hsl) (lose_same _ _ _ p1 hp1)
            (lose_count _ _ _ p1 hp1))
        · rw [ok_eq_ok] at ha; subst ha; exact hs
      · rw [ok_eq_ok] at ha; subst ha; exact hs
    · rw [ok_eq_ok] at h; subst h; exact hs

theorem lose_connection_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.lose_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨i, a, -, q, hq, sl, hsl, rfl⟩ := h'
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, hl, rfl⟩ := hsl
  exact ⟨h.config, h.cfgOk, drop_where_good _ _ _ h.queue q hq,
    lose_all_loop_rows key s.now _ 0#usize _ hl h.rows, h.draw, h.dims⟩

theorem abort_connection_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.abort_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, -, b1, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact enqueue_inv _ (Queued.Close key) (lose_connection_inv s key h s1 hs1) trivial s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## The caller's other inputs -/

theorem spend_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.spend s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrow := rowsOk_get h.rows slot hsl
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, -, rfl⟩ := h'
    refine h.row slot _ ?_ rfl rfl rfl rfl
    have hv := u32_pred hi
    exact rowOk_of_same hrow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, by simp only; omega⟩
  · rw [ok_eq_ok] at h'; subst h'
    exact h.row slot _ hrow rfl rfl rfl rfl

theorem reduce_udp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : Inv cfg d s) :
    Ok (Dns.reduce_udp s handle size) (Inv cfg d) := by
  intro s' h'
  unfold Dns.reduce_udp at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨slot, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨p, hp, allowed, hal, h'⟩ := h'
      split at h'
      · rename_i hallowed
        subst hallowed
        obtain ⟨hsl, rfl⟩ := rows_index _ _ _ hp
        have hrow := rowsOk_get h.rows slot hsl
        unfold lookup.reduce_allowed at hal
        rw [ok_eq_ok] at hal
        have hlt : size.val < (s.lookups.rows.val[slot.val]'(by
            rw [s.lookups.rows.property]; exact hsl)).udp_size.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hal
          scalar_tac
        unfold Dns.reduce_row at h'
        ok_simp h'
        obtain ⟨p1, back, hmut, h'⟩ := h'
        obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        refine spend_inv _ slot ?_ s' h'
        refine h.row slot _ ?_ rfl rfl rfl rfl
        obtain ⟨h1, h2, h3, h4, h5⟩ := hrow
        exact ⟨h1, h2, h3, by simp only; omega, h5⟩
      · rw [ok_eq_ok] at h'; subst h'; exact h
    · rw [ok_eq_ok] at h'; subst h'; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem remove_handle_loop_rows {L S A : Usize} (handle : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Ok (lookup.remove_handle_loop sl handle credits at_) (fun r => r.1 = sl.rows) := by
  apply lookup.remove_handle_loop.fixpoint_induct handle
    (motive := fun f => ∀ sl credits at_, Ok (f sl credits at_) (fun r => r.1 = sl.rows))
  · exact Ok.admissible3 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize × U64) (fun sl _ _ r => r.1 = sl.rows)
  · intro f ih sl credits at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨slot, -, c1, -, sl1, hsl1, at1, -, h⟩ := h
      rw [ih _ _ _ r h]
      exact remove_at_rows _ sl at_ sl1 hsl1
    · rw [ok_eq_ok] at h; subst h; rfl

theorem cancel_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (h : Inv cfg d s) :
    Ok (Dns.cancel s handle) (Inv cfg d) := by
  intro s' h'
  unfold Dns.cancel at h'
  ok_simp h'
  obtain ⟨credits, sl, hrh, h'⟩ := h'
  unfold lookup.remove_handle at hrh
  ok_simp hrh
  obtain ⟨at_, -, a, a1, i1, c, hl, hmk⟩ := hrh
  simp only [Prod.mk.injEq] at hmk
  obtain ⟨-, rfl⟩ := hmk
  have hrows : a = s.lookups.rows := remove_handle_loop_rows handle s.lookups 0#u64 at_ _ hl
  split at h'
  · ok_simp h'
    obtain ⟨i, -, q, hq, rfl⟩ := h'
    exact ⟨h.config, h.cfgOk, drop_where_good _ _ _ h.queue q hq,
      by simp only; rw [hrows]; exact h.rows, h.draw, h.dims⟩
  · ok_simp h'
    obtain ⟨q, hq, rfl⟩ := h'
    exact ⟨h.config, h.cfgOk, drop_where_good _ _ _ h.queue q hq,
      by simp only; rw [hrows]; exact h.rows, h.draw, h.dims⟩

/-! ## A reply -/

/-- `replied` writes only a row's `server_next`. -/
theorem replied_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (reply.Dns.replied s slot server) (Inv cfg d) := by
  intro s' h'
  unfold reply.Dns.replied at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, back, hmut, a, -, rfl⟩ := h'
    obtain ⟨hs, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hs) ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem restart_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.restart s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.restart at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, rfl⟩ := h'
  have hi1 := clear_queries_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem retry_classic_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_classic s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_classic at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, h'⟩ := h'
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem retry_tcp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_tcp s slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.retry_tcp at h'
  ok_simp h'
  obtain ⟨s1, hs1, row, back, hmut, i, -, h'⟩ := h'
  obtain ⟨o, -, h'⟩ := h'
  have hi1 := restart_inv s slot h s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine spend_inv _ slot ?_ s' h'
  refine hi1.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get hi1.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem leave_round_same {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameKey p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem leave_round_count {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameCount p) := by
  intro p' h
  unfold lookup.leave_round at h
  ok_simp h
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem remove_server_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.remove_server s at_ slot server) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.remove_server at h'
  ok_simp h'
  obtain ⟨p, -, b, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨tried, -, row, back, hmut, i, -, i1, -, row1, hrow1, row2, hrow2, h'⟩ := h'
    obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hk1 := leave_round_same _ server row1 hrow1
    have hc1 := leave_round_count _ server row1 hrow1
    have hk2 : SameKey row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl⟩)
    have hc2 : SameCount row1 row2 := by
      split at hrow2 <;> (rw [ok_eq_ok] at hrow2; subst hrow2; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩)
    refine spend_inv _ slot ?_ s' h'
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hsl)
      ((SameKey.trans ⟨rfl, rfl, rfl⟩ hk1).trans (hk2.trans ⟨rfl, rfl, rfl⟩))
      ((SameCount.trans ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩ hc1).trans (hc2.trans ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩))
  · exact finish_inv s at_ _ h no_servers_ok s' h'

theorem consume_attempt_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (id : U16) (h : Inv cfg d s) :
    Ok (retry.Dns.consume_attempt s slot route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.consume_attempt at h'
  ok_simp h'
  obtain ⟨row, back, hmut, i, a, -, rfl⟩ := h'
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine h.row slot _ ?_ rfl rfl rfl rfl
  exact rowOk_of_same (rowsOk_get h.rows slot hsl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem server_fault_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16)
    (h : Inv cfg d s) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.server_fault at h'
  ok_simp h'
  obtain ⟨s1, hs1, h'⟩ := h'
  have hi1 := remove_server_inv s at_ slot server h s1 hs1
  split at h'
  · exact consume_attempt_inv s1 slot route id hi1 s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact hi1

theorem record_rtt_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : Inv cfg d s) :
    Ok (rtt.Dns.record_rtt s slot route) (Inv cfg d) := by
  intro s' h'
  unfold rtt.Dns.record_rtt at h'
  split at h'
  · ok_simp h'
    obtain ⟨o, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · unfold rtt.Dns.remember at h'
      ok_simp h'
      obtain ⟨sl, -, sl1, -, sl2, -, rfl⟩ := h'
      exact h.same rfl rfl rfl rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-- `Dns::take_reply` keeps the invariant. -/
theorem take_reply_inv {B : Type} {L S A C Q P X R : Usize} {cfg : Config P X}
    {d : List (U16 × U16)} (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) (msg : message.Message B R) (h : Inv cfg d s) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold reply.Dns.take_reply at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨slot, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨server, -, p, -, ha, -, h'⟩ := h'
      split at h'
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact finish_inv s at_ _ h truncated_ok s1 hs1
      · unfold reply.Dns.again_over_tcp at h'
        ok_simp h'
        obtain ⟨p1, -, i, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h truncated_ok s1 hs1
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact retry_tcp_inv s slot server h s1 hs1
      · unfold reply.Dns.again_classic at h'
        ok_simp h'
        obtain ⟨p1, -, b, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, s2, hs2, rfl⟩ := h'
          exact replied_inv s1 slot server (retry_classic_inv s slot h s1 hs1) s2 hs2
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h edns_unavailable_ok s1 hs1
      · ok_simp h'
        obtain ⟨i, -, s1, hs1, h'⟩ := h'
        have hi1 := server_fault_inv s at_ slot server route i h s1 hs1
        split at h' <;> (rw [ok_eq_ok] at h'; subst h'; exact hi1)
      · ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        exact record_rtt_inv s slot route h s1 hs1

/-! ## One call of `Dns::step` -/

theorem entropy_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (id port : U16) (h : Inv cfg d s) :
    Ok (Dns.entropy s id port) (Inv cfg (d ++ [(id, port)])) := by
  have hm : ∀ x ∈ d, x ∈ d ++ [(id, port)] := fun x hx => List.mem_append_left _ hx
  intro s' h'
  unfold Dns.entropy at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'
    have h2 := inv_mono hm h
    refine ⟨h2.config, h2.cfgOk, h2.queue, h2.rows, fun i p hd => ?_, h2.dims⟩
    simp only [Option.some.injEq] at hd
    rw [hd]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [ok_eq_ok] at h'; subst h'; exact inv_mono hm h

theorem outOk_of_queued {P X : Usize} {cfg : Config P X} {d : List (U16 × U16)} (x : Queued)
    (hx : QueuedOk cfg d x) : Ok (Queued.emit x) (OutOk cfg d) := by
  intro o h
  unfold Queued.emit at h
  cases x <;> (rw [ok_eq_ok] at h; subst h; exact hx)

/-- Every call of `Dns::step` keeps the invariant, with the draw it hands over,
and returns only an output `RunOk` allows. -/
theorem step_contract {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (input : Input S) (h : Inv cfg d s) :
    Ok (Dns.step s input) (fun r => Inv cfg (d ++ drawsOf input) r.2 ∧
      ∀ x, r.1 = some x → OutOk cfg d x) := by
  have hnil : ∀ {s' : Dns L S A C Q P X}, Inv cfg d s' → Inv cfg (d ++ []) s' := fun h => by
    rw [List.append_nil]; exact h
  intro r h'
  unfold Dns.step at h'
  cases input with
  | Lookup req =>
    obtain ⟨h1, h2⟩ := lookup_inv s req h r h'
    exact ⟨hnil h1, h2⟩
  | PartialRead _ =>
    rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | Established c =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (established_inv s c h s1 hs1), fun x hx => by cases hx⟩
  | Closed key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (lose_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ConnectFailed loc remote =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (remove_opening_inv s loc remote h s1 hs1), fun x hx => by cases hx⟩
  | AbortConnection key =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (abort_connection_inv s key h s1 hs1), fun x hx => by cases hx⟩
  | ServerIdlePolicy ms =>
    rw [ok_eq_ok] at h'; subst h'
    exact ⟨hnil (h.same rfl rfl rfl rfl), fun x hx => by cases hx⟩
  | Entropy id port =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨entropy_inv s id port h s1 hs1, fun x hx => by cases hx⟩
  | Drain =>
    ok_simp h'
    obtain ⟨o, q, hpop, h'⟩ := h'
    obtain ⟨hq, ho⟩ := qgood_pop h.queue _ hpop
    have hs' : Inv cfg d { s with output := q } := h.output rfl hq rfl rfl
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil hs', fun x hx => by cases hx⟩
    · rename_i queued
      ok_simp h'
      obtain ⟨o1, ho1, rfl⟩ := h'
      refine ⟨hnil hs', fun x hx => ?_⟩
      simp only [Option.some.injEq] at hx
      subst hx
      exact outOk_of_queued queued (ho queued rfl) o1 ho1
  | Tick elapsed =>
    ok_simp h'
    obtain ⟨i, -, h'⟩ := h'
    split at h'
    · ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
      exact ⟨hnil (tick_inv s elapsed h s1 hs1), fun x hx => by cases hx⟩
    · rw [ok_eq_ok] at h'; subst h'; exact ⟨hnil h, fun x hx => by cases hx⟩
  | ReduceUdp handle size =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (reduce_udp_inv s handle size h s1 hs1), fun x hx => by cases hx⟩
  | Cancel handle =>
    ok_simp h'; obtain ⟨s1, hs1, rfl⟩ := h'
    exact ⟨hnil (cancel_inv s handle h s1 hs1), fun x hx => by cases hx⟩

end DnsResolverInv
