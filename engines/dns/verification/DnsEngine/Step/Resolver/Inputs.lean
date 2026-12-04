import DnsEngine.Lemmas.Resolver.ReleaseUnsent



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
    question := [⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩],
    answer := [],
    authority := [],
    additional := [] } ⟨[], ⟨req.question.qtype.val, by scalar_tac⟩, ⟨0, by decide⟩⟩ rfl rfl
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

theorem begin_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (req : Lookup S) (hv : lookup.valid req = ok true) (h : Inv cfg d s) :
    Ok (Dns.begin s req) (Inv cfg d) := by
  intro s' h'
  unfold Dns.begin at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨unr, _, p, _hr18⟩ := h'; obtain ⟨back, hmut, p1, _hr19⟩ := _hr18
    obtain ⟨hp1, sl, hsl, _hr20⟩ := _hr19; obtain ⟨i, _, i1, _hr21⟩ := _hr20
    obtain ⟨_, i2, _, _hr22⟩ := _hr21; obtain ⟨i3, -, rfl⟩ := _hr22
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hn, hq⟩ := valid_row req hv
    have hrow : RowOk cfg p1 := by
      unfold lookup.begin at hp1
      ok_simp hp1
      obtain ⟨em, edns, -, rfl⟩ := hp1
      refine {
        current := rfl,
        name_ok := hn,
        not_axfr := hq,
        udp_size_le := ?_,
        count_ok := ⟨?_, fun j => ⟨⟨?_, ?_⟩, fun hj => ⟨?_, ?_⟩⟩⟩ }
      · simp only
        rw [h.config]
      · simp only; rw [h.config]; simp
      all_goals simp [recordOf, sendsIn]
    have hrows := take_free_rows _ _ sl hsl
    exact h.rows' rfl rfl (by rw [hrows]; exact rowsOk_set h.rows slot hrow) rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem admit_inv {cfg : Config P X} {d : List (U16 × U16)}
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

theorem lookup_inv {cfg : Config P X} {d : List (U16 × U16)}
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

theorem remove_opening_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (Dns.remove_opening s loc remote) (Inv cfg d) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl rfl

theorem established_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (c : Connection) (h : Inv cfg d s) :
    Ok (Dns.established s c) (Inv cfg d) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  obtain ⟨i, a, -, h'⟩ := h'
  refine remove_opening_inv _ _ _ ?_ s' h'
  exact h.same rfl rfl rfl rfl

theorem lose_same (p : Pending S A) (key now : U64) :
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

theorem lose_count (p : Pending S A) (key now : U64) :
    Ok (lookup.lose p key now) (SameCount p) := by
  intro p' h
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, -, rfl⟩ := h
    exact {
      sent := rfl,
      sent_count := rfl,
      udp_sends := rfl,
      tcp_sends := rfl,
      remaining_le := Nat.le_refl _ }
  · rw [ok_eq_ok] at h; subst h; exact {
    sent := rfl,
    sent_count := rfl,
    udp_sends := rfl,
    tcp_sends := rfl,
    remaining_le := Nat.le_refl _ }

theorem lose_all_loop_rows {cfg : Config P X} (key now : U64) :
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
      obtain ⟨a, ha, at1, _hr17⟩ := h; obtain ⟨-, h⟩ := _hr17
      refine ih _ at1 r h ?_
      show RowsOk cfg a
      split at ha
      · ok_simp ha
        obtain ⟨i, _, slot, _hr16⟩ := ha; obtain ⟨-, ha⟩ := _hr16
        split at ha
        · ok_simp ha
          obtain ⟨p, back, hmut, _hr15⟩ := ha; obtain ⟨p1, hp1, rfl⟩ := _hr15
          obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
          exact rowsOk_set hs slot (rowOk_of_same (rowsOk_get hs slot hsl) (lose_same _ _ _ p1 hp1)
            (lose_count _ _ _ p1 hp1))
        · rw [ok_eq_ok] at ha; subst ha; exact hs
      · rw [ok_eq_ok] at ha; subst ha; exact hs
    · rw [ok_eq_ok] at h; subst h; exact hs


/-- `Unsend1` keeps every row `RowOk` and the table's order and count. -/
theorem unsend1_rows {cfg : Config P X} (key : U64) (remote : Endpoint) (hA : cfg.work_limit.val ≤ A.val)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L)
    (h : Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl') (hr : RowsOk cfg sl.rows) :
    RowsOk cfg sl'.rows ∧ sl'.order = sl.order ∧ sl'.count = sl.count := by
  unfold Unsend1 at h
  split at h
  · subst h; exact ⟨hr, rfl, rfl⟩
  · obtain ⟨t0, t, rfl, _hr14⟩ := h; obtain ⟨ht, rfl⟩ := _hr14
    unfold Dns.unsend at ht
    ok_simp ht
    obtain ⟨at_, -, ht⟩ := ht
    split at ht
    · ok_simp ht
      obtain ⟨slot, -, ht⟩ := ht
      split at ht
      · ok_simp ht
        obtain ⟨p, _, sv, _hr12⟩ := ht; obtain ⟨_, p1, back, _hr13⟩ := _hr12
        obtain ⟨hmut, p2, hp2, rfl⟩ := _hr13
        obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        exact ⟨rowsOk_set hr slot (unsend_row _ sv (rowsOk_get hr slot hsL) hA p2 hp2).1, rfl, rfl⟩
      · rw [ok_eq_ok] at ht; subst ht; exact ⟨hr, rfl, rfl⟩
    · rw [ok_eq_ok] at ht; subst ht; exact ⟨hr, rfl, rfl⟩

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
  rcases release_unsent_spec s key xs hxs s' h' with ⟨-, rfl⟩ | ⟨remote, sl, q, ⟨-, rfl, hq, hus⟩⟩
  · exact h
  · exact Inv.frame h [.dns .output, .dns .lookups, .rows] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      · exact ⟨xs, hq, hall⟩
      · exact (unsends_rows key remote h.dims.2 xs _ _ hus h.rows).1)


theorem lose_connection_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.lose_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨s1, hs1, i, _hr10⟩ := h'; obtain ⟨a, _, q, _hr11⟩ := _hr10; obtain ⟨hq, sl, hsl, rfl⟩ := _hr11
  have h1 := release_unsent_inv s key h s1 hs1
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, _hr9⟩ := hsl; obtain ⟨hl, rfl⟩ := _hr9
  exact Inv.frame h1 [.dns .connection_count, .dns .output, .dns .lookups, .dns .connections, .rows]
    (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      · exact drop_where_good _ _ _ h1.queue q hq
      · exact lose_all_loop_rows key s1.now _ 0#usize _ hl h1.rows)

theorem abort_connection_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (Dns.abort_connection s key) (Inv cfg d) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, _, b1, _hr8⟩ := h'; obtain ⟨-, h'⟩ := _hr8
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact enqueue_inv _ (Queued.Close key) (lose_connection_inv s key h s1 hs1) trivial s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## The caller's other inputs -/

theorem reduce_udp_inv {cfg : Config P X} {d : List (U16 × U16)}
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
      obtain ⟨p, hp, allowed, _hr7⟩ := h'; obtain ⟨hal, h'⟩ := _hr7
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
        have _hs6 := hrow; have h1 := _hs6.current; have h2 := _hs6.name_ok; have h3 := _hs6.not_axfr
        have h4 := _hs6.udp_size_le; have h5 := _hs6.count_ok
        exact {
          current := h1,
          name_ok := h2,
          not_axfr := h3,
          udp_size_le := (by simp only; omega),
          count_ok := h5 }
      · rw [ok_eq_ok] at h'; subst h'; exact h
    · rw [ok_eq_ok] at h'; subst h'; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem remove_handle_loop_rows (handle : U64) :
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
      obtain ⟨slot, _, c1, _hr4⟩ := h; obtain ⟨_, sl1, hsl1, _hr5⟩ := _hr4; obtain ⟨at1, -, h⟩ := _hr5
      rw [ih _ _ _ r h]
      exact remove_at_rows _ sl at_ sl1 hsl1
    · rw [ok_eq_ok] at h; subst h; rfl

theorem cancel_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (handle : U64) (h : Inv cfg d s) :
    Ok (Dns.cancel s handle) (Inv cfg d) := by
  intro s' h'
  unfold Dns.cancel at h'
  ok_simp h'
  obtain ⟨credits, sl, hrh, h'⟩ := h'
  unfold lookup.remove_handle at hrh
  ok_simp hrh
  obtain ⟨at_, _, a, _hr2⟩ := hrh; obtain ⟨a1, i1, c, _hr3⟩ := _hr2; obtain ⟨hl, hmk⟩ := _hr3
  simp only [Prod.mk.injEq] at hmk
  obtain ⟨-, rfl⟩ := hmk
  have hrows : a = s.lookups.rows := remove_handle_loop_rows handle s.lookups 0#u64 at_ _ hl
  split at h'
  · ok_simp h'
    obtain ⟨i, _, q, _hr1⟩ := h'; obtain ⟨hq, rfl⟩ := _hr1
    exact Inv.frame h [.dns .client_credits, .dns .output, .dns .lookups] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      exact drop_where_good _ _ _ h.queue q hq)
  · ok_simp h'
    obtain ⟨q, hq, rfl⟩ := h'
    exact Inv.frame h [.dns .output, .dns .lookups] (by inv_same) (by
      intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf
      exact drop_where_good _ _ _ h.queue q hq)


end DnsResolverInv
