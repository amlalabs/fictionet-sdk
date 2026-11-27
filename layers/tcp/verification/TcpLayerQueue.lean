import TcpLayerArrive
import Pool

/-! # The reset queue stays in its arena

The host holds the resets it owes for segments no connection took in a
ring on the owed arena (`owed`, `owed_start`, `owed_len`): the caller's
memory, read through `AsRef` and written through `AsMut` (`Memory`'s
`Owed`). `QueueOk` says the ring's first place is inside the arena and it
holds at most as many resets as the arena has places: what `prepare` reads
(`Slice.index_usize` at `owed_start`) and what `owe` and `take_owed` keep.
The arena is read and written in place as `PoolProofs.Lawful` says (both
traits show the same slice, and a slice of that length written back is
stored), the one fact of the caller's memory the host needs.

`QueueOk` is part of the TCP layer's relation: every call of the host that
changes its state keeps it.

* `new_queue`: the host `Tcp::new` builds meets it (`Tcp::new` refuses an
  owed arena with no place).
* `owe_queue`, `take_owed_queue`: the two functions that change the queue
  keep it.
* Every other function leaves the queue as it was or changes it only
  through those two: `write_reset_queue`, `write_chosen_queue`,
  `unsent_chosen_queue`, `deferred_chosen_queue` (`emit`, `unsent` and
  `deferred`); `offer_reset_queue`, `offer_queue`, `clear_deferred_queue`,
  `choose_len_loop_queue`, `choose_queue` (`prepare`);
  `take_queue`, `report_queue`, `arrive_queue` (`arrive`); `call_queue`,
  `connect_queue`, `listen_queue` (the API). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

-- Close a leaf whose state is the host `hq` is about, with only its rows,
-- turn, built segment or choice changed: `finp` for `h : ok r = ok (_, s')`,
-- `finq` for `h : ok r = ok (s', _)`, `fins` for `h : ok r = ok s'`.
set_option hygiene false in
macro "finp" : tactic => `(tactic| (rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq))
set_option hygiene false in
macro "finq" : tactic => `(tactic| (have e := (Prod.mk.inj (ok_inj h)).1; subst e; exact hq))
set_option hygiene false in
macro "fins" : tactic => `(tactic| (have e := ok_inj h; subst e; exact hq))

theorem update_len {α : Type} {v v' : Slice α} {i : Usize} {x : α}
    (h : Slice.update v i x = ok v') : v'.length = v.length := by
  by_cases hb : i.val < v.length
  · obtain ⟨w, hw, e⟩ := ok_of_spec (Slice.update_spec v i x hb)
    rw [hw] at h
    rw [← ok_inj h, e]
    simp
  · unfold Slice.update at h
    have : v.val[i.val]? = none := List.getElem?_eq_none (by simpa [Slice.length] using hb)
    rw [this] at h
    exact absurd h fail_not_ok

theorem after_lt {a size r : Usize} (h : after a size = ok r) (hs : a.val < size.val) :
    r.val < size.val := by
  unfold after at h
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    exact hlt
  · rw [← ok_inj h]
    have h0 : (0#usize).val = 0 := by simp
    omega

section host
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The ring's first place is inside the owed arena `owed`, and the ring
holds at most as many resets as the arena has places. -/
abbrev QueueOk (owed : Ow) (start len : Usize) : Prop :=
  start.val < (lw.view owed).length ∧ len.val ≤ (lw.view owed).length

/-- The queue of the host `s`. -/
abbrev HostOk (s : Tcp M Bf Rn Rw Ow) : Prop := QueueOk lw s.owed s.owed_start s.owed_len

theorem ite_ok {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α}
    (h : (if p then a else b) = ok r) (ha : a = ok r → P) (hb : b = ok r → P) : P := by
  split at h
  · exact ha h
  · exact hb h

theorem owe_with_ts_queue (s s' : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32)
    (h : Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s')
    (hq : HostOk lw s) : HostOk lw s' := by
  obtain ⟨back, hm, hback⟩ := lw.as_mut s.owed
  have keep : ∀ x : Slice Owed, x.length = (lw.view s.owed).length → ∀ n : Usize,
      n.val ≤ (lw.view s.owed).length →
      QueueOk lw (back x) s.owed_start n := by
    intro x hx n hn
    unfold QueueOk
    rw [hback x hx, hx]
    exact ⟨hq.1, hn⟩
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨places, bk⟩, hm', h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  rw [hm] at hm'
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hm')
  subst e1 e2
  split at h
  · rw [← ok_inj h]
    exact keep _ rfl _ hq.2
  · rename_i hn
    have hlt : s.owed_len.val < (lw.view s.owed).length := by
      have : ¬ (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hn
      rw [Slice.len_val] at this
      omega
    split at h
    · rw [← ok_inj h]
      exact keep _ rfl _ hq.2
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
      obtain ⟨n, hn, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      have := add_ok _ _ _ hn
      exact keep _ (update_len hp1) _ (by simp only [this]; simp; omega)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
      obtain ⟨n, hn, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      have := add_ok _ _ _ hn
      exact keep _ (update_len hp1) _ (by simp only [this]; simp; omega)

theorem take_owed_queue (s s' : Tcp M Bf Rn Rw Ow) (o : Owed)
    (hq : HostOk lw s) (h : Tcp.take_owed mem s = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.take_owed at h
  obtain ⟨places, hp, h⟩ := bind_ok_inv h
  rw [lw.as_ref] at hp
  have e := ok_inj hp
  subst e
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  have hd' := sub_ok _ _ _ hd
  have hs : s.owed_start.val < (Slice.len (lw.view s.owed)).val := by
    rw [Slice.len_val]; exact hq.1
  have ha' := after_lt ha hs
  rw [Slice.len_val] at ha'
  split at h <;> (
    have e := (Prod.mk.inj (ok_inj h)).2
    subst e
    exact ⟨ha', by dsimp only; rw [hd'.2]; have := hq.2; omega⟩)

theorem write_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_reset mem s out = ok (s', out')) : HostOk lw s' := by
  unfold Tcp.write_reset at h
  obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have e := (Prod.mk.inj (ok_inj h)).1
  subst e
  exact take_owed_queue lw s s1 o hq h1

theorem step_clock_queue (s s' : Tcp M Bf Rn Rw Ow) (now t : U64)
    (hq : HostOk lw s) (h : Tcp.step_clock mem s now = ok (t, s')) : HostOk lw s' := by
  unfold Tcp.step_clock at h
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact hq)

theorem write_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_chosen mem s now out = ok (s', out')) : HostOk lw s' := by
  unfold Tcp.write_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · finq
  · obtain ⟨⟨s1, o1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).1
    subst e
    exact write_reset_queue lw s0 s1 out o1 hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> finq

theorem unsent_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.unsent_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.unsent_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    rw [← ok_inj h]
    exact take_owed_queue lw s0 s1 o hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem deferred_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.deferred_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.deferred_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · simp only [lift, bind_ok] at h; fins
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem offer_reset_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) (hq : HostOk lw s) : HostOk lw s' := by
  unfold Tcp.offer_reset at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · finp
  · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have hq := step_clock_queue lw s s0 _ _ hq hsc
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · finp
    · split at h
      · finp
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s1, h1, h⟩ := bind_ok_inv h
        have q1 := owe_with_ts_queue lw _ s1 _ _ _ _ _ _ _ h1 hq
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
        · intro h
          have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1

theorem settle_listen_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) b s'
    (h : Tcp.settle_listen mem s at' = ok (b, s')) (hq : HostOk lw s) : HostOk lw s' := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => finp
  | some row =>
    obtain ⟨bc, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      cases o1 with
      | none => finp
      | some row1 =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        finp
    · finp

private theorem offer_plan_branch_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64)
    (row : conn.Conn Bf Rn) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) o s'
    (hq : HostOk lw s)
    (h : (if row.owes then do
        let (r, b) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
        if b then
          let (i, eff) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row with reset := r } s.key s.built eff
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key b1 eff
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            let t := row_mut_back (some c2)
            ok (none, { s with rows := t, built := b2, clock := i })
          else
            let i1 ← output.Built.length b2
            let t := row_mut_back (some c2)
            ok (some i1, { s with rows := t, prepared := (Prepared.Row at'), built := b2, clock := i })
        else
          let t := row_mut_back (some { row with reset := r })
          Tcp.offer_reset mem { s with rows := t } at' now
      else let t := row_mut_back (some row); ok (none, { s with rows := t })) = ok (o, s')) :
    HostOk lw s' := by
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · finp
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        finp
    · exact offer_reset_queue lw _ _ _ _ _ h hq
  · finp

theorem offer_after_tick_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now eff : U64) o s'
    (h : Tcp.offer_after_tick mem s at' now eff = ok (o, s')) (hq : HostOk lw s) : HostOk lw s' := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => finp
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    have hq1 : HostOk lw self1 := by
      split at hself1
      · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
        simp only [uncurry] at hself1
        rw [← ok_inj hself1]
        exact settle_listen_queue lw _ _ _ _ hset hq
      · rw [← ok_inj hself1]; exact hq
    obtain ⟨⟨o1, back1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    cases o1 with
    | none =>
      dsimp only at h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact hq1
    | some row2 =>
      dsimp only at h
      exact offer_plan_branch_queue lw self1 at' now row2 back1 o s' hq1 h

theorem offer_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.offer mem s at' now = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.offer at h
  obtain ⟨⟨o0, back0⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => dsimp only at h; finp
  | some row =>
    dsimp only at h
    split at h
    · obtain ⟨eff, _, h⟩ := bind_ok_inv h
      split at h
      · exact offer_after_tick_queue lw _ _ _ _ _ _ h hq
      · exact offer_plan_branch_queue lw s at' now row back0 o s' hq h
    · exact offer_plan_branch_queue lw s at' now row back0 o s' hq h

theorem clear_deferred_queue (s s' : Tcp M Bf Rn Rw Ow)
    (hq : HostOk lw s) (h : Tcp.clear_deferred mem s = ok s') : HostOk lw s' := by
  unfold Tcp.clear_deferred at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    fins
  · fins

theorem maybe_clear_deferred_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.maybe_clear_deferred mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.maybe_clear_deferred at h
  split at h
  · exact clear_deferred_queue lw _ _ hq h
  · rw [← ok_inj h]; exact hq

theorem choose_rows_cold_loop_queue (now : U64) (count : Usize) (k : Nat) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize) o s', count.val - seen.val ≤ k →
      HostOk lw s → Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_rows_cold_loop at h
    split at h
    · rename_i hlt; have : seen.val < count.val := hlt; omega
    · finp
  | succ k ih =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_rows_cold_loop at h
    split at h
    · rename_i hlt
      have hlt' : seen.val < count.val := hlt
      obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have q1 := offer_queue lw s at' now o1 s1 hq h1
      split at h
      · obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have := add_ok _ _ _ hs1
        simp at this
        split at h
        · exact ih _ _ _ _ _ (by omega) q1 h
        · exact ih _ _ _ _ _ (by omega) q1 h
      · split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1)
    · finp

theorem choose_rows_cold_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose_rows_cold mem s now = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.choose_rows_cold at h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨a, _, h⟩ := bind_ok_inv h
  exact choose_rows_cold_loop_queue lw _ _ _ s a 0#usize o s' (le_refl _) hq h

theorem choose_len_loop0_queue (now : U64) (count : Usize) (k : Nat) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize) o s', count.val - seen.val ≤ k →
      HostOk lw s → Tcp.choose_len_loop0 mem s now count at' seen = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_len_loop0 at h
    split at h
    · rename_i hlt
      have : seen.val < count.val := hlt
      omega
    · finp
  | succ k ih =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_len_loop0 at h
    split at h
    · rename_i hlt
      have hlt' : seen.val < count.val := hlt
      obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have q1 := offer_queue lw s at' now o1 s1 hq h1
      split at h
      · obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have := add_ok _ _ _ hs1
        simp at this
        split at h
        · exact ih _ _ _ _ _ (by omega) q1 h
        · exact ih _ _ _ _ _ (by omega) q1 h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact q1
    · finp

theorem choose_len_loop1_queue (now : U64) (count : Usize) (k : Nat) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize) o s', count.val - seen.val ≤ k →
      HostOk lw s → Tcp.choose_len_loop1 mem s now count at' seen = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_len_loop1 at h
    split at h
    · rename_i hlt
      have : seen.val < count.val := hlt
      omega
    · finp
  | succ k ih =>
    intro s at' seen o s' hk hq h
    unfold Tcp.choose_len_loop1 at h
    split at h
    · rename_i hlt
      have hlt' : seen.val < count.val := hlt
      obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have q1 := offer_queue lw s at' now o1 s1 hq h1
      split at h
      · obtain ⟨seen1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have := add_ok _ _ _ hs1
        simp at this
        split at h
        · exact ih _ _ _ _ _ (by omega) q1 h
        · exact ih _ _ _ _ _ (by omega) q1 h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact q1
    · finp

theorem choose_len_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose_len mem s now = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.choose_len at h
  split at h
  · obtain ⟨⟨eff, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q0 := step_clock_queue lw s s0 _ _ hq hsc
    obtain ⟨s1, h1, h⟩ := bind_ok_inv h
    have q1 : HostOk lw s1 := by
      split at h1
      · exact maybe_clear_deferred_queue lw s0 s1 eff q0 h1
      · rw [← ok_inj h1]; exact q0
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o2, s2⟩, h2, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have q2 := choose_rows_cold_queue lw s1 eff o2 s2 q1 h2
        cases o2 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q2
          · intro h
            have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q2
        | some p => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q2
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
        · intro h
          have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
    · obtain ⟨count, _, h⟩ := bind_ok_inv h
      obtain ⟨a, _, h⟩ := bind_ok_inv h
      exact choose_len_loop0_queue lw _ _ _ s1 a 0#usize o s' (le_refl _) q1 h
  · obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨a, _, h⟩ := bind_ok_inv h
    exact choose_len_loop1_queue lw _ _ _ s a 0#usize o s' (le_refl _) hq h

theorem choose_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose mem s now = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.choose at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have q1 := choose_len_queue lw s now o1 s1 hq h1
  cases o1 with
  | none =>
    have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      rw [hp] at h; have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
    | Reset =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
    | Row at' =>
      rw [hp] at h
      obtain ⟨o2, _, h⟩ := bind_ok_inv h
      cases o2 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
      | some _ => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1

theorem tick_row_for_take_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) b s'
    (hq : HostOk lw s) (h : Tcp.tick_row_for_take mem s at' now = ok (b, s')) : HostOk lw s' := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨t, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨self1, _⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq1 : HostOk lw self1 := by
    split at h1
    · obtain ⟨⟨_, self2⟩, hset, h1⟩ := bind_ok_inv h1
      simp only [uncurry] at h1
      have e := (Prod.mk.inj (ok_inj h1)).1; subst e
      exact settle_listen_queue lw _ _ _ _ hset hq
    · have e := (Prod.mk.inj (ok_inj h1)).1; subst e; exact hq
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have hq2 : HostOk lw self2 := by
    split at h2 <;> (rw [← ok_inj h2]; exact hq1)
  apply ite_ok h <;> (intro h; rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq2)

theorem take_general_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_general at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  cases r with
  | Err _ => finp
  | Ok decoded =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; finp
    · intro h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨o, _, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        apply ite_ok h
        · intro h; finp
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s1, h1, h⟩ := bind_ok_inv h
          rw [← (Prod.mk.inj (ok_inj h)).2]
          exact owe_with_ts_queue lw _ s1 _ _ _ _ _ _ _ h1 hq
      | some at' =>
        obtain ⟨⟨b_exp, s1⟩, htick, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have hq1 := tick_row_for_take_queue lw _ at' _ _ s1 hq htick
        have hq := hq1
        apply ite_ok h
        · intro h
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨s2, h2, h⟩ := bind_ok_inv h
              rw [← (Prod.mk.inj (ok_inj h)).2]
              exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq1
          | some _ =>
            obtain ⟨b0, _, h⟩ := bind_ok_inv h
            cases b0
            case true => simp only [↓reduceIte] at h; finp
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok h
              · intro h; finp
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                apply ite_ok h
                · intro h; finp
                · intro h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
                  have hq3 : HostOk lw s3 := by
                    split at hs3
                    · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                      simp only [uncurry] at hs3
                      rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                    · rw [← ok_inj hs3]; exact hq1
                  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
                  have hq4 : HostOk lw s4 := by
                    split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
                  obtain ⟨b2, _, h⟩ := bind_ok_inv h
                  cases b2 with
                  | true =>
                    simp only [↓reduceIte] at h
                    rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨_, _, h⟩ := bind_ok_inv h
                    obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                    rw [← (Prod.mk.inj (ok_inj h)).2]
                    exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
              have hq3 : HostOk lw s3 := by
                split at hs3
                · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                  simp only [uncurry] at hs3
                  rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                · rw [← ok_inj hs3]; exact hq1
              obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
              have hq4 : HostOk lw s4 := by
                split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
              obtain ⟨b2, _, h⟩ := bind_ok_inv h
              cases b2 with
              | true =>
                simp only [↓reduceIte] at h
                rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                rw [← (Prod.mk.inj (ok_inj h)).2]
                exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
        · intro h
          obtain ⟨b0, _, h⟩ := bind_ok_inv h
          cases b0
          case true => simp only [↓reduceIte] at h; finp
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok h
              · intro h; finp
              · intro h
                obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
                have hq3 : HostOk lw s3 := by
                  split at hs3
                  · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                    simp only [uncurry] at hs3
                    rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                  · rw [← ok_inj hs3]; exact hq1
                obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
                have hq4 : HostOk lw s4 := by
                  split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
                obtain ⟨b2, _, h⟩ := bind_ok_inv h
                cases b2 with
                | true =>
                  simp only [↓reduceIte] at h
                  rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                  rw [← (Prod.mk.inj (ok_inj h)).2]
                  exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
          · intro h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
            have hq3 : HostOk lw s3 := by
              split at hs3
              · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                simp only [uncurry] at hs3
                rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
              · rw [← ok_inj hs3]; exact hq1
            obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
            have hq4 : HostOk lw s4 := by
              split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
            obtain ⟨b2, _, h⟩ := bind_ok_inv h
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨s2, h2, h⟩ := bind_ok_inv h
              rw [← (Prod.mk.inj (ok_inj h)).2]
              exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4

theorem take_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take mem s n bytes syns now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  have hqr : ∀ t, HostOk lw { s0 with rows := t } := fun _ => hq
  apply ite_ok h
  · intro h
    iterate 24 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    apply ite_ok h
    · intro h
      obtain ⟨o, _, h⟩ := bind_ok_inv h
      cases o with
      | none => exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
      | some at' =>
        obtain ⟨⟨o1, bk⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        cases o1 with
        | none => exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
        | some row =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            apply ite_ok h
            · intro h
              iterate 12 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
              apply ite_ok h
              · intro h
                iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                apply ite_ok h
                · intro h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  apply ite_ok h
                  · intro h; finp
                  · intro h
                    iterate 10 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                    apply ite_ok h
                    · intro h; finp
                    · intro h
                      obtain ⟨_, _, h⟩ := bind_ok_inv h
                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                      simp only [uncurry] at h
                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                      simp only [uncurry] at h
                      apply ite_ok h <;> (intro h; finp)
                · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                apply ite_ok h
                · intro h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  apply ite_ok h
                  · intro h; finp
                  · intro h
                    iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨_, _, h⟩ := bind_ok_inv h
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    apply ite_ok h <;> (intro h; finp)
                · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
            · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
          · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
    · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h

theorem take_with_ce_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_with_ce mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_with_ce at h
  apply ite_ok h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_queue lw _ _ _ _ _ _ _ hq h

theorem report_queue (s s' : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hq : HostOk lw s) (h : Tcp.report mem s e = ok s') : HostOk lw s' := by
  unfold Tcp.report at h
  apply ite_ok h
  · intro h; fins
  · intro h
    obtain ⟨bs, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; fins
    · intro h
      obtain ⟨quoted, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h; fins
      · intro h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none => fins
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none => fins
          | some network =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; fins
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              -- the octets and shifts of the quoted ports and sequence number
              iterate 26 obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨o2, _, h⟩ := bind_ok_inv h
              cases o2 with
              | none => fins
              | some at' =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨o3, bk⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                cases o3 with
                | none => fins
                | some row =>
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨returned, listen⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨next, hnext, h⟩ := bind_ok_inv h
                  have nextQueue : HostOk lw next := by
                    split at hnext
                    · obtain ⟨⟨_, placed⟩, settle, hnext⟩ := bind_ok_inv hnext
                      simp only [uncurry] at hnext
                      rw [← ok_inj hnext]
                      exact settle_listen_queue lw _ _ _ _ settle hq
                    · rw [← ok_inj hnext]
                      exact hq
                  split at h <;> rw [← ok_inj h] <;> exact nextQueue

/-- The trait's `arrive` keeps the queue. -/
theorem arrive_queue (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) a s'
    (hq : HostOk lw s)
    (h : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now b = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e
        exact step_clock_queue lw _ _ _ _ hq hsc
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_with_ce_queue lw _ _ _ _ _ _ _ _ hq h1
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_queue lw _ _ _ _ _ _ _ hq h1
        · intro h
          obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have e := (Prod.mk.inj (ok_inj h)).2
          subst e
          exact step_clock_queue lw _ _ _ _ hq hsc
    · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw _ s0 _ _ hq hsc
      obtain ⟨s1, h1, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact report_queue lw _ _ _ hq h1
  all_goals
    obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).2; subst e
    exact step_clock_queue lw _ _ _ _ hq hsc

theorem call_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : Name)
    (c : fictionet_interface_streams.Call SendParams) x s'
    (hq : HostOk lw s) (h : Tcp.call mem s now nm c = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.call at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · finp
  · split at h
    · finp
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> finp

theorem flush_row_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (at' : Usize)
    (hq : HostOk lw s) (h : Tcp.flush_row_reset mem s at' = ok s') : HostOk lw s' := by
  unfold Tcp.flush_row_reset at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · fins
  · split at h
    · fins
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact owe_with_ts_queue lw _ s' _ _ _ _ _ _ _ h hq

theorem connect_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (ends : conn.Ends) (now : U64) x s'
    (hq : HostOk lw s) (h : Tcp.connect mem s at' ends now = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.connect at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · finp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · finp
    · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw s s0 _ _ hq hsc
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · finp
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h <;> finp

theorem listen_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (port : U16) (bound : conn.Bound) x s'
    (hq : HostOk lw s) (h : Tcp.listen mem s at' port bound = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.listen at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · finp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · finp
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · finp
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h <;> finp

theorem new_queue (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (h : Tcp.new mem config arenas key = ok (some s)) : HostOk lw s := by
  unfold Tcp.new at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact absurd (ok_inj h) (by simp)
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact absurd (ok_inj h) (by simp)
    · rw [lw.as_ref, bind_ok] at h
      simp only at h
      split at h
      · exact absurd (ok_inj h) (by simp)
      · rename_i hcond
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := Option.some.inj (ok_inj h)
          subst e
          have hpos : (lw.view arenas.owed).length ≠ 0 := by
            intro z
            apply hcond
            have hz : Slice.len (lw.view arenas.owed) = 0#usize := by
              apply UScalar.eq_of_val_eq
              rw [Slice.len_val, z]
              simp
            simp [hz]
          have h0 : (0#usize).val = 0 := by simp
          show (0#usize).val < (lw.view arenas.owed).length ∧
            (0#usize).val ≤ (lw.view arenas.owed).length
          exact ⟨by omega, by omega⟩
        · exact absurd (ok_inj h) (by simp)

end host

end TcpLayerQueue
