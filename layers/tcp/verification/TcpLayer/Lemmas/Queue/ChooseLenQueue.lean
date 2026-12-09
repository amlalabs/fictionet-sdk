import Pool
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.ClearDeferred

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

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
  `choose_len_loop_queue` (`prepare`);
  `take_queue`, `report_queue`, `arrive_queue` (`arrive`). -/

-- Close a leaf whose state is the host `hq` is about, with only its rows,
-- turn, built segment or choice changed: `finp` for `h : ok r = ok (_, s')`,
-- `finq` for `h : ok r = ok (s', _)`, `fins` for `h : ok r = ok s'`.
set_option hygiene false in
macro "finp" : tactic => `(tactic| (rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq))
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
  simp only [TcpEffect.after_eq] at h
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
  cases advises : TcpEffect.Tcp.replyAdvises reply
  case true =>
    rw [TcpEffect.Tcp.replyAdvises_true advises, TcpEffect.Tcp.owe_with_ts_advise] at h
    rw [← ok_inj h]
    exact hq
  simp only [TcpEffect.Tcp.owe_with_ts_eq, advises, Bool.false_eq_true, ↓reduceIte] at h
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
  simp only [TcpEffect.Tcp.take_owed_eq] at h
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

theorem step_clock_queue (s s' : Tcp M Bf Rn Rw Ow) (now t : U64)
    (hq : HostOk lw s) (h : Tcp.step_clock mem s now = ok (t, s')) : HostOk lw s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact hq)

theorem offer_reset_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) (hq : HostOk lw s) : HostOk lw s' := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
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
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => finp
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨o1, back1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    cases o1 with
    | none =>
      dsimp only at h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact hq
    | some row2 =>
      dsimp only at h
      exact offer_plan_branch_queue lw
        { s with rows := t, reports_owed := b, advice_owed := b1, clock := eff }
        at' now row2 back1 o s' hq h

theorem offer_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.offer mem s at' now = ok (o, s')) : HostOk lw s' := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨o0, back0⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => dsimp only at h; finp
  | some row =>
    dsimp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, _, h⟩ := bind_ok_inv h
      split at h
      · exact offer_after_tick_queue lw _ _ _ _ _ _ h hq
      · exact offer_plan_branch_queue lw s at' now row back0 o s' hq h
    · exact offer_plan_branch_queue lw s at' now row back0 o s' hq h

theorem clear_deferred_queue (s s' : Tcp M Bf Rn Rw Ow)
    (hq : HostOk lw s) (h : Tcp.clear_deferred mem s = ok s') : HostOk lw s' := by
  simp only [TcpEffect.Tcp.clear_deferred_eq] at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    fins
  · fins

theorem maybe_clear_deferred_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.maybe_clear_deferred mem s now = ok s') : HostOk lw s' := by
  simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact clear_deferred_queue lw _ _ hq h
  · rw [← ok_inj h]; exact hq

theorem choose_rows_cold_loop_queue (now : U64) (count : Usize) (k : Nat) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize) o s', count.val - seen.val ≤ k →
      HostOk lw s → Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' seen o s' hk hq h
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
    split at h
    · rename_i hlt; have : seen.val < count.val := hlt; omega
    · finp
  | succ k ih =>
    intro s at' seen o s' hk hq h
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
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
  simp only [TcpEffect.Tcp.choose_rows_cold_eq] at h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨a, _, h⟩ := bind_ok_inv h
  exact choose_rows_cold_loop_queue lw _ _ _ s a 0#usize o s' (le_refl _) hq h

theorem choose_len_loop0_queue (now : U64) (count start : Usize) (k : Nat)
    (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      HostOk lw s → Tcp.choose_len_loop0 mem now s count start at' = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q1 := offer_queue lw s at' now o1 s1 hq h1
    split at h
    · obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact q1
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact q1

theorem choose_len_loop1_queue (now : U64) (count start : Usize) (k : Nat)
    (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      HostOk lw s → Tcp.choose_len_loop1 mem now s count start at' = ok (o, s') → HostOk lw s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop1_eq] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q1 := offer_queue lw s at' now o1 s1 hq h1
    split at h
    · obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact q1
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact q1

theorem choose_len_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose_len mem s now = ok (o, s')) : HostOk lw s' := by
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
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
      split at h
      · rename_i hpos
        obtain ⟨start, hstart, h⟩ := bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
        exact choose_len_loop0_queue lw _ count start count.val hslt s1 start o s' hslt
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) q1 h
      · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
  · obtain ⟨count, _, h⟩ := bind_ok_inv h
    split at h
    · rename_i hpos
      obtain ⟨start, hstart, h⟩ := bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
      exact choose_len_loop1_queue lw _ count start count.val hslt s start o s' hslt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hq h
    · finp

end host
end TcpLayerQueue
