import Library
import FictionetLayerTcp
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Arrive.HoldEarly
import TcpLayer.Effect.Arrive.RecordSackRecent
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `Conn::arrive_text`, the one place proofs read it

`arrive_text` runs the seventh and eighth checks of RFC 9293 §3.10.7.4 on an
acceptable segment. A row takes text only in ESTABLISHED, FIN-WAIT-1 and
FIN-WAIT-2 (`takesText`). The segment's text starts at its sequence number
lifted to 64 bits, one past it for a SYN. In order:

1. URG (`ArriveTextUrgent`): a row that takes text and has no FIN yet notes
   the urgent pointer (`note_urgent`).
2. The text (`ArriveTextText`): text in an open window is taken
   (`take_text`, which answers whether all of it was); with no text, the
   segment is whole when it sits at RCV.NXT, and a FIN beyond RCV.NXT owes
   an ACK.
3. The FIN (`ArriveTextFin`): after whole text, `arrive_fin` when RCV.NXT is
   below the edge or the FIN is already taken, else an ACK is owed; after
   text not taken whole, the FIN is held at its place (`hold_fin`).
4. The limit (`ArriveTextLimit`): a row whose RCV.NXT reached `seq.LIMIT` is
   reset (`reset`).

`arrive_text_effect` states a run as `ArriveTextRun`. It is the only proof
that unfolds `arrive.Conn.arrive_text`. A proof that has a run reads it with
`cases (arrive_text_effect …).mp run`; a proof that needs one builds it with
`(arrive_text_effect …).mpr (.run …)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open Library (bind_ok_inv ok_of_spec)

/-- `hold_fin`'s scan over the held runs of the row `c`, from index `i` (the
translated loop takes the row's fields one by one). -/
abbrev holdFinLoop {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) (i : Usize) : Result (conn.Conn B E) :=
  arrive.Conn.hold_fin_loop iR iM eR eM c.incarnation.state
      c.incarnation.ack_owed c.incarnation.idle c.incarnation.resend
      c.incarnation.keep_alive_owed c.incarnation.ts_recent
      c.incarnation.cold_mask c.incarnation.has_rx_ack_window
      c.incarnation.last_rx_ack_window c.incarnation.last_ack_sent
      c.incarnation.last_send c.incarnation.ends
      c.incarnation.tx_base_sum c.incarnation.tx_max_len
      c.incarnation.agreed c.incarnation.timers c.incarnation.send
      c.incarnation.recv.next c.incarnation.recv.edge
      c.incarnation.recv.irs c.incarnation.recv.urgent
      c.incarnation.recv.unacknowledged c.incarnation.recv.fin
      c.incarnation.congestion c.incarnation.rtt c.incarnation.min_rtt_sample
      c.incarnation.rtt_config c.incarnation.opened c.incarnation.isn
      c.incarnation.probes_unanswered c.incarnation.probe_answered c.incarnation.tw_at_far
      c.incarnation.last_heard c.incarnation.keep_alive_from c.incarnation.last_keep_alive
      c.incarnation.outstanding_since c.incarnation.keep_alive_at
      c.incarnation.user_timeout_at c.incarnation.soft_error
      c.incarnation.retrans c.incarnation.karn c.incarnation.challenge
      c.incarnation.ecn c.incarnation.send_cold
      c.incarnation.recv_cold.consumed
      c.incarnation.recv_cold.urgent_signaled
      c.incarnation.recv_cold.early_last
      c.incarnation.recv_cold.ts_recent_at
      c.incarnation.recv_cold.sack_recent
      c.incarnation.recv_cold.sack_recent_len
      c.incarnation.recv_cold.early_fin
      c.incarnation.recv_cold.invalid_ack_at c.incarnation.cc
      c.incarnation.isn_chosen_at c.recovery_exit c.settings c.next_rtt_config c.orphaned c.owes c.changed
      c.now c.bound c.reset c.generation c.reports c.reopen
      c.sacked c.send_buffer c.recv_buffer c.early at_ i

theorem refresh_cold_mask_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := mask } := by
  have hex : ∃ d, conn.Conn.refresh_cold_mask iR iM eR eM c = ok d := by
    simp only [conn.Conn.refresh_cold_mask_eq]
    have mkMatch : ∀ {α β : Type} (r : Result α) (f : α → Result β),
        (∃ a, r = ok a ∧ ∃ d, f a = ok d) → ∃ d, (r >>= f) = ok d := by
      rintro α β r f ⟨a, ha, d, hd⟩
      refine ⟨d, ?_⟩
      rw [ha]
      simpa [Bind.bind, bind_ok] using hd
    apply mkMatch
    · refine ⟨(c.incarnation.congestion.recovery, match c.incarnation.congestion.recovery with | .Fast => true | _ => false),
        by cases c.incarnation.congestion.recovery <;> rfl, ?_⟩
      have htimeout : (match c.incarnation.congestion.recovery with
          | .None => ok false
          | .Fast => ok false
          | .Timeout => ok true : Result Bool) =
          ok (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
        cases c.incarnation.congestion.recovery <;> rfl
      apply mkMatch
      · refine ⟨_, htimeout, ?_⟩
        apply mkMatch
        · refine ⟨(c.settings.hop_limit, c.settings.hop_limit.isSome), by cases c.settings.hop_limit <;> rfl, ?_⟩
          apply mkMatch
          · refine ⟨(c.incarnation.ecn.enabled, match c.incarnation.ecn.enabled with | .Off => false | .On => true),
              by cases c.incarnation.ecn.enabled <;> rfl, ?_⟩
            apply mkMatch
            · refine ⟨(c.incarnation.agreed.ecn, match c.incarnation.agreed.ecn with | .Off => false | .On => true),
                by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
              apply mkMatch
              · refine ⟨(c.incarnation.state, match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false),
                  by cases c.incarnation.state <;> rfl, ?_⟩
                apply mkMatch
                · refine ⟨(c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .Off => false | .On => true),
                    by cases c.incarnation.agreed.stamps <;> rfl, ?_⟩
                  apply mkMatch
                  · refine ⟨(c.settings.algorithm, match c.settings.algorithm with | .Reno => true | .Cubic => false),
                      by cases c.settings.algorithm <;> rfl, ?_⟩
                    apply mkMatch
                    · refine ⟨match c.incarnation.agreed.ecn with | .Off => false | .On => true,
                        by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
                      apply mkMatch
                      · refine ⟨match c.settings.algorithm with | .Reno => true | .Cubic => false,
                          by cases c.settings.algorithm <;> rfl, ?_⟩
                        simp only [lift, bind_ok]
                        obtain ⟨y, hy, _⟩ := ok_of_spec
                          (UScalar.ShiftLeft_IScalar_spec _ 1#i32 (UScalar.size .U8) (by decide) (by decide) rfl)
                        rw [hy, bind_ok]
                        exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hex
  have hmask : ∃ mask : U8, d = { c with incarnation.cold_mask := mask } := by
    simp only [conn.Conn.refresh_cold_mask_eq] at hd
    obtain ⟨⟨r, _⟩, hr, hd⟩ := bind_ok_inv hd
    have hr_eq : r = c.incarnation.congestion.recovery := by
      cases hx : c.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (Result.ok_injective hr)).1.symm
    subst hr_eq
    obtain ⟨_, _, hd⟩ := bind_ok_inv hd
    obtain ⟨⟨o, b⟩, ho, hd⟩ := bind_ok_inv hd
    have ho_eq : o = c.settings.hop_limit := by
      cases hx : c.settings.hop_limit <;> rw [hx] at ho <;> exact (Prod.mk.inj (Result.ok_injective ho)).1.symm
    subst ho_eq
    obtain ⟨⟨e, b1⟩, he, hd⟩ := bind_ok_inv hd
    have he_eq : e = c.incarnation.ecn.enabled := by
      cases hx : c.incarnation.ecn.enabled <;> rw [hx] at he <;> exact (Prod.mk.inj (Result.ok_injective he)).1.symm
    subst he_eq
    obtain ⟨⟨e1, b2⟩, he1, hd⟩ := bind_ok_inv hd
    have he1_eq : e1 = c.incarnation.agreed.ecn := by
      cases hx : c.incarnation.agreed.ecn <;> rw [hx] at he1 <;> exact (Prod.mk.inj (Result.ok_injective he1)).1.symm
    subst he1_eq
    obtain ⟨⟨s, _⟩, hs, hd⟩ := bind_ok_inv hd
    have hs_eq : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> rw [hx] at hs <;> exact (Prod.mk.inj (Result.ok_injective hs)).1.symm
    subst hs_eq
    obtain ⟨⟨s1, _⟩, hs1, hd⟩ := bind_ok_inv hd
    have hs1_eq : s1 = c.incarnation.agreed.stamps := by
      cases hx : c.incarnation.agreed.stamps <;> rw [hx] at hs1 <;> exact (Prod.mk.inj (Result.ok_injective hs1)).1.symm
    subst hs1_eq
    obtain ⟨⟨a, b3⟩, ha, hd⟩ := bind_ok_inv hd
    have ha_eq : a = c.settings.algorithm := by
      cases hx : c.settings.algorithm <;> rw [hx] at ha <;> exact (Prod.mk.inj (Result.ok_injective ha)).1.symm
    subst ha_eq
    obtain ⟨b4, -, hd⟩ := bind_ok_inv hd
    obtain ⟨b5, -, hd⟩ := bind_ok_inv hd
    simp only [lift, bind_ok] at hd
    obtain ⟨i2, -, hd⟩ := bind_ok_inv hd
    exact ⟨_, (Result.ok_injective hd).symm⟩
  obtain ⟨mask, rfl⟩ := hmask
  exact ⟨mask, hd⟩

/-- The scan's outcomes, by shape: the row unchanged; the FIN kept at `at_`
with the run table rewritten and cut after the run that reaches it; or the
runs from the first one reaching `at_` dropped, no FIN kept and the cold
summary refreshed. -/
private theorem hold_fin_loop_cases {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) :
    ∀ (fuel : Nat) (i : Usize) (c' : conn.Conn B E), c.early.len.val - i.val ≤ fuel →
      holdFinLoop iR iM eR eM c at_ i = ok c' →
      c' = c ∨
        (∃ (tbl : E) (n : Usize),
          c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n } ∧
          0 < n.val ∧ n.val ≤ c.early.len.val) ∨
        ∃ (n : Usize) (mask : U8),
          conn.Conn.refresh_cold_mask iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n } = ok c' ∧
          c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := n } ∧
          n.val < c.early.len.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro i c' left run
    have done : ¬ i < c.early.len := fun h => by
      have : i.val < c.early.len.val := h
      omega
    unfold holdFinLoop arrive.Conn.hold_fin_loop at run
    rw [ite_eq_right done] at run
    exact Or.inl (Result.ok_injective run).symm
  | succ fuel ih =>
    intro i c' left run
    unfold holdFinLoop arrive.Conn.hold_fin_loop at run
    by_cases live : i < c.early.len
    · rw [ite_eq_left live] at run
      have below : i.val < c.early.len.val := live
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      obtain ⟨r, -, run⟩ := bind_ok_inv run
      by_cases reach : r.end >= at_
      · rw [ite_eq_left reach] at run
        by_cases starts : r.start < at_
        · rw [ite_eq_left starts] at run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨j, step, run⟩ := bind_ok_inv run
          have next : j.val = i.val + 1 := Library.add_val step
          exact Or.inr (Or.inl ⟨_, j, (Result.ok_injective run).symm, by omega, by omega⟩)
        · rw [ite_eq_right starts] at run
          have run' : conn.Conn.refresh_cold_mask iR iM eR eM
              { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i } = ok c' := run
          obtain ⟨mask, refreshed⟩ := refresh_cold_mask_eq iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i }
          have same := run'
          rw [refreshed] at same
          exact Or.inr (Or.inr ⟨i, mask, run', (Result.ok_injective same).symm, below⟩)
      · rw [ite_eq_right reach] at run
        obtain ⟨j, step, run⟩ := bind_ok_inv run
        have next : j.val = i.val + 1 := Library.add_val step
        exact ih j c' (by omega) run
    · rw [ite_eq_right live] at run
      exact Or.inl (Result.ok_injective run).symm

/-- `hold_fin`'s outcomes, by shape: the row unchanged; the FIN kept at `at_`
with the run table rewritten and cut to `n` runs; or held runs dropped down
to `n`, no FIN kept and the cold summary refreshed. -/
theorem hold_fin_cases {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    c' = c ∨
      (∃ (tbl : E) (n : Usize),
        c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n } ∧
        0 < n.val ∧ n.val ≤ c.early.len.val) ∨
      ∃ (n : Usize) (mask : U8),
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n } = ok c' ∧
        c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := n } ∧
        n.val < c.early.len.val := by
  unfold arrive.Conn.hold_fin at run
  split at run
  · exact Or.inl (Result.ok_injective run).symm
  · exact hold_fin_loop_cases iR iM eR eM c at_ c.early.len.val 0#usize c' (Nat.sub_le _ _) run

end TcpLayerTier1

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a row in `state` takes text: ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2. -/
def takesText : conn.State → Bool
  | .Established | .FinWait1 | .FinWait2 => true
  | _ => false

/-- The URG step: a row that takes text and has no FIN yet notes the urgent
pointer of a segment with URG, from RCV.NXT; any other row is kept. -/
inductive ArriveTextUrgent (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- URG on a row that takes text and has no FIN: `note_urgent`. -/
  | noted {row1 : conn.Conn B E}
      (readUrg : arrive.has seg.flags arrive.URG = ok true)
      (takes : takesText row.incarnation.state = true)
      (noFin : row.incarnation.recv.fin = false)
      (note : arrive.Conn.note_urgent iR iM eR eM row seg row.incarnation.recv.next = ok row1) :
      ArriveTextUrgent row seg row1
  /-- No URG, a row that takes no text, or a FIN already taken: kept. -/
  | kept {urg : Bool}
      (readUrg : arrive.has seg.flags arrive.URG = ok urg)
      (skip : urg = false ∨ takesText row.incarnation.state = false ∨ row.incarnation.recv.fin = true) :
      ArriveTextUrgent row seg row

/-- The text step on the row `row1` for a segment whose text starts at
`textPos`, on a row that takes text when `takes`: the row after it and
whether the segment was taken whole. -/
inductive ArriveTextText (row1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (textPos : U64) (takes : Bool) : conn.Conn B E → Bool → Prop
  /-- Text in an open window: `take_text`. -/
  | taken {window : U64} {whole : Bool} {row2 : conn.Conn B E}
      (takes_ : takes = true) (text : 0#usize < seg.text)
      (readWindow : conn.Conn.receive_window iR iM eR eM row1 = ok window)
      (open_ : 0#u64 < window)
      (take : arrive.Conn.take_text iR iM eR eM row1 seg bytes textPos = ok (whole, row2)) :
      ArriveTextText row1 seg bytes textPos takes row2 whole
  /-- Text in a shut window: nothing taken, not whole. -/
  | shut {window : U64}
      (takes_ : takes = true) (text : 0#usize < seg.text)
      (readWindow : conn.Conn.receive_window iR iM eR eM row1 = ok window)
      (shut : window = 0#u64) :
      ArriveTextText row1 seg bytes textPos takes row1 false
  /-- No text, at RCV.NXT: whole. -/
  | atNext (takes_ : takes = true) (empty : seg.text = 0#usize)
      (atNext : textPos = row1.incarnation.recv.next) :
      ArriveTextText row1 seg bytes textPos takes row1 true
  /-- No text, away from RCV.NXT: not whole; a FIN beyond RCV.NXT owes an ACK. -/
  | away {fin : Bool} (takes_ : takes = true) (empty : seg.text = 0#usize)
      (away : textPos ≠ row1.incarnation.recv.next)
      (readFin : arrive.has seg.flags arrive.FIN = ok fin) :
      ArriveTextText row1 seg bytes textPos takes
        { row1 with incarnation := { row1.incarnation with
            ack_owed := if fin && decide (textPos > row1.incarnation.recv.next) then true
              else row1.incarnation.ack_owed } }
        false
  /-- A row that takes no text: kept, and the segment counts as whole. -/
  | ignored (takes_ : takes = false) : ArriveTextText row1 seg bytes textPos takes row1 true

/-- The FIN step on the row `row2`, after text that was taken whole when
`whole`. -/
inductive ArriveTextFin (row2 : conn.Conn B E) (seg : arrive.Seg) (textPos : U64)
    (takes whole : Bool) : conn.Conn B E → Prop
  /-- A FIN after whole text, with RCV.NXT below the edge or the FIN taken: `arrive_fin`. -/
  | arrived {row3 : conn.Conn B E}
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (whole_ : whole = true)
      (pending : row2.incarnation.recv.fin = true ∨
        row2.incarnation.recv.next < row2.incarnation.recv.edge)
      (arrive : arrive.Conn.arrive_fin iR iM eR eM row2 = ok row3) :
      ArriveTextFin row2 seg textPos takes whole row3
  /-- A FIN after whole text, at the edge with no FIN taken: an ACK is owed. -/
  | acked
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (whole_ : whole = true)
      (noFin : row2.incarnation.recv.fin = false)
      (atEdge : row2.incarnation.recv.edge ≤ row2.incarnation.recv.next) :
      ArriveTextFin row2 seg textPos takes whole
        { row2 with incarnation := { row2.incarnation with ack_owed := true } }
  /-- A FIN after text not taken whole, on a row that takes text: held at its place. -/
  | held {finAt : U64} {row3 : conn.Conn B E}
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (part : whole = false)
      (takes_ : takes = true)
      (finAt_ : textPos + UScalar.cast .U64 seg.text = ok finAt)
      (hold : arrive.Conn.hold_fin iR iM eR eM row2 finAt = ok row3) :
      ArriveTextFin row2 seg textPos takes whole row3
  /-- No FIN, or a FIN on a row that takes no text after text not taken whole: kept. -/
  | kept {fin : Bool}
      (readFin : arrive.has seg.flags arrive.FIN = ok fin)
      (skip : fin = false ∨ (whole = false ∧ takes = false)) :
      ArriveTextFin row2 seg textPos takes whole row2

/-- The limit check on the row `row3`: reset when RCV.NXT reached `seq.LIMIT`. -/
inductive ArriveTextLimit (row3 : conn.Conn B E) : conn.Conn B E → Prop
  /-- RCV.NXT at or past the limit: `reset`. -/
  | reset {row4 : conn.Conn B E} (past : seq.LIMIT ≤ row3.incarnation.recv.next)
      (reset : arrive.Conn.reset iR iM eR eM row3 = ok row4) :
      ArriveTextLimit row3 row4
  /-- RCV.NXT below the limit: kept. -/
  | below (below : row3.incarnation.recv.next < seq.LIMIT) : ArriveTextLimit row3 row3

/-- A run of `arrive_text` on `row`: the text's place (`liftSeq`, one past
for a SYN), then the URG, text, FIN and limit steps. -/
inductive ArriveTextRun (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) :
    conn.Conn B E → Prop
  | run {position textPos : U64} {syn whole : Bool} {row1 row2 row3 row' : conn.Conn B E}
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (readSyn : arrive.has seg.flags arrive.SYN = ok syn)
      (textAt : position + core.convert.num.FromU64Bool.from syn = ok textPos)
      (urgent : ArriveTextUrgent iR iM eR eM row seg row1)
      (text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
        row2 whole)
      (fin : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state) whole row3)
      (limit : ArriveTextLimit iR iM eR eM row3 row') :
      ArriveTextRun row seg bytes row'

private theorem state_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
      conn.Conn B E) = row := rfl

private theorem ack_owed_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with ack_owed := row.incarnation.ack_owed } } :
      conn.Conn B E) = row := rfl

/-- Up to its limit check, `arrive_text` is its first steps: with the steps
before it reaching `row3`, it answers as the check on `row3` does. This is an
equation over the whole `Result`, so a failing `reset` is in it too. -/
theorem arrive_text_limit_eq {row row2 row3 row1 : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {position textPos : U64} {syn whole : Bool}
    (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
    (readSyn : arrive.has seg.flags arrive.SYN = ok syn)
    (textAt : position + core.convert.num.FromU64Bool.from syn = ok textPos)
    (urgent : ArriveTextUrgent iR iM eR eM row seg row1)
    (text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
      row2 whole)
    (finStep : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state) whole
      row3) :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes =
      if row3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM row3
      else ok row3 := by
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (row.incarnation.state, takesText row.incarnation.state))).trans ?_
  · cases row.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair, state_eta]
  rw [liftSeq, bind_ok, readSyn, bind_ok]
  simp only [lift, bind_ok]
  rw [textAt, bind_ok]
  -- The URG step.
  obtain ⟨urg, readUrg⟩ : ∃ urg, arrive.has seg.flags arrive.URG = ok urg := by
    cases urgent with
    | noted readUrg => exact ⟨_, readUrg⟩
    | kept readUrg => exact ⟨_, readUrg⟩
  rw [readUrg, bind_ok]
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok row1)).trans ?_
  · cases urgent with
    | noted readUrg' takes noFin note =>
      obtain rfl := Result.ok_injective (readUrg.symm.trans readUrg')
      split
      · exact note
      · rename_i off
        exfalso
        simp [takes, noFin] at off
    | kept readUrg' skip =>
      obtain rfl := Result.ok_injective (readUrg.symm.trans readUrg')
      split
      · rename_i on
        exfalso
        rcases skip with e | e | e <;> simp [e] at on
      · rfl
  rw [bind_ok]
  -- The text step.
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok (row2, whole))).trans ?_
  · cases text with
    | taken takes text readWindow open_ take =>
      split
      · rw [readWindow, bind_ok]
        split
        · rw [take, bind_ok]
          rfl
        · rename_i shut
          exact absurd open_ shut
      · rename_i off
        exfalso
        simp [takes, text] at off
    | shut takes text readWindow shut =>
      split
      · rw [readWindow, bind_ok]
        split
        · rename_i open_
          rw [shut] at open_
          exact absurd open_ (by decide)
        · rfl
      · rename_i off
        exfalso
        simp [takes, text] at off
    | atNext takes empty atNext =>
      have noText : ¬ (seg.text > 0#usize) := by rw [empty]; exact Nat.lt_irrefl _
      split
      · rename_i on
        exfalso
        simp [noText] at on
      · rw [bind_ok]
        rfl
    | @away fin takes empty away readFin =>
      have noText : ¬ (seg.text > 0#usize) := by rw [empty]; exact Nat.lt_irrefl _
      split
      · rename_i on
        exfalso
        simp [noText] at on
      · rw [readFin, bind_ok]
        by_cases ahead : (fin && decide (textPos > row1.incarnation.recv.next)) = true
        · simp only [ahead, ↓reduceIte, bind_ok, uncurry_apply_pair]
        · simp only [ahead, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    | ignored notTakes =>
      simp only [notTakes, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  -- The FIN step.
  obtain ⟨fin, readFin⟩ : ∃ fin, arrive.has seg.flags arrive.FIN = ok fin := by
    cases finStep with
    | arrived readFin => exact ⟨_, readFin⟩
    | acked readFin => exact ⟨_, readFin⟩
    | held readFin => exact ⟨_, readFin⟩
    | kept readFin => exact ⟨_, readFin⟩
  rw [readFin, bind_ok]
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok row3)).trans ?_
  · cases finStep with
    | arrived readFin' whole_ pending arrive =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · split
        · exact arrive
        · rename_i stay
          exfalso
          rcases pending with p | p <;> simp [p] at stay
      · rename_i off
        exfalso
        simp [whole_] at off
    | acked readFin' whole_ noFin atEdge =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · split
        · rename_i go
          exfalso
          simp only [noFin, Bool.false_or, decide_eq_true_eq] at go
          exact absurd atEdge (Nat.not_le_of_gt go)
        · rfl
      · rename_i off
        exfalso
        simp [whole_] at off
    | held readFin' part takes finAt hold =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · rename_i on
        exfalso
        simp [part] at on
      · split
        · rw [finAt, bind_ok]
          exact hold
        · rename_i off
          exfalso
          simp [takes] at off
    | kept readFin' skip =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · rename_i on
        exfalso
        rcases skip with e | ⟨e, _⟩ <;> simp [e] at on
      · split
        · rename_i on
          exfalso
          rcases skip with e | ⟨_, e⟩ <;> simp [e] at on
        · rfl
  rw [bind_ok]

/-- A `Run` is a run of `arrive_text`. -/
theorem arrive_text_of_run {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : ArriveTextRun iR iM eR eM row seg bytes row') :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row' := by
  cases run with
  | @run _ _ _ _ _ _ row3 _ liftSeq readSyn textAt urgent text finStep limit =>
  rw [arrive_text_limit_eq iR iM eR eM liftSeq readSyn textAt urgent text finStep]
  cases limit with
  | reset past reset =>
    have reached : row3.incarnation.recv.next >= seq.LIMIT := past
    simp only [reached, ↓reduceIte]
    exact reset
  | below below =>
    have stay : ¬ (row'.incarnation.recv.next >= seq.LIMIT) := fun past =>
      absurd past (Nat.not_le_of_gt below)
    simp only [stay, ↓reduceIte]

/-- A run of `arrive_text` is a `Run`. -/
theorem arrive_text_to_run {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row') :
    ArriveTextRun iR iM eR eM row seg bytes row' := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨state, takes⟩, readState, h⟩ := Library.bind_ok_inv h
  have stateTakes : (state, takes) = (row.incarnation.state, takesText row.incarnation.state) := by
    cases hx : row.incarnation.state <;> simp only [hx] at readState ⊢ <;>
      exact (Result.ok_injective readState).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateTakes
  simp only [uncurry_apply_pair, state_eta] at h
  obtain ⟨position, liftSeq, h⟩ := Library.bind_ok_inv h
  obtain ⟨syn, readSyn, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨textPos, textAt, h⟩ := Library.bind_ok_inv h
  obtain ⟨urg, readUrg, h⟩ := Library.bind_ok_inv h
  obtain ⟨row1, step1, h⟩ := Library.bind_ok_inv h
  have urgent : ArriveTextUrgent iR iM eR eM row seg row1 := by
    split at step1
    · rename_i go
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at go
      obtain ⟨⟨u, t⟩, f⟩ := go
      subst u
      exact .noted readUrg t f step1
    · rename_i stay
      rw [← Result.ok_injective step1]
      refine .kept readUrg ?_
      cases urg with
      | false => exact Or.inl rfl
      | true =>
        cases takes : takesText row.incarnation.state with
        | false => exact Or.inr (Or.inl rfl)
        | true =>
          right; right
          simpa [takes] using stay
  obtain ⟨⟨row2, whole⟩, step2, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
      row2 whole := by
    split at step2
    · rename_i go
      simp only [Bool.and_eq_true, decide_eq_true_eq] at go
      obtain ⟨takes_, text⟩ := go
      obtain ⟨window, readWindow, step2⟩ := Library.bind_ok_inv step2
      split at step2
      · rename_i open_
        obtain ⟨⟨whole', row2'⟩, take, step2⟩ := Library.bind_ok_inv step2
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .taken takes_ text readWindow open_ take
      · rename_i shut
        simp only [Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .shut takes_ text readWindow (by scalar_tac)
    · rename_i notText
      split at step2
      · rename_i takes_
        have empty : seg.text = 0#usize := by
          simp only [takes_, Bool.true_and, decide_eq_true_eq] at notText
          scalar_tac
        obtain ⟨⟨b2, b3⟩, inner, step2⟩ := Library.bind_ok_inv step2
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        split at inner
        · rename_i atNext
          simp only [Result.ok.injEq, Prod.mk.injEq] at inner
          obtain ⟨rfl, rfl⟩ := inner
          rw [ack_owed_eta]
          exact .atNext takes_ empty atNext
        · rename_i away
          obtain ⟨fin, readFin, inner⟩ := Library.bind_ok_inv inner
          obtain ⟨b5, owed, inner⟩ := Library.bind_ok_inv inner
          simp only [Result.ok.injEq, Prod.mk.injEq] at inner
          obtain ⟨rfl, rfl⟩ := inner
          have value : b5 = if fin && decide (textPos > row1.incarnation.recv.next) then true
              else row1.incarnation.ack_owed := by
            split at owed <;> simp_all
          subst value
          exact .away takes_ empty away readFin
      · rename_i takes_
        simp only [Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .ignored (by simpa using takes_)
  obtain ⟨fin, readFin, h⟩ := Library.bind_ok_inv h
  obtain ⟨row3, step3, h⟩ := Library.bind_ok_inv h
  have finStep : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state)
      whole row3 := by
    split at step3
    · rename_i go
      simp only [Bool.and_eq_true] at go
      obtain ⟨rfl, whole_⟩ := go
      split at step3
      · rename_i pending
        simp only [Bool.or_eq_true, decide_eq_true_eq] at pending
        exact .arrived readFin whole_ pending step3
      · rename_i stay
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at stay
        rw [← Result.ok_injective step3]
        exact .acked readFin whole_ stay.1 (Nat.le_of_not_lt stay.2)
    · rename_i notWhole
      split at step3
      · rename_i go
        simp only [Bool.and_eq_true] at go
        obtain ⟨rfl, takes_⟩ := go
        obtain ⟨finAt, finAt_, hold⟩ := Library.bind_ok_inv step3
        exact .held readFin (by simpa using notWhole) takes_ finAt_ hold
      · rename_i notTakes
        rw [← Result.ok_injective step3]
        refine .kept readFin ?_
        cases fin with
        | false => exact Or.inl rfl
        | true =>
          right
          simp only [Bool.true_and] at notWhole notTakes
          exact ⟨by simpa using notWhole, by simpa using notTakes⟩
  have limit : ArriveTextLimit iR iM eR eM row3 row' := by
    split at h
    · rename_i past
      exact .reset past h
    · rename_i below
      rw [← Result.ok_injective h]
      exact .below (Nat.lt_of_not_le below)
  exact .run liftSeq readSyn textAt urgent text finStep limit

/-- The effect lemma of `Conn::arrive_text`. -/
theorem arrive_text_effect (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (row' : conn.Conn B E) :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row' ↔
      ArriveTextRun iR iM eR eM row seg bytes row' :=
  ⟨arrive_text_to_run iR iM eR eM, arrive_text_of_run iR iM eR eM⟩

private theorem refresh_cold_mask_invalid_ack_at {row row' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  obtain ⟨_, run⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  rw [run] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem arm_idle_invalid_ack_at {row row' : conn.Conn B E}
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  rw [arm_idle_eq] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `alive.Conn.heard` preserves `recv_cold.invalid_ack_at` and `state`. -/
theorem heard_invalid_ack_at {row row' : conn.Conn B E} {now : U64}
    (h : alive.Conn.heard iR iM eR eM row now = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now row').mp h with
  | on _ arm =>
    have kept := arm_idle_invalid_ack_at iR iM eR eM arm
    exact ⟨kept.1, kept.2⟩
  | off => exact ⟨rfl, rfl⟩

/-- `arrive.Conn.note_timestamp` preserves `recv_cold.invalid_ack_at` and `state`. -/
theorem note_timestamp_invalid_ack_at {row row' : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.note_timestamp iR iM eR eM row seg = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  unfold arrive.Conn.note_timestamp at h
  cases hst : seg.stamps with
  | none =>
    rw [hst] at h
    obtain rfl := Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | some p =>
    rw [hst] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
        · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
    · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem enter_time_wait_invalid_ack_at {row row' : conn.Conn B E} {now : U64}
    (h : conn.Conn.enter_time_wait iR iM eR eM row now = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = .TimeWait := by
  rw [conn.Conn.enter_time_wait_eq] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `arrive.Conn.arrive_fin` preserves `recv_cold.invalid_ack_at`, and never enters `SynReceived`. -/
theorem arrive_fin_invalid_ack_at {row row' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    (row.incarnation.state ≠ .SynReceived → row'.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨s, b⟩, hs, h⟩ := Library.bind_ok_inv h
    have hst : s = row.incarnation.state := by
      cases hst0 : row.incarnation.state <;> rw [hst0] at hs <;>
        exact (Prod.mk.inj (Result.ok_injective hs)).1.symm
    cases b with
    | true =>
      obtain ⟨row1, h1, h⟩ := Library.bind_ok_inv h
      obtain rfl := Result.ok_injective h
      have htw := enter_time_wait_invalid_ack_at iR iM eR eM h1
      exact ⟨htw.1, fun _ hsr => by rw [htw.2] at hsr; cases hsr⟩
    | false =>
      obtain rfl := Result.ok_injective h
      exact ⟨rfl, fun hns => by simpa [hst] using hns⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨row1, h1, h⟩ := Library.bind_ok_inv h
    have hrc := refresh_cold_mask_invalid_ack_at iR iM eR eM h1
    cases hst1 : row1.incarnation.state <;> rw [hst1] at h
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · have ha := arm_idle_invalid_ack_at iR iM eR eM h
        exact ⟨ha.1.trans hrc.1, fun _ hsr => by rw [ha.2] at hsr; cases hsr⟩
      · obtain rfl := Result.ok_injective h
        exact ⟨hrc.1, fun _ hsr => by cases hsr⟩
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · have ha := arm_idle_invalid_ack_at iR iM eR eM h
        exact ⟨ha.1.trans hrc.1, fun _ hsr => by rw [ha.2] at hsr; cases hsr⟩
      · obtain rfl := Result.ok_injective h
        exact ⟨hrc.1, fun _ hsr => by cases hsr⟩
    · obtain ⟨⟨_, acked⟩, _, h⟩ := Library.bind_ok_inv h
      cases acked with
      | true =>
        have htw := enter_time_wait_invalid_ack_at iR iM eR eM h
        exact ⟨htw.1.trans hrc.1, fun _ hsr => by rw [htw.2] at hsr; cases hsr⟩
      | false =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · have ha := arm_idle_invalid_ack_at iR iM eR eM h
          exact ⟨ha.1.trans hrc.1, fun _ hsr => by rw [ha.2] at hsr; cases hsr⟩
        · obtain rfl := Result.ok_injective h
          exact ⟨hrc.1, fun _ hsr => by cases hsr⟩
    · have htw := enter_time_wait_invalid_ack_at iR iM eR eM h
      exact ⟨htw.1.trans hrc.1, fun _ hsr => by rw [htw.2] at hsr; cases hsr⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩
    · obtain rfl := Result.ok_injective h
      exact ⟨hrc.1, fun _ => by simp [hst1]⟩

private theorem note_urgent_invalid_ack_at {row row' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM row seg base = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  unfold arrive.Conn.note_urgent at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      have hrc := refresh_cold_mask_invalid_ack_at iR iM eR eM h
      exact ⟨hrc.1, hrc.2⟩
    · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem write_uncovered_invalid_ack_at {row row' : conn.Conn B E}
    {start_pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM row start_pos data = ok row') :
    row'.incarnation = row.incarnation := by
  unfold arrive.Conn.write_uncovered at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨w, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, cur⟩, _, h⟩ := Library.bind_ok_inv h
  change (if cur < w then _ else _) = ok row' at h
  split at h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain rfl := Result.ok_injective h
    rfl
  · obtain rfl := Result.ok_injective h
    rfl

private theorem record_sack_recent_invalid_ack_at {row row' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM row s e = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  rw [record_sack_recent_eq] at h
  obtain rfl := Result.ok_injective h
  have frame := recordedSackRecent_frame row s e
  exact ⟨congrArg (fun r => r.incarnation.recv_cold.invalid_ack_at) frame,
    congrArg (fun r => r.incarnation.state) frame⟩

private theorem hold_early_invalid_ack_at {row row' : conn.Conn B E}
    {at_ text : Usize} {bytes : Slice U8} {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM row at_ text bytes pos = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  have beforeRecord {written inserted : conn.Conn B E} {endPos : U64} {data : Slice U8}
      {added : Option Usize} {runs : assemble.Runs E}
      (write : arrive.Conn.write_uncovered iR iM eR eM (holdEarlyAckRow row) pos data = ok written)
      (insert : HoldEarlyInsert iR iM eR eM written pos endPos inserted added runs) :
      inserted.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
      inserted.incarnation.state = row.incarnation.state := by
    obtain ⟨_, _, frame⟩ := insert.row_eq
    have kept := write_uncovered_invalid_ack_at iR iM eR eM write
    rw [frame]
    exact ⟨congrArg (fun r => r.recv_cold.invalid_ack_at) kept,
      congrArg (fun r => r.state) kept⟩
  match (hold_early_effect iR iM eR eM row at_ text bytes pos row').mp h with
  | .at_limit .. | .empty_full .. => exact ⟨rfl, rfl⟩
  | .empty_added (record_ok := record) (refresh_ok := refresh) .. =>
    have afterRecord := record_sack_recent_invalid_ack_at iR iM eR eM record
    have afterRefresh := refresh_cold_mask_invalid_ack_at iR iM eR eM refresh
    exact ⟨afterRefresh.1.trans afterRecord.1, afterRefresh.2.trans afterRecord.2⟩
  | .nonempty_full (write_uncovered_ok := write) (insert := insert) .. =>
    have kept := beforeRecord write insert
    exact ⟨kept.1, kept.2⟩
  | .nonempty_added (write_uncovered_ok := write) (insert := insert)
      (record_ok := record) (refresh_ok := refresh) .. =>
    have initial := beforeRecord write insert
    have afterRecord := record_sack_recent_invalid_ack_at iR iM eR eM record
    have afterRefresh := refresh_cold_mask_invalid_ack_at iR iM eR eM refresh
    exact ⟨afterRefresh.1.trans (afterRecord.1.trans initial.1),
      afterRefresh.2.trans (afterRecord.2.trans initial.2)⟩

private theorem join_early_held_invalid_ack_at {row row' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    (row.incarnation.state ≠ .SynReceived → row'.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨end_, _⟩, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨row1, h1, h⟩ := Library.bind_ok_inv h
  have h1p : row1.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
      row1.incarnation.state = row.incarnation.state := by
    split at h1
    · obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
      have hrc := refresh_cold_mask_invalid_ack_at iR iM eR eM h1
      exact ⟨hrc.1, hrc.2⟩
    · obtain rfl := Result.ok_injective h1; exact ⟨rfl, rfl⟩
  split at h
  · have hf := arrive_fin_invalid_ack_at iR iM eR eM h
    exact ⟨hf.1.trans h1p.1, fun hns => hf.2 (by rw [h1p.2]; exact hns)⟩
  · obtain rfl := Result.ok_injective h
    exact ⟨h1p.1, fun hns => by rw [h1p.2]; exact hns⟩

private theorem text_taken_invalid_ack_at {row row' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  unfold arrive.Conn.text_taken at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
      · obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩

private theorem take_text_invalid_ack_at {row row' : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {pos : U64} {whole : Bool}
    (h : arrive.Conn.take_text iR iM eR eM row seg bytes pos = ok (whole, row')) :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    (row.incarnation.state ≠ .SynReceived → row'.incarnation.state ≠ .SynReceived) := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨row1, h1, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hh := hold_early_invalid_ack_at iR iM eR eM h1
    exact ⟨hh.1, fun hns => by rw [hh.2]; exact hns⟩
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, id⟩
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨row1, _⟩, h1, h⟩ := Library.bind_ok_inv h
      obtain ⟨row2, h2, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have h1p : row1.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
          (row.incarnation.state ≠ .SynReceived → row1.incarnation.state ≠ .SynReceived) := by
        split at h1
        · obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h1)
          exact ⟨rfl, id⟩
        · obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨row2', hwu, h1⟩ := Library.bind_ok_inv h1
          have hwu' := write_uncovered_invalid_ack_at iR iM eR eM hwu
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨c_, hc_, h1⟩ := Library.bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective h1)
          split at hc_
          · obtain rfl := Result.ok_injective hc_
            exact ⟨congrArg (fun x => x.recv_cold.invalid_ack_at) hwu',
              fun hns => by rw [show row2'.incarnation.state = row.incarnation.state from
                congrArg (fun x => x.state) hwu']; exact hns⟩
          · have hj := join_early_held_invalid_ack_at iR iM eR eM hc_
            exact ⟨hj.1.trans (congrArg (fun x => x.recv_cold.invalid_ack_at) hwu'),
              fun hns => hj.2 (by rw [show row2'.incarnation.state = row.incarnation.state from
                congrArg (fun x => x.state) hwu']; exact hns)⟩
      have htt := text_taken_invalid_ack_at iR iM eR eM h2
      exact ⟨htt.1.trans h1p.1, fun hns => by rw [htt.2]; exact h1p.2 hns⟩

private theorem hold_fin_invalid_ack_at {row row' : conn.Conn B E} {at_ : U64}
    (h : arrive.Conn.hold_fin iR iM eR eM row at_ = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
    row'.incarnation.state = row.incarnation.state := by
  rcases TcpLayerTier1.hold_fin_cases iR iM eR eM row row' at_ h with
    rfl | ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩

/-- `arrive.Conn.close_row` preserves `recv_cold.invalid_ack_at`. -/
theorem close_row_invalid_ack_at {row row' : conn.Conn B E}
    (h : arrive.Conn.close_row iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at := by
  unfold arrive.Conn.close_row at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Result.ok_injective h
  rfl

/-- `arrive.Conn.reset` on any state other than `SynReceived` preserves `recv_cold.invalid_ack_at`. -/
theorem reset_invalid_ack_at {row row' : conn.Conn B E}
    (hns : row.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM row = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at := by
  obtain ⟨_, _, _, _, _, _, closeRow, _, _, _, _, refresh, rfl⟩ :=
    TcpLayerReset.reset_closes iR iM eR eM ((TcpLayerReset.reset_effect iR iM eR eM row row').mp h) hns
  have closed := close_row_invalid_ack_at iR iM eR eM closeRow
  have refreshed := refresh_cold_mask_invalid_ack_at iR iM eR eM refresh
  exact refreshed.1.trans closed

/-- `arrive.Conn.arrive_text` on any state other than `SynReceived` preserves
`recv_cold.invalid_ack_at`. -/
theorem arrive_text_invalid_ack_at {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hns : row.incarnation.state ≠ .SynReceived)
    (h : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row') :
    row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at := by
  cases (arrive_text_effect iR iM eR eM row seg bytes row').mp h with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text finStep limit =>
    have h1 : row1.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at ∧
        row1.incarnation.state ≠ .SynReceived := by
      cases urgent with
      | noted _ _ _ note =>
        have hn := note_urgent_invalid_ack_at iR iM eR eM note
        exact ⟨hn.1, by rw [hn.2]; exact hns⟩
      | kept _ _ => exact ⟨rfl, hns⟩
    have h2 : row2.incarnation.recv_cold.invalid_ack_at = row1.incarnation.recv_cold.invalid_ack_at ∧
        row2.incarnation.state ≠ .SynReceived := by
      cases text with
      | taken _ _ _ _ take =>
        have ht := take_text_invalid_ack_at iR iM eR eM take
        exact ⟨ht.1, ht.2 h1.2⟩
      | shut _ _ _ _ => exact ⟨rfl, h1.2⟩
      | atNext _ _ _ => exact ⟨rfl, h1.2⟩
      | away _ _ _ _ => exact ⟨rfl, h1.2⟩
      | ignored _ => exact ⟨rfl, h1.2⟩
    have h3 : row3.incarnation.recv_cold.invalid_ack_at = row2.incarnation.recv_cold.invalid_ack_at ∧
        row3.incarnation.state ≠ .SynReceived := by
      cases finStep with
      | arrived _ _ _ arrive =>
        have hf := arrive_fin_invalid_ack_at iR iM eR eM arrive
        exact ⟨hf.1, hf.2 h2.2⟩
      | acked _ _ _ _ => exact ⟨rfl, h2.2⟩
      | held _ _ _ _ hold =>
        have hh := hold_fin_invalid_ack_at iR iM eR eM hold
        exact ⟨hh.1, by rw [hh.2]; exact h2.2⟩
      | kept _ _ => exact ⟨rfl, h2.2⟩
    have h4 : row'.incarnation.recv_cold.invalid_ack_at = row3.incarnation.recv_cold.invalid_ack_at := by
      cases limit with
      | reset _ hreset => exact reset_invalid_ack_at iR iM eR eM h3.2 hreset
      | below _ => rfl
    exact h4.trans (h3.1.trans (h2.1.trans h1.1))

end TcpEffect
