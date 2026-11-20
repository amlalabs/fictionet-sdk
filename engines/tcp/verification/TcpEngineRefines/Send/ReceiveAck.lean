import TcpEngineRefines.Send.AckLeaves
import TcpEngineRefines.Send.SackBlocks
import TcpEngineRefines.Congestion
import TcpEngineRefines.Contracts
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.SendHandlers
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.TimerReads
import TcpEngineRefines.ReportCount

/-! # The acknowledgment (RFC 9293 section 3.10.7.4, fifth step), unit T9

`ack_advance` is `TcpSpec.ackAdvance` and `receive_ack` is
`TcpSpec.receiveAck`, in the middle of an event, over the leaves of
`Send/AckLeaves.lean` and `Send/SackBlocks.lean` and the contracts of the
functions `receive_ack` calls (`retransmit_head`, `dispatch`).

- `mid_peer`: the relation moves to a new scoreboard that views new
  reported ranges.
- `ack_advance_mid`: `ack_advance` is `ackAdvance`, from a TCB that holds
  sequence space, with the facts the contract's `Inside` does not carry yet
  named as hypotheses (T9's ledger line of 03:00): `stale` (`Ready.stale`),
  `Scoreboard.Sep` of the scoreboard, and `CongestionFits`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}


/-- The congestion counters inside the words `new_ack` and `duplicate_ack`
compute with: the MSS below `2^32` (its square fits a word), the counters
below `2^63` (a counter plus an MSS fits a word). Inner's margin puts cwnd
and the duplicate count below `2^62 + 2^32` at six cycles. -/
def CongestionFits (c : TcpSpec.Congestion) : Prop :=
  c.mss < 2 ^ 32 ∧ c.cwnd < 2 ^ 63 ∧ c.bytesAcked < 2 ^ 63 ∧ c.duplicateAcks < 2 ^ 63 ∧
    c.limitedAllowance < 2 ^ 63

open Aeneas.Std.WP in
/-- RFC 5681 sections 3.1 and 3.2 (`TcpSpec.newAck`), `new_ack_spec` with
every bound a word allows. -/
theorem new_ack_wide (c : control.Congestion) (ch : control.Choice) (bc : Bool) (bytes : U64)
    (mss : c.mss.val < 2 ^ 32) (cwnd : c.cwnd.val < 2 ^ 63)
    (acked : c.bytes_acked.val < 2 ^ 63) (fresh : bytes.val < 2 ^ 63) :
    control.new_ack c ch bc bytes ⦃ r => cong r = TcpSpec.newAck (cong c) (choice ch) bc bytes.val ⦄ := by
  unfold control.new_ack
  by_cases zero : bytes.val = 0
  · have : bytes = 0#u64 := by scalar_tac
    simp [this, TcpSpec.newAck, cong]
  · have nonzero : ¬ bytes = 0#u64 := by intro h; apply zero; scalar_tac
    simp only [nonzero, ↓reduceIte]
    cases fr : c.fast_recovery
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases slow : c.cwnd.val < c.ssthresh.val ∨
          (c.cwnd.val = c.ssthresh.val ∧ ch.slow_start_at_threshold = true)
      · have cond : ((c.cwnd < c.ssthresh) || ((c.cwnd = c.ssthresh) && ch.slow_start_at_threshold)) = true := by
          rcases slow with h | ⟨h, s⟩
          · simp [show c.cwnd < c.ssthresh by scalar_tac]
          · simp [show c.cwnd = c.ssthresh by scalar_tac, s]
        simp only [cond, ↓reduceIte]
        step* by scalar_tac
        simp_all [cong, TcpSpec.newAck, choice]
      · have cond : ((c.cwnd < c.ssthresh) || ((c.cwnd = c.ssthresh) && ch.slow_start_at_threshold)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
          constructor
          · intro h; exact slow (Or.inl (by scalar_tac))
          · by_cases e : c.cwnd = c.ssthresh
            · right; cases s : ch.slow_start_at_threshold
              · rfl
              · exact absurd (Or.inr ⟨by scalar_tac, s⟩) slow
            · left; simpa using e
        simp only [cond, Bool.false_eq_true, ↓reduceIte]
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases cz : c.cwnd.val = 0
          · have : c.cwnd = 0#u64 := by scalar_tac
            simp only [this, ↓reduceIte]
            step* by scalar_tac
            simp_all [cong, TcpSpec.newAck, choice]
          · have : ¬ c.cwnd = 0#u64 := by intro h; apply cz; scalar_tac
            simp only [this, ↓reduceIte]
            step* by scalar_tac
            simp_all [cong, TcpSpec.newAck, choice]
        · simp only [↓reduceIte]
          step* by scalar_tac
          all_goals simp_all [cong, TcpSpec.newAck, choice]
          have notSlow : ¬(c.cwnd.val < c.ssthresh.val ∨
              c.cwnd.val = c.ssthresh.val ∧ ch.slow_start_at_threshold = true) := by
            rintro (h | ⟨h, s⟩)
            · omega
            · have := slow.2 h; simp_all
          have notStep : ¬ c.cwnd.val ≤ c.bytes_acked.val + bytes.val := by omega
          simp only [notSlow, notStep, ↓reduceIte]
    · simp [cong, TcpSpec.newAck, zero, fr]

open Aeneas.Std.WP in
/-- RFC 5681 section 3.2 (`TcpSpec.duplicateAck`), `duplicate_ack_spec`
with every bound a word allows. -/
theorem duplicate_ack_wide (c : control.Congestion) (ch : control.Choice) (flight : U64)
    (allow : Bool) (mss : c.mss.val < 2 ^ 32) (cwnd : c.cwnd.val < 2 ^ 63)
    (count : c.duplicate_acks.val < 2 ^ 63) (limited : c.limited_allowance.val < 2 ^ 63) :
    control.duplicate_ack c ch flight allow ⦃ r =>
      cong r = TcpSpec.duplicateAck (cong c) (choice ch) flight.val allow ⦄ := by
  unfold control.duplicate_ack
  step* by scalar_tac
  all_goals simp_all [cong, TcpSpec.duplicateAck, choice, TcpSpec.chosenThreshold]

/-- The relation in the middle of an event moves to a scoreboard `sb` that
views the spec TCB with reported ranges `x`. -/
theorem mid_peer {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (x : List (Int × Int)) {sb : send.Scoreboard SACK_WORDS}
    (bv : BoardView sb { t with peerSacks := x }) :
    Mid W { s with peer := sb } a { t with peerSacks := x } rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  have w := b.window
  have r := b.tcb
  obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
  exact
    { body := ⟨{ r with sndUna := r.sndUna }, ⟨w.shape, w.runs, w.next, w.ready, w.held⟩,
        ⟨base, text, rv, sv, hu, hu2, htext,
          ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩, b.gather, bv, b.deferredLen,
        b.deferredFull, b.deferred, b.deferredExact, b.retained, b.retainedExact,
        b.retainedFormed, b.options, b.sentCapacity,
        b.clock, b.recvFits, b.sackFits⟩
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- RFC 9293 section 3.10.7.4, fifth step: on an ACK that does not advance
SND.UNA, `ackAdvance` records the reported SACK blocks, counts a duplicate
ACK, and notes a SACK option. -/
theorem ackAdvance_stays (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ack : Int) (stay : ¬ (t.sndUna < ack ∧ ack ≤ t.sndNext)) :
    TcpSpec.ackAdvance t c p ack =
      { recorded t p with
        congestion := if TcpSpec.isDuplicateAck t p ack then
            TcpSpec.duplicateAck t.congestion c (t.sndNext - t.sndUna).toNat
              (!t.sackEnabled ||
                TcpSpec.newSackInfo (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t p) ||
                (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption p)))
          else t.congestion,
        sackReported := t.sackReported || TcpSpec.sackOption p } := by
  unfold TcpSpec.ackAdvance recorded
  simp only [stay, ↓reduceIte]

/-- The SACK length test of the translation. -/
theorem sack_len_ne (x : U8) : (x != 0#u8) = decide (x.val ≠ 0) := by
  by_cases h : x = 0#u8
  · subst h; rfl
  · have hv : x.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp [h, hv]

/-- RFC 9293 section 3.10.7.4, fifth step, RFC 5681 section 3.2 and RFC
6675 section 3: `ack_advance` is `ackAdvance`, from a TCB that holds
sequence space. -/
theorem ack_advance_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (ins : Inside a.choice n t) (p : types.Segment B) (ack : U64)
    (exact : PayloadExact W.view p.payload)
    (holds : TcpSpec.holdsSequence t.state = true)
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (sep : TcpSpec.Scoreboard.Sep t.peerSacks) (fits : CongestionFits t.congestion) :
    ∃ s', rules.TcpConnection.ack_advance W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val) [] fx := by
  have r := mid.body.tcb
  have bv := mid.body.board
  have hW : 0 < SACK_WORDS.val := by have := mid.body.sackFits; omega
  obtain ⟨S', Y, D, side⟩ := ins.2
  have hok : TcpSpec.SendReach.Ok S' Y D (TcpSpec.SendReach.view t) := side
  have chain : TcpSpec.SendReach.Chain t.sndUna t.sndNext t.outstanding := hok.chain holds
  have flight : (t.sndNext - t.sndUna).toNat ≤ S' + 2 := hok.flight
  have cap : t.sendCapacity = S' := hok.cap
  have capB : t.sendCapacity < 2 ^ 40 := ins.1.capacity
  obtain ⟨issLo, issLe⟩ := ins.1.iss holds
  have order : t.sndUna ≤ t.sndNext := ins.1.wf.2.1.1
  have high : t.sndNext < 2 ^ 63 := by
    have w := ins.1.within.1
    rw [TcpSpec.horizon_margin] at w
    have few := ins.1.few
    unfold TcpSpec.innerSlack at few
    have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
      Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
    omega
  have una0 : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have next0 : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hc := r.congestion
  have hch : choice s.choice = a.choice := mid.frame.choice
  have fmss : s.tcb.congestion.mss.val < 2 ^ 32 := by
    have := fits.1; rw [← hc] at this; exact this
  have fcwnd : s.tcb.congestion.cwnd.val < 2 ^ 63 := by
    have := fits.2.1; rw [← hc] at this; exact this
  have facked : s.tcb.congestion.bytes_acked.val < 2 ^ 63 := by
    have := fits.2.2.1; rw [← hc] at this; exact this
  have fdup : s.tcb.congestion.duplicate_acks.val < 2 ^ 63 := by
    have := fits.2.2.2.1; rw [← hc] at this; exact this
  have flim : s.tcb.congestion.limited_allowance.val < 2 ^ 63 := by
    have := fits.2.2.2.2; rw [← hc] at this; exact this
  -- The reported blocks, the duplicate test and the recorded scoreboard.
  obtain ⟨blocks, count, fresh, hsb, hcount, hbl, hfr⟩ :=
    sack_blocks_spec W s r bv hW sep (by omega) (by omega) p
  have hdup := is_duplicate_ack_spec W mid p exact ack
  obtain ⟨sb', hloop, bv'⟩ := add_blocks_spec hW bv blocks count hcount _ hbl
    (peerSackBlocks_inside t _) (by omega)
  have mid1 := mid_peer mid _ bv'
  have hrep : (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) =
      (t.sackReported || TcpSpec.sackOption (segment W.view p)) := by
    rw [sack_len_ne, sackOption_segment, r.sackReported]
  by_cases adv : t.sndUna < (ack.val : Int) ∧ (ack.val : Int) ≤ t.sndNext
  · -- The ACK advances SND.UNA.
    have adv' : s.tcb.snd_una.val < ack.val ∧ ack.val ≤ s.tcb.snd_next.val := by omega
    obtain ⟨i, hi, hiv⟩ := acked_text_spec W s r (by omega) ack
    have ibound : i.val < 2 ^ 63 := by
      have e : (i.val : Int) = ((min (ack.val : Int) (t.finSeq.getD ack.val) -
          max t.sndUna (t.iss + 1)).toNat : Int) := by rw [hiv]; rfl
      have m1 : min (ack.val : Int) (t.finSeq.getD ack.val) ≤ ack.val := min_le_left _ _
      have m2 : t.sndUna ≤ max t.sndUna (t.iss + 1) := le_max_left _ _
      have := flight
      omega
    obtain ⟨c, hcn, hcv⟩ := TableProofs.ok_of_spec
      (new_ack_wide s.tcb.congestion s.choice s.tcb.byte_counting i fmss fcwnd facked ibound)
    obtain ⟨s2, h2, mid2⟩ := take_ack_mid W mid1 chain holds
      (show t.sndNext < 2 ^ 64 by omega) stale p ack adv.1 adv.2
    have h2' : rules.TcpConnection.take_ack W.asRef W.asMut W.clone W.services { s with peer := sb' } p
        s.tcb.snd_una ack = ok s2 := h2
    let tc' : control.Tcb := { s2.tcb with
      congestion := c, sack_reported := (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) }
    refine ⟨{ s2 with tcb := tc' }, ?_, ?_⟩
    · unfold rules.TcpConnection.ack_advance
      simp [hsb]
      rw [hdup]
      simp only [adv'.1, adv'.2, and_self, ↓reduceIte, hi, hcn, hloop, h2', bind_ok]
      rfl
    · rw [ackAdvance_advanced t a.choice (segment W.view p) ack.val adv]
      have r2 := mid2.body.tcb
      have r' : TcbRel tc' { takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val with
          congestion := TcpSpec.newAck t.congestion a.choice t.byteCounting
            (TcpSpec.ackedText t ack.val),
          sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } :=
        { r2 with
          congestion := by
            show cong c = _
            rw [hcv, hc, hch, r.byteCounting, hiv]
          sackReported := hrep }
      have k : Keeps (takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val)
          { takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val with
            congestion := TcpSpec.newAck t.congestion a.choice t.byteCounting
              (TcpSpec.ackedText t ack.val),
            sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } := by
        constructor <;> rfl
      exact mid_tcb mid2 r' k (SendShape.keep k rfl)
  · -- The ACK does not advance SND.UNA.
    have adv' : ¬ (s.tcb.snd_una.val < ack.val ∧ ack.val ≤ s.tcb.snd_next.val) := by
      rintro ⟨h1, h2⟩
      exact adv ⟨by omega, by omega⟩
    have hallow : (!s.tcb.sack_enabled || fresh ||
        !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0))) =
        (!t.sackEnabled ||
          TcpSpec.newSackInfo (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t (segment W.view p)) ||
          (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p)))) := by
      rw [sackOption_segment, ← r.sackEnabled, ← r.sackPeer, ← r.sackReported, ← hfr]
      generalize p.options.sack_len.val = k
      generalize s.tcb.sack_enabled = e1
      generalize s.tcb.sack_peer = e2
      generalize s.tcb.sack_reported = e3
      by_cases hk : k = 0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases fresh <;> simp [hk]
    obtain ⟨c, hcn, hcv⟩ : ∃ c, (if TcpSpec.isDuplicateAck t (segment W.view p) ack.val = true then
          (do
            let i ← control.sub0 s.tcb.snd_next s.tcb.snd_una
            control.duplicate_ack s.tcb.congestion s.choice i (!s.tcb.sack_enabled || fresh ||
              !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0))))
        else ok s.tcb.congestion) = ok c ∧
        cong c = if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
            TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
              (!t.sackEnabled ||
                TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                  (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
          else t.congestion := by
      by_cases d : TcpSpec.isDuplicateAck t (segment W.view p) ack.val = true
      · obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.snd_next s.tcb.snd_una)
        obtain ⟨c, hcn, hcv⟩ := TableProofs.ok_of_spec
          (duplicate_ack_wide s.tcb.congestion s.choice i (!s.tcb.sack_enabled || fresh ||
              !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0)))
            fmss fcwnd fdup flim)
        refine ⟨c, by simp only [d, ↓reduceIte, hi, hcn, bind_ok], ?_⟩
        simp only [d, ↓reduceIte]
        rw [hcv, hc, hch, hallow]
        congr 1
        omega
      · simp only [d, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hc⟩
    let tc' : control.Tcb := { s.tcb with
      congestion := c, sack_reported := (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) }
    refine ⟨{ s with tcb := tc', peer := sb' }, ?_, ?_⟩
    · unfold rules.TcpConnection.ack_advance
      simp [hsb]
      rw [hdup]
      simp only [adv', ↓reduceIte, bind_ok]
      rw [hcn]
      simp only [bind_ok, hloop]
      rfl
    · rw [ackAdvance_stays t a.choice (segment W.view p) ack.val adv]
      have r1 := mid1.body.tcb
      have r' : TcbRel tc' { recorded t (segment W.view p) with
          congestion := if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
              TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
                (!t.sackEnabled ||
                  TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                    (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                  (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
            else t.congestion,
          sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } :=
        { r1 with congestion := hcv, sackReported := hrep }
      have k : Keeps (recorded t (segment W.view p))
          { recorded t (segment W.view p) with
            congestion := if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
                TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
                  (!t.sackEnabled ||
                    TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                      (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                    (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
              else t.congestion,
            sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } := by
        constructor <;> rfl
      exact mid_tcb mid1 r' k (SendShape.keep k rfl)

/-! ## `receive_ack` -/

/-- `ackAdvance` changes only the sample, SND.UNA, the congestion state, the
scoreboard, the queue, the urgent pointer, the timestamp records and
`sackReported`. -/
theorem ackAdvance_shape (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    ∃ rt tm un cg pk ou upp tsh rp,
      TcpSpec.ackAdvance t c p ack = { t with
        rtt := rt, timing := tm, sndUna := un, congestion := cg,
        peerSacks := pk, outstanding := ou, sndUp := upp, tsHistory := tsh, sackReported := rp } := by
  by_cases adv : t.sndUna < ack ∧ ack ≤ t.sndNext
  · rw [ackAdvance_advanced t c p ack adv]
    obtain ⟨rtt, timing, he⟩ := takeTimestampSample_frame (recorded t p) p ack
    unfold takeAck
    rw [he]
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · rw [ackAdvance_stays t c p ack adv]
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem newAck_mss (c : TcpSpec.Congestion) (ch : TcpSpec.Choice) (bc : Bool) (bytes : Nat) :
    (TcpSpec.newAck c ch bc bytes).mss = c.mss := by
  unfold TcpSpec.newAck
  split_ifs <;> rfl

theorem duplicateAck_mss (c : TcpSpec.Congestion) (ch : TcpSpec.Choice) (flight : Nat)
    (allow : Bool) : (TcpSpec.duplicateAck c ch flight allow).mss = c.mss := by
  unfold TcpSpec.duplicateAck
  dsimp only
  split_ifs <;> rfl

theorem ackAdvance_mss (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    (TcpSpec.ackAdvance t c p ack).congestion.mss = t.congestion.mss := by
  by_cases adv : t.sndUna < ack ∧ ack ≤ t.sndNext
  · rw [ackAdvance_advanced t c p ack adv]
    exact newAck_mss _ _ _ _
  · rw [ackAdvance_stays t c p ack adv]
    show (if _ then _ else _ : TcpSpec.Congestion).mss = _
    split
    · exact duplicateAck_mss _ _ _ _
    · rfl

theorem reactEcn_sendScale (before after : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    (TcpSpec.reactEcn before after p).sendScale = after.sendScale := by
  unfold TcpSpec.reactEcn
  split_ifs <;> rfl

theorem ackWindow_rcvNext (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int) (u : TcpSpec.Tcb) :
    (TcpSpec.ackWindow t p ack u).rcvNext = u.rcvNext := by
  unfold TcpSpec.ackWindow
  split_ifs <;> rfl

/-- The TCB `receiveAck` leaves before the third duplicate's retransmission
and the send it releases. -/
def ackDone (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    TcpSpec.Tcb :=
  TcpSpec.ackFin t ack (TcpSpec.ackWindow t p ack (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p))

/-- The effects `receiveAck` stages before them. -/
def ackEffects (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    List TcpSpec.Effect :=
  [TcpSpec.Effect.pathAck (TcpSpec.wireSeq ack)] ++
    (if (ackDone t c p ack).state = .closed then [TcpSpec.Effect.closed] else [])

/-- `receiveAck` up to the send: the third duplicate's retransmission. -/
def ackResult (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    TcpSpec.Tcb × List TcpSpec.Effect :=
  if TcpSpec.isDuplicateAck t p ack ∧
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p).congestion.duplicateAcks = 3 ∧
      ¬t.congestion.fastRecovery then
    ((TcpSpec.retransmitHead (ackDone t c p ack)).1,
      ackEffects t c p ack ++ (TcpSpec.retransmitHead (ackDone t c p ack)).2)
  else (ackDone t c p ack, ackEffects t c p ack)

/-- The octets `receiveAck` sends from `u` (RFC 5681 section 3.2). -/
def ackCount (u : TcpSpec.Tcb) : Nat :=
  min ((u.sndUna +
      (min u.sndWindow (u.congestion.cwnd + TcpSpec.limitedTransmit u.congestion) : Nat) -
      u.sndNext).toNat) (min u.unsent.length (TcpSpec.payloadLimit u))

/-- Whether `receiveAck` sends. -/
def ackSends (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) : Bool :=
  (TcpSpec.isDuplicateAck t p ack &&
      (decide (3 ≤ (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p).congestion.duplicateAcks) ||
        decide (t.congestion.limitedAllowance <
          (TcpSpec.reactEcn t (TcpSpec.ackAdvance t c p ack) p).congestion.limitedAllowance))) ||
    t.congestion.fastRecovery

/-- `receiveAck` in the parts above. -/
theorem receiveAck_eq (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int) :
    TcpSpec.receiveAck t c p ack =
      if ackSends t c p ack then
        ((TcpSpec.dispatch (ackResult t c p ack).1 c (ackCount (ackResult t c p ack).1)).1,
          (ackResult t c p ack).2 ++
            (TcpSpec.dispatch (ackResult t c p ack).1 c (ackCount (ackResult t c p ack).1)).2)
      else ackResult t c p ack := rfl

/-- The words `ack_advance` computes with, from `Tcb.WordsFit` and the MSS
bound of `Tcb.Carried`. -/
theorem congestionFits_of {t : TcpSpec.Tcb} (words : t.WordsFit) (mss : t.congestion.mss ≤ 65535) :
    CongestionFits t.congestion :=
  ⟨by omega, words.1, words.2.2.2.1, words.2.2.1, words.2.2.2.2.2.1⟩

/-- `receiveAck` up to the retransmission grows the words by two steps:
`ackAdvance` and `reactEcn` one each, the window and the FIN none. -/
theorem ackDone_grows (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 2 (ackDone t c p ack) :=
  ((((TcpSpec.ackAdvance_grows t c p ack small mss order).trans
    (TcpSpec.reactEcn_tcb_grows t _ p small (by rw [ackAdvance_mss]; exact mss))).trans
    (TcpSpec.ackWindow_grows t p ack _)).trans (TcpSpec.ackFin_grows t ack _)).mono (by omega)

/-- And with the third duplicate's retransmission, three. -/
theorem ackResult_grows (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 3 (ackResult t c p ack).1 := by
  have g := ackDone_grows t c p ack small mss order
  unfold ackResult
  split
  · exact (g.trans (TcpSpec.retransmitHead_grows _)).mono (by omega)
  · exact g.mono (by omega)

theorem ite_of_pos {c : Prop} [Decidable c] {α : Sort _} (x y : α) (h : c) :
    (if c then x else y) = x := by simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] {α : Sort _} (x y : α) (h : ¬ c) :
    (if c then x else y) = y := by simp [h]

theorem and3_decide (x : Bool) (P Q : Prop) [Decidable P] [Decidable Q] :
    ((x && decide P) && decide Q) = decide (x = true ∧ P ∧ Q) := by
  cases x <;> by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- RFC 9293 section 3.10.7.4, fifth step, and RFC 5681 section 3.2:
`receive_ack` is `receiveAck`, from a TCB that holds sequence space and is
not in SYN-SENT, over the contracts of `retransmit_head` and `dispatch`. The
facts `ReceiveAckContract`'s premises lack (T9's ledger lines of 03:00 to
03:12) are named hypotheses. -/
theorem receive_ack_mid (W : World B S)
    (retransmitHead_of : RetransmitHeadContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (dispatch_of : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (ins : Inside a.choice n t) (slack : n + 2 ≤ TcpSpec.innerSlack)
    (p : types.Segment B) (ack : U64) (exact : PayloadExact W.view p.payload)
    (room : fx.length + (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).2.length ≤ 24)
    (holds : TcpSpec.holdsSequence t.state = true) (notSent : t.state ≠ .synSent)
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (sep : TcpSpec.Scoreboard.Sep t.peerSacks) (near : t.WordsNear)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    ∃ s', rules.TcpConnection.receive_ack W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).1 []
        (fx ++ (TcpSpec.receiveAck t a.choice (segment W.view p) ack.val).2) := by
  have r := mid.body.tcb
  have pos := ins.1.positions
  have few : n + 2 ≤ 6 := slack
  obtain ⟨S', Y, D, side⟩ := ins.2
  obtain ⟨b, hbe, hb⟩ := ack_before_spec W s r
  have hdup := is_duplicate_ack_spec W mid p exact ack
  have hm : t.congestion.mss ≤ 65535 := ins.1.sendFacts.1.1.1
  have fits := congestionFits_of near.fit hm
  have small : (t.sndNext - t.sndUna).toNat < 2 ^ 41 := by
    have hok : TcpSpec.SendReach.Ok S' Y D (TcpSpec.SendReach.view t) := side
    have hf : (t.sndNext - t.sndUna).toNat ≤ S' + 2 := hok.flight
    have hc : t.sendCapacity = S' := hok.cap
    have := ins.1.capacity
    omega
  have gDone := ackDone_grows t a.choice (segment W.view p) ack.val small hm order
  have gResult := ackResult_grows t a.choice (segment W.view p) ack.val small hm order
  -- `ackAdvance`.
  obtain ⟨s1, h1, mid1⟩ := ack_advance_mid W mid ins p ack exact holds stale sep fits
  have i1 := TcpSpec.ackAdvance_inner (c := a.choice) (segment W.view p) ack.val ins.1
  have sd1 := TcpSpec.SendReach.ackAdvance_side t a.choice (segment W.view p) ack.val side holds
    notSent
  obtain ⟨rtt, timing, una, cong1, ps, out, up, ts, rep, hshape⟩ :=
    ackAdvance_shape t a.choice (segment W.view p) ack.val
  have blocked : (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val).ecnBlockedUntil =
      t.ecnBlockedUntil := by rw [hshape]
  have mss1 : (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val).congestion.mss < 2 ^ 62 := by
    rw [ackAdvance_mss]; have := fits.1; omega
  -- `reactEcn`.
  obtain ⟨s2, h2, mid2⟩ := react_ecn_mid W mid1 hb blocked mss1 p
  have i2 := TcpSpec.reactEcn_inner t (segment W.view p) i1
  have sd2 := sd1.of_view (TcpSpec.SendReach.reactEcn_view t
    (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val) (segment W.view p))
  have scale2 : (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
      (segment W.view p)).sendScale = t.sendScale := by
    rw [reactEcn_sendScale, hshape]
  -- `ackWindow`.
  obtain ⟨s3, h3, mid3⟩ := ack_window_mid W mid2 hb ⟨pos.base, pos.rcvHigh⟩ scale2 p ack
  have i3 := TcpSpec.ackWindow_inner t (segment W.view p) ack.val i2 (by omega)
  have sd3 := sd2.of_view (TcpSpec.SendReach.ackWindow_view t (segment W.view p) ack.val
    (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val) (segment W.view p)))
  have st3 : (TcpSpec.ackWindow t (segment W.view p) ack.val
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
        (segment W.view p))).state = t.state := by
    rw [TcpSpec.SendReach.ackWindow_state, TcpSpec.SendReach.reactEcn_state, hshape]
  have rcv3 : (TcpSpec.ackWindow t (segment W.view p) ack.val
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
        (segment W.view p))).rcvNext = t.rcvNext := by
    rw [ackWindow_rcvNext, (TcpSpec.reactEcn_positions _ _ _).1.1, hshape]
  -- `ackFin`.
  obtain ⟨s4, h4, mid4⟩ := ack_fin_mid W mid3 hb st3 (by rw [rcv3]; exact pos.rcvHigh) ack
  have i4 : TcpSpec.Inner a.choice (n + 1) (ackDone t a.choice (segment W.view p) ack.val) :=
    TcpSpec.ackFin_inner t ack.val i3 st3
  have sd4 : TcpSpec.SendReach.Side S' Y D (ackDone t a.choice (segment W.view p) ack.val) :=
    TcpSpec.SendReach.ackFin_side t ack.val _ sd3 (by rw [st3]; exact holds)
  -- The effects: the path's acknowledgment, and the close.
  have hR := receiveAck_eq t a.choice (segment W.view p) ack.val
  have roomE : fx.length + (ackEffects t a.choice (segment W.view p) ack.val).length ≤ 24 := by
    rw [hR] at room
    unfold ackResult at room
    split_ifs at room <;> simp only [List.length_append] at room ⊢ <;> omega
  obtain ⟨w, hw, hwv⟩ := wire_spos ack ack.val rfl
  obtain ⟨s5, h5, tcb5, mid5⟩ := push_fx_mid W mid4 (.PathAck w) (by
    unfold ackEffects at roomE; simp only [List.length_append, List.length_cons] at roomE; omega)
    (fun _ h => by cases h)
  have he5 : effect W.view (rules.Fx.PathAck w) = TcpSpec.Effect.pathAck (TcpSpec.wireSeq ack.val) := by
    simp only [effect, hwv]
  rw [he5] at mid5
  have st4 : state s4.tcb.state = (ackDone t a.choice (segment W.view p) ack.val).state :=
    mid4.body.tcb.state
  obtain ⟨s6, h6, tcb6, mid6⟩ : ∃ s6,
      (if decide ((ackDone t a.choice (segment W.view p) ack.val).state = state types.State.Closed) = true
        then rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s5 types.Notice.Closed
        else ok s5) = ok s6 ∧ s6.tcb = s4.tcb ∧
      Mid W s6 a (ackDone t a.choice (segment W.view p) ack.val) []
        (fx ++ ackEffects t a.choice (segment W.view p) ack.val) := by
    by_cases hc : (ackDone t a.choice (segment W.view p) ack.val).state = .closed
    · have hc' : (ackDone t a.choice (segment W.view p) ack.val).state = state types.State.Closed := hc
      obtain ⟨s6, h6, tcb6, mid6⟩ := tell_mid W mid5 types.Notice.Closed (by
        unfold ackEffects at roomE
        simp only [hc, ↓reduceIte, List.length_append, List.length_cons] at roomE
        simp only [List.length_append, List.length_cons]; omega)
      refine ⟨s6, by simp only [hc', decide_true, ↓reduceIte, h6], by rw [tcb6, tcb5], ?_⟩
      unfold ackEffects
      simp only [hc, ↓reduceIte, ← List.append_assoc]
      exact mid6
    · have hc' : ¬ (ackDone t a.choice (segment W.view p) ack.val).state = state types.State.Closed := hc
      refine ⟨s5, by simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte], tcb5, ?_⟩
      unfold ackEffects
      simp only [hc, ↓reduceIte, List.append_nil]
      exact mid5
  -- The third duplicate ACK retransmits (RFC 5681 section 3.2 step 3).
  have hc2 := mid2.body.tcb.congestion
  have hd2 : s2.tcb.congestion.duplicate_acks.val =
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
        (segment W.view p)).congestion.duplicateAcks := by rw [← hc2]; rfl
  have hla2 : s2.tcb.congestion.limited_allowance.val =
      (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
        (segment W.view p)).congestion.limitedAllowance := by rw [← hc2]; rfl
  have hfr : b.fast_recovery = t.congestion.fastRecovery := hb.fastRecovery
  have hla : b.limited_allowance.val = t.congestion.limitedAllowance := hb.limitedAllowance
  have eR : ((TcpSpec.isDuplicateAck t (segment W.view p) ack.val &&
      (s2.tcb.congestion.duplicate_acks = 3#u64)) && (¬ b.fast_recovery)) =
      decide (TcpSpec.isDuplicateAck t (segment W.view p) ack.val ∧
        (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
          (segment W.view p)).congestion.duplicateAcks = 3 ∧ ¬t.congestion.fastRecovery) := by
    rw [and3_decide, hfr]
    have e : (s2.tcb.congestion.duplicate_acks = 3#u64) ↔
        (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
          (segment W.view p)).congestion.duplicateAcks = 3 := by
      rw [← hd2]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [e]
  have roomR : fx.length + (ackResult t a.choice (segment W.view p) ack.val).2.length ≤ 24 := by
    rw [hR] at room
    split at room
    · simp only [List.length_append] at room; omega
    · exact room
  obtain ⟨s7, h7, mid7, ins7⟩ : ∃ s7,
      (if decide (TcpSpec.isDuplicateAck t (segment W.view p) ack.val ∧
          (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
            (segment W.view p)).congestion.duplicateAcks = 3 ∧ ¬t.congestion.fastRecovery) = true
        then rules.TcpConnection.retransmit_head W.asRef W.asMut W.clone W.services s6
        else ok s6) = ok s7 ∧
      Mid W s7 a (ackResult t a.choice (segment W.view p) ack.val).1 []
        (fx ++ (ackResult t a.choice (segment W.view p) ack.val).2) ∧
      Inside a.choice (n + 1) (ackResult t a.choice (segment W.view p) ack.val).1 := by
    by_cases hP : TcpSpec.isDuplicateAck t (segment W.view p) ack.val ∧
        (TcpSpec.reactEcn t (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val)
          (segment W.view p)).congestion.duplicateAcks = 3 ∧ ¬t.congestion.fastRecovery
    · unfold ackResult at roomR ⊢
      rw [ite_of_pos _ _ hP] at roomR ⊢
      simp only [List.length_append] at roomR
      obtain ⟨s7, h7, mid7⟩ := retransmitHead_of s6 a (n + 1)
        (ackDone t a.choice (segment W.view p) ack.val)
        (fx ++ ackEffects t a.choice (segment W.view p) ack.val) mid6 ⟨i4, S', Y, D, sd4⟩
        (gDone.fit (by norm_num) near)
        (by simp only [List.length_append]; omega)
      refine ⟨s7, by rw [decide_eq_true hP]; exact h7, by rw [← List.append_assoc]; exact mid7,
        TcpSpec.retransmitHead_inner i4, S', Y, D,
        (TcpSpec.SendReach.retransmitHead_side _ sd4).1⟩
    · unfold ackResult
      rw [ite_of_neg _ _ hP]
      refine ⟨s6, by rw [decide_eq_false hP]; rfl, mid6, i4, S', Y, D, sd4⟩
  -- The send a duplicate ACK or fast recovery releases (RFC 5681 section 3.2).
  have eD : ((TcpSpec.isDuplicateAck t (segment W.view p) ack.val &&
      ((3#u64 <= s2.tcb.congestion.duplicate_acks) ||
        (b.limited_allowance < s2.tcb.congestion.limited_allowance))) || b.fast_recovery) =
      ackSends t a.choice (segment W.view p) ack.val := by
    unfold ackSends
    rw [u64_dec_le, u64_dec_lt, hd2, hla2, hla, hfr]
    rfl
  have run : ∀ x, rules.TcpConnection.receive_ack W.asRef W.asMut W.clone W.services s p ack = x ↔
      (if ackSends t a.choice (segment W.view p) ack.val = true then do
          let i1 ← control.Tcb.usable_right s7.tcb
          let room ← control.sub0 i1 s7.tcb.snd_next
          let i2 ← rules.TcpConnection.payload_limit W.asRef W.asMut W.clone W.services s7
          let i3 ← control.min64 s7.unsent i2
          let count ← control.min64 room i3
          rules.TcpConnection.dispatch W.asRef W.asMut W.clone W.services s7 count
        else ok s7) = x := by
    intro x
    unfold rules.TcpConnection.receive_ack
    simp only [hbe, hdup, h1, h2, h3, h4, hw, h5, bind_ok]
    rw [tcb5, state_is st4]
    simp only [bind_ok]
    rw [h6]
    simp only [bind_ok]
    rw [eR, h7]
    simp only [bind_ok]
    rw [eD]
  by_cases hS : ackSends t a.choice (segment W.view p) ack.val = true
  · have r7 := mid7.body.tcb
    have pos7 := ins7.1.positions
    obtain ⟨x, hx, hxv⟩ := usable_right_spec r7 pos7.sendWindow
    obtain ⟨rm, hrm, hrmv⟩ := TableProofs.ok_of_spec (sub0_spec x s7.tcb.snd_next)
    obtain ⟨pl, hpl, hplv⟩ := payload_limit_spec W mid7.body mid7.frame.serves
      (fun e he => (ins7.1.wf.2.2.1.2.2.2.2.1 e he).1)
    obtain ⟨m1, hm1, hm1v⟩ := TableProofs.ok_of_spec (min64_spec s7.unsent pl)
    obtain ⟨cnt, hcnt, hcntv⟩ := TableProofs.ok_of_spec (min64_spec rm m1)
    obtain ⟨base, text, -, -, hu, -⟩ := mid7.body.send
    have hn7 : (s7.tcb.snd_next.val : Int) = (ackResult t a.choice (segment W.view p) ack.val).1.sndNext :=
      r7.sndNext
    have hcount : cnt.val = ackCount (ackResult t a.choice (segment W.view p) ack.val).1 := by
      unfold ackCount
      rw [hcntv, hm1v, hrmv, hplv, hu]
      omega
    rw [hR] at room
    rw [ite_of_pos _ _ hS] at room
    simp only [List.length_append] at room
    obtain ⟨s8, h8, mid8⟩ := dispatch_of s7 a (n + 1) _ _ cnt mid7 ins7 (by omega)
      (gResult.fit (by norm_num) near)
      (by rw [hcount]; simp only [List.length_append]; omega)
    refine ⟨s8, (run _).mpr ?_, ?_⟩
    · simp only [hS, ↓reduceIte, hx, hrm, hpl, hm1, hcnt, bind_ok, h8]
    · rw [hR, ite_of_pos _ _ hS]
      dsimp only
      rw [← hcount, ← List.append_assoc]
      exact mid8
  · refine ⟨s7, (run _).mpr ?_, ?_⟩
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    · rw [hR, ite_of_neg _ _ hS]
      exact mid7

/-! ## The contracts

The scoreboard's ranges are separated by `Tcb.Carried`
(`Tcb.SendFacts`'s `Scoreboard.Sep`), and the MSS is its 16-bit value.
The congestion words come from the caller (`Tcb.WordsFit` for
`ack_advance`, `Tcb.WordsNear` for `receive_ack`, which grows them before
it retransmits and sends: `ackResult_grows`), with the queue's counts in
order (`Tcb.SentOrder`). -/

/-- `AckAdvanceContract`, word for word. -/
theorem ack_advance_of (W : World B S) :
    AckAdvanceContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ack mid ins exact words fresh holds
  exact ack_advance_mid W mid ins p ack exact holds fresh ins.1.sendFacts.2.1
    (congestionFits_of words ins.1.sendFacts.1.1.1)

/-- `ReceiveAckContract`, over the contracts of `retransmit_head` and
`dispatch`. -/
theorem receive_ack_of (W : World B S)
    (retransmitHead_of : RetransmitHeadContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (dispatch_of : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveAckContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ack mid ins slack near exact fresh holds notSent room
  exact receive_ack_mid W retransmitHead_of dispatch_of mid ins slack p ack exact room holds notSent
    fresh ins.1.sendFacts.2.1 near ins.1.sendFacts.sentOrder.1

#print axioms ack_advance_of
#print axioms receive_ack_of
#print axioms new_ack_wide
#print axioms duplicate_ack_wide
#print axioms mid_peer
#print axioms ackAdvance_stays
#print axioms sack_len_ne
#print axioms ack_advance_mid
#print axioms ackAdvance_shape
#print axioms ackAdvance_mss
#print axioms receiveAck_eq
#print axioms receive_ack_mid

end TcpEngineRefines
