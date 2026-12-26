import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tup.SentTupCursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # `Conn::sent` on the retry record

An acknowledgment alone keeps it, a segment that takes sequence space ends a deferred first handoff, and no send
starts one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix sent_tail_shape sent_cold_fields)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The tail of `sent` after the tuple step keeps the first-handoff marker, and with no
SYN or FIN the whole retry record. -/
private theorem after_tuple_retrans (before sent : conn.Conn B E) (plan : output.Plan)
    (synFin : U8) (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle
      timerChanged = ok sent) :
    sent.incarnation.retrans.first_handoff = before.incarnation.retrans.first_handoff ∧
      (synFin = 0#u8 → sent.incarnation.retrans = before.incarnation.retrans) := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.first_handoff =
        before.incarnation.retrans.first_handoff ∧
      (synFin = 0#u8 → coldRow.incarnation.retrans = before.incarnation.retrans) := by
    split at coldRun
    · rename_i hsf
      refine ⟨?_, fun h0 => by subst h0; exact absurd hsf (by decide)⟩
      split at coldRun
      · split at coldRun
        · exact (sent_cold_fields iR iM eR eM before coldRow plan prevMax endSeq now
            coldRun).2.2.2.2.1
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) =
      ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentRetry : sent.incarnation.retrans = coldRow.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetry]
  exact coldKept

/-- The tuple step of a segment that uses no sequence space and carries no text keeps the
retry record. -/
private theorem tup_retrans_quiet (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
    (noText : plan.text = 0#u64) (quiet : end1 = plan.seq) :
    (tupToConn tup).incarnation.retrans = self5.incarnation.retrans := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  split at run
  · rename_i hc
    exfalso
    simp [noText, noMore, quiet] at hc
  · obtain rfl := ok_inj run
    rfl

/-- The tuple step starts no deferred first handoff, and that of a segment that uses sequence space past SND.MAX, sent
with nothing outstanding (SND.MAX = SND.UNA), ends any. A segment that ends at or before SND.MAX keeps the marker. -/
theorem tup_handoff (self5 : conn.Conn B E) (plan : output.Plan)
    (end1 prev_max now : U64) (tc : Bool) (tup : TcpLayerTopTimersBurstSent.SentTup B E)
    (run : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc = ok tup)
 :
    ((tupToConn tup).incarnation.retrans.first_handoff = .Deferred →
        self5.incarnation.retrans.first_handoff = .Deferred) ∧
      (end1 ≠ plan.seq → prev_max = self5.incarnation.send.una → prev_max.val < end1.val →
        (tupToConn tup).incarnation.retrans.first_handoff = .None) ∧
      (end1.val ≤ prev_max.val →
        (tupToConn tup).incarnation.retrans.first_handoff = self5.incarnation.retrans.first_handoff) := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨rto, _, run⟩ := bind_ok_inv run
    obtain ⟨t1, ht1, run⟩ := bind_ok_inv run
    have marker : (tupToConn t1).incarnation.retrans.first_handoff =
        self5.incarnation.retrans.first_handoff := by
      split at ht1
      · obtain ⟨largest, _, ht1⟩ := bind_ok_inv ht1
        simp only [lift, bind_ok] at ht1
        obtain ⟨self6, hs6, ht1⟩ := bind_ok_inv ht1
        have m6 : self6.incarnation.retrans.first_handoff =
            self5.incarnation.retrans.first_handoff := by
          split at hs6
          · exact (sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6 plan
              prev_max end1 now hs6).2.2.2.2.1
          · obtain rfl := ok_inj hs6; rfl
        obtain ⟨⟨_, _⟩, _, ht1⟩ := bind_ok_inv ht1
        simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        exact m6
      · obtain rfl := ok_inj ht1
        rfl
    rcases t1 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, _, x26, x27, x28, x29, x30, x44, x31, x32, x33, x34, x35, x36, x36b, _, rl1, x38, x39, x40, x41, x42, x43, isnChosenAt, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59⟩
    dsimp only [tupToConn] at marker
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨i49, s7, rl2, es2, b15⟩, hquad, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    dsimp only [tupToConn]
    split at hquad
    · obtain ⟨⟨fh, fd⟩, hh, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨_, _, hquad⟩ := bind_ok_inv hquad
      obtain ⟨⟨i50, i51, fh1, b16, es3⟩, h50, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨es4, at1⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      obtain ⟨⟨i52, b17⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      show (fh1 = .Deferred → _) ∧ (_ → _ → _ → fh1 = .None) ∧ (_ → fh1 = _)
      cases observed : rl1.first_handoff <;> simp [observed] at hh
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [Bool.false_eq_true, ↓reduceIte] at h50
        obtain ⟨⟨a, b, c⟩, _, h50⟩ := bind_ok_inv h50
        simp only [uncurry_apply_pair] at h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        have none_ : fh1 = .None := e.2.2.1.symm
        exact ⟨fun put => (nomatch none_.symm.trans put), fun _ _ _ => none_,
          fun _ => none_.trans (observed.symm.trans marker)⟩
      · obtain ⟨rfl, rfl⟩ := hh
        simp only [↓reduceIte] at h50
        obtain ⟨fh2, hfh2, h50⟩ := bind_ok_inv h50
        have e := ok_inj h50
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
        refine ⟨fun _ => marker.symm.trans observed, ?_, ?_⟩
        · intro _ _ gt
          split at hfh2
          · exact (ok_inj hfh2).symm
          · rename_i hng
            exact absurd gt hng
        · intro noGrowth
          split at hfh2
          · rename_i growth
            exact (Nat.not_lt.mpr noGrowth growth).elim
          · exact (ok_inj hfh2).symm.trans (observed.symm.trans marker)
    · rename_i hc
      obtain ⟨⟨_, _⟩, _, hquad⟩ := bind_ok_inv hquad
      simp only [uncurry_apply_pair] at hquad
      have hrl := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj hquad)).2).2).1
      rw [← hrl]
      exact ⟨marker.symm.trans, fun occ eqp _ => by simp [bne_iff_ne, occ, eqp] at hc, fun _ => marker⟩
  · rename_i hc
    obtain rfl := ok_inj run
    exact ⟨id, fun occ eqp _ => by simp [bne_iff_ne, occ, eqp] at hc, fun _ => rfl⟩

/-- A sent segment with no text, SYN or FIN keeps the retry record. -/
theorem sent_quiet_retrans (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (t0 : built.plan.text = 0#u64)
    (f0 : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    sent.incarnation.retrans = old.incarnation.retrans := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have quiet : end1 = built.plan.seq := by
    by_contra hne
    have z : (0#u64 : U64).val = 0 := rfl
    rcases occupied.mp hne with p | p
    · rw [t0, z] at p; exact absurd p (Nat.lt_irrefl 0)
    · exact p f0
  have tupleKept := tup_retrans_quiet iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun t0 quiet
  have nativeRetry : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  rw [(after_tuple_retrans iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).2 f0,
    tupleKept, nativeRetry]

/-- A segment that uses sequence space from SND.UNA on, sent with nothing outstanding, ends
any deferred first handoff. -/
theorem sent_handoff_cleared (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (idle : old.incarnation.send.una = old.incarnation.send.max)
    (occ : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (seqGe : old.incarnation.send.una.val ≤ built.plan.seq.val) :
    sent.incarnation.retrans.first_handoff = .None := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle' tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState hend occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold
  have hne : end1 ≠ built.plan.seq := occupied.mpr occ
  have hge : built.plan.seq.val ≤ end1.val := by
    rw [hend]; split <;> split <;> omega
  have hne' : end1.val ≠ built.plan.seq.val := fun h => hne (UScalar.eq_of_val_eq h)
  have hmax : old.incarnation.send.max.val = old.incarnation.send.una.val := by rw [idle]
  have hgt : old.incarnation.send.max.val < end1.val := by omega
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have eqp : old.incarnation.send.max = self5.incarnation.send.una := by rw [una5, idle]
  have cleared := (tup_handoff iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple tupleRun).2.1 hne eqp hgt
  rw [(after_tuple_retrans iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).1, cleared]

/-- A send starts no deferred first handoff. -/
theorem sent_handoff_deferred (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (put : sent.incarnation.retrans.first_handoff = .Deferred) :
    old.incarnation.retrans.first_handoff = .Deferred := by
  revert put
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle' tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun
    remainder _hs1cold put
  rw [(after_tuple_retrans iR iM eR eM _ sent built.plan _ _ _ _ _ _ remainder).1] at put
  have before := (tup_handoff iR iM eR eM self5 built.plan end1 old.incarnation.send.max now tc1 tuple tupleRun).1 put
  rwa [shape5, shape4, shape3, shape2, shape1] at before

end TcpLayerTopRowEmitRecords
