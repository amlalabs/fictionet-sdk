import TcpEngineRefines.Timers.Sample
import TcpEngineRefines.Send.RingFind
import TcpEngineRefines.Events.Paws

/-! # Taking an RTT sample on a new acknowledgment (RFC 6298, RFC 7323)

The two wrappers fork C's `take_ack` calls, in the middle of an event:

- `take_sample_mid`: `take_sample ack` is `TcpSpec.takeSample`. The timed
  transmission is the TCB's, or else the first outstanding entry sent once
  and wholly covered by `ack` (`sampled_spec`, Karn's rule, RFC 6298
  section 3). A covered one gives `now - sentAt` to the estimator
  (`sample_rtt_mid`) and clears the timing.
- `take_timestamp_sample_mid`: `take_timestamp_sample p ack` is
  `TcpSpec.takeTimestampSample`. On a new cumulative ACK with timestamps in
  use, an echo matching a transmission recorded before now gives the
  timestamp clock minus TSecr, modulo 2^32 (RFC 7323 section 4.1);
  otherwise `takeSample`.

The engine keeps only the timestamp records above SND.UNA (`liveStamps`),
the spec all of `tsHistory`. Between steps `Rel.stale` says a record at or
below SND.UNA exists only while SND.UNA = SND.NXT; an ACK above SND.UNA and
at most SND.NXT rules that out, so on a new acceptable ACK the two searches
agree (`live_all`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- Clearing the RTT timing keeps the middle of an event. -/
theorem mid_timing_none {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) :
    Mid W { s with tcb := { s.tcb with timing := none } } a { t with timing := none } rel fx := by
  have r := mid.body.tcb
  have r' : TcbRel { s.tcb with timing := none } { t with timing := none } :=
    { r with timing := rfl }
  have k : Keeps t { t with timing := none } := by constructor <;> rfl
  exact mid_tcb mid r' k (SendShape.keep k rfl)

/-- The settle of `take_sample` on a timed transmission `m`: a covered one
gives `now - sentAt` to the estimator and clears the timing. -/
theorem take_sample_settle (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (m : control.Timed) (ack : U64) :
    ∃ s', (if m.stop <= ack then do
        let sample ← control.sub0 s.tcb.now m.sent_at
        let self1 ← rules.TcpConnection.sample_rtt W.asRef W.asMut W.clone W.services s sample
        ok { self1 with tcb := { self1.tcb with timing := none } }
      else ok s) = ok s' ∧
      Mid W s' a (if (timed m).stop ≤ (ack.val : Int) then
        { t with rtt := TcpSpec.sampleRtt t.rtt (t.now - (timed m).sentAt), timing := none }
        else t) rel fx := by
  have r := mid.body.tcb
  by_cases h : m.stop.val ≤ ack.val
  · have h' : (timed m).stop ≤ (ack.val : Int) := by simp only [timed]; exact_mod_cast h
    have hb : m.stop ≤ ack := h
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.now m.sent_at)
    obtain ⟨s1, hs1, mid1⟩ := sample_rtt_mid W mid d
    refine ⟨{ s1 with tcb := { s1.tcb with timing := none } }, ?_, ?_⟩
    · simp only [hb, ↓reduceIte, hd, hs1, bind_ok]
    · have hn : d.val = t.now - (timed m).sentAt := by
        rw [hdv, r.now]; rfl
      simp only [h', ↓reduceIte]
      rw [← hn]
      exact mid_timing_none mid1
  · have h' : ¬ (timed m).stop ≤ (ack.val : Int) := by simp only [timed]; exact_mod_cast h
    have hb : ¬ m.stop ≤ ack := h
    refine ⟨s, ?_, ?_⟩
    · simp only [hb, ↓reduceIte]
    · simp only [h', ↓reduceIte]
      exact mid

/-- RFC 6298 sections 2 and 3 (`TcpSpec.takeSample`): the TCB's timed
transmission, or else the first entry sent once and covered by `ack`, gives
a sample once `ack` covers it. The queue is a chain ending below 2^64, so
no entry's end overflows. -/
theorem take_sample_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding) (hhi : hi < 2 ^ 64)
    (ack : U64) :
    ∃ s', rules.TcpConnection.take_sample W.asRef W.asMut W.clone W.services s ack = ok s' ∧
      Mid W s' a (TcpSpec.takeSample t ack.val) rel fx := by
  have r := mid.body.tcb
  obtain ⟨base, text, -, sv, -⟩ := mid.body.send
  have ht := r.timing
  unfold rules.TcpConnection.take_sample TcpSpec.takeSample
  cases hm : s.tcb.timing with
  | some m =>
    rw [hm] at ht
    simp only [Option.map_some] at ht
    rw [← ht]
    simp only [Option.some_or]
    have mid' : Mid W { s with tcb := { s.tcb with timing := some m } } a t rel fx := by
      rw [← hm]; exact mid
    simp only [bind_ok]
    exact take_sample_settle W mid' m ack
  | none =>
    rw [hm] at ht
    simp only [Option.map_none] at ht
    rw [← ht]
    simp only [Option.none_or]
    have mid' : Mid W { s with tcb := { s.tcb with timing := none } } a t rel fx := by
      rw [← hm]; exact mid
    obtain ⟨o, ho, orel⟩ := sampled_spec sv chain hhi ack
    rw [ho, bind_ok]
    generalize hy : (t.outstanding.find? fun s =>
      decide (s.transmissions = 1 ∧ s.start + s.length ≤ (ack.val : Int))) = y at orel ⊢
    cases orel with
    | none =>
      simp only [bind_ok, Option.map_none]
      exact ⟨_, rfl, mid'⟩
    | some hr =>
      rename_i x y
      have hmem := List.mem_of_find?_eq_some hy
      have hend := (chain_ends_le _ _ _ chain).2 _ hmem
      have hx := sentEnd_rel hr
      obtain ⟨n, hn, hnv⟩ := sent_end_spec x (le_u64_max _ (by omega))
      simp only [hn, bind_ok, Option.map_some]
      have tm : timed { start := x.start, stop := n, sent_at := x.sent_at } =
          ⟨y.start, y.start + y.length, y.sentAt⟩ := by
        have h1 := hr.start
        unfold spos at h1
        simp only [timed, TcpSpec.Timed.mk.injEq]
        refine ⟨h1, by rw [hnv]; exact hx, hr.sentAt⟩
      have := take_sample_settle W mid' { start := x.start, stop := n, sent_at := x.sent_at } ack
      rw [tm] at this
      exact this

/-- `Rel.stale` on a new acceptable ACK: with SND.UNA below the ACK and the
ACK at most SND.NXT, no record is at or below SND.UNA, so the engine's
records are the whole history. -/
theorem live_all {t : TcpSpec.Tcb}
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (moving : t.sndUna < t.sndNext) : liveStamps t = t.tsHistory := by
  unfold liveStamps
  apply List.filter_eq_self.mpr
  intro h hh
  simp only [decide_eq_true_eq]
  by_contra c
  have := stale h hh (by omega)
  omega

/-- RFC 7323 section 4.1: the sample from an echoed timestamp, the clock
minus TSecr modulo 2^32. -/
theorem echo_sample (x e : U32) :
    ((x.val : Nat) + 2 ^ 32 - e.val) % 2 ^ 32 = (seq x - seq e).toNat := by
  have hx := x.hBounds
  have he := e.hBounds
  simp only [UScalarTy.numBits] at hx he
  unfold seq
  rw [wrap_diff e.val x.val (by omega) (by omega)]
  norm_num

/-- RFC 7323 section 4.1 and RFC 6298 section 3
(`TcpSpec.takeTimestampSample`): on a new cumulative ACK with timestamps in
use, an echo matching a record made before now gives the sample; any other
ACK above SND.UNA takes `takeSample`. `stale` is `Rel.stale` at the event's
start (the ACK path changes neither the history nor SND.UNA before this
call); `within` is the ACK's acceptability (SEG.ACK =< SND.NXT, RFC 9293
section 3.10.7.4). -/
theorem take_timestamp_sample_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding) (hhi : hi < 2 ^ 64)
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (p : types.Segment B) (ack : U64) (within : (ack.val : Int) ≤ t.sndNext) :
    ∃ s', rules.TcpConnection.take_timestamp_sample W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.takeTimestampSample t (segment W.view p) ack.val) rel fx := by
  have r := mid.body.tcb
  obtain ⟨base, text, -, sv, -⟩ := mid.body.send
  have hu := r.sndUna
  unfold spos at hu
  unfold rules.TcpConnection.take_timestamp_sample TcpSpec.takeTimestampSample
  by_cases old : ack.val ≤ s.tcb.snd_una.val
  · have old' : (ack.val : Int) ≤ t.sndUna := by omega
    have hb : ack ≤ s.tcb.snd_una := old
    simp only [hb, ↓reduceIte, old']
    exact ⟨s, rfl, mid⟩
  have old' : ¬ (ack.val : Int) ≤ t.sndUna := by omega
  have hb : ¬ ack ≤ s.tcb.snd_una := old
  simp only [hb, ↓reduceIte, old', r.timestampsActive]
  cases hact : t.timestampsActive with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact take_sample_mid W mid chain hhi ack
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, segment_timestamps_eq]
    cases hts : p.options.timestamps with
    | none =>
      simp only [Option.map_none]
      exact take_sample_mid W mid chain hhi ack
    | some ts =>
      simp only [Option.map_some]
      have live := live_all stale (by omega)
      obtain ⟨b, hb', hbv⟩ := echoed_spec sv ts.echo s.tcb.now
      rw [live, r.now] at hbv
      rw [hb', bind_ok]
      cases b with
      | true =>
        obtain ⟨h, hh, h1, h2⟩ := hbv.mp rfl
        have hf : (t.tsHistory.find? fun h => h.1 == seq ts.echo && decide (h.2.1 < t.now)).isSome :=
          List.find?_isSome.mpr ⟨h, hh, by simp [h1, h2]⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hf
        rw [hy]
        simp only [↓reduceIte]
        obtain ⟨x, hx, hxv⟩ := timestamp_spec r mid.body.clock
        have hcast : (UScalar.cast .U64 x).val = x.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have := x.hBounds; simp only [UScalarTy.numBits] at *; omega)
        have hcast' : (UScalar.cast .U64 ts.echo).val = ts.echo.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have := ts.echo.hBounds; simp only [UScalarTy.numBits] at *; omega)
        have xb := x.hBounds
        have eb := ts.echo.hBounds
        simp only [UScalarTy.numBits] at xb eb
        obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
          (U64.add_spec (x := UScalar.cast .U64 x) (y := 4294967296#u64) (by scalar_tac))
        obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
          (U64.sub_spec (x := i2) (y := UScalar.cast .U64 ts.echo) (by scalar_tac))
        let sample : U64 := i4 &&& 4294967295#u64
        have hsv : sample.val = (seq x - seq ts.echo).toNat := by
          rw [← echo_sample x ts.echo]
          simp only [sample]
          rw [masked, hi4v.1, hi2v, hcast, hcast']
          rw [show (4294967296#u64 : U64).val = 4294967296 from rfl]
          omega
        obtain ⟨s1, hs1, mid1⟩ := sample_rtt_mid W mid sample
        refine ⟨{ s1 with tcb := { s1.tcb with timing := none } }, ?_, ?_⟩
        · simp only [hx, bind_ok, lift, cycle_spec, hi2, hi4]
          rw [hs1, bind_ok]
        · rw [← hxv, ← hsv]
          have m2 := mid_timing_none mid1
          rw [hact] at m2
          exact m2
      | false =>
        have hn : (t.tsHistory.find? fun h => h.1 == seq ts.echo && decide (h.2.1 < t.now)) = none := by
          apply List.find?_eq_none.mpr
          intro h hh c
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
          exact absurd (hbv.mpr ⟨h, hh, c.1, c.2⟩) (by simp)
        rw [hn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact take_sample_mid W mid chain hhi ack

#print axioms take_sample_settle
#print axioms take_sample_mid
#print axioms take_timestamp_sample_mid

end TcpEngineRefines
