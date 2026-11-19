import TcpEngineRefines.Contracts
import TcpEngineRefines.Timers.PollKeep
import TcpEngineRefines.Timers.Finalize
import TcpEngineRefines.Timers.Rto
import TcpEngineRefines.Congestion
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Send.SendFin
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.Timers
import TcpEngineSpec.SendStep
import TcpEngineSpec.Machine

/-! # The zero-window probe and the whole poll (unit T15)

`zero_window_probe_of`: the translated `zero_window_probe` is
`TcpSpec.zeroWindowProbe` while persisting (RFC 9293 section 3.8.6.1),
given `render`'s contract (T5). With text queued and room for it, one
octet goes out as a new queue entry; otherwise a bare probe at SND.NXT - 1
goes out and the persist interval doubles.

`poll_of`: the translated `poll` is `TcpSpec.poll`, the ten arms joined
(RFC 9293 sections 3.8.3, 3.8.4, 3.8.6.1, 3.8.6.3 and 3.10.8, RFC 6298
section 5), given the contracts of `timeout` (T7), `zero_window_probe` and
`dispatch` (T6). The arms of `Timers/Poll.lean` and `Timers/PollKeep.lean`
are proved; the override arm (RFC 9293 section 3.8.6.2.1) is here: the
idle restart, then `dispatch` of as much as both windows and one segment
allow, then the override timer stops.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Two timer rows -/

/-- Stopping the override timer writes only its row. -/
theorem override_clear_rel {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    ∃ tt, control.Tcb.set_deadline tc control.OVERRIDE none = ok { tc with timers := tt } ∧
      TcbRel { tc with timers := tt } { t with overrideAt := none } := by
  obtain ⟨tt, h, inv, rows⟩ := set_deadline_spec tc r.table control.OVERRIDE
    (by rw [override_val]; omega) none
  exact ⟨tt, h,
    { r with
      table := inv
      pending := row_other rows (by rows_ne) r.pending
      application := row_other rows (by rows_ne) r.application
      timeWait := row_other rows (by rows_ne) r.timeWait
      retransmit := row_other rows (by rows_ne) r.retransmit
      ackDue := row_other rows (by rows_ne) r.ackDue
      probe := row_other rows (by rows_ne) r.probe
      override := row_same rows rfl
      keep := row_other rows (by rows_ne) r.keep }⟩

/-- Setting the persist timer writes only its row. -/
theorem probe_set_rel {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (d : Option U64) (D : Option TcpSpec.Tick) (hd : stored d D) :
    ∃ tt, control.Tcb.set_deadline tc control.PROBE d = ok { tc with timers := tt } ∧
      TcbRel { tc with timers := tt } { t with probeAt := D } := by
  obtain ⟨tt, h, inv, rows⟩ := set_deadline_spec tc r.table control.PROBE
    (by rw [probe_val]; omega) d
  exact ⟨tt, h,
    { r with
      table := inv
      pending := row_other rows (by rows_ne) r.pending
      application := row_other rows (by rows_ne) r.application
      timeWait := row_other rows (by rows_ne) r.timeWait
      retransmit := row_other rows (by rows_ne) r.retransmit
      ackDue := row_other rows (by rows_ne) r.ackDue
      probe := row_same rows hd
      override := row_other rows (by rows_ne) r.override
      keep := row_other rows (by rows_ne) r.keep }⟩

/-! ## The zero-window probe (RFC 9293 section 3.8.6.1) -/

/-- The states `persisting` admits hold sequence space. -/
theorem sending_holds {t : TcpSpec.Tcb} (h : TcpSpec.sending t = true) :
    TcpSpec.holdsSequence t.state = true := by
  unfold TcpSpec.sending at h
  cases hs : t.state <;> simp_all [TcpSpec.holdsSequence]

/-- `zero_window_probe` is `TcpSpec.zeroWindowProbe`, from `render`'s
contract. -/
theorem zero_window_probe_of (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ZeroWindowProbeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid ins slack persist room
  have b := mid.body
  have r := b.tcb
  have pos := ins.1.positions
  have wf := ins.1.wf
  have scale := pos.scale
  obtain ⟨SS, Y, D, side⟩ := ins.2
  have sendg : TcpSpec.sending t = true := by
    have := persist
    simp only [TcpSpec.persisting, Bool.and_eq_true] at this
    exact this.1.1.1
  have holds := sending_holds sendg
  have empty : t.outstanding = [] := TcpSpec.persisting_empty t wf persist
  have spare : t.outstanding.length < t.sentCapacity := TcpSpec.zeroWindowProbe_place t wf persist
  have above : ∀ e ∈ t.held, t.rcvNext < e.1 := fun e he => (wf.2.2.1.2.2.2.2.1 e he).1
  obtain ⟨i, hi, hiv⟩ := payload_limit_spec W b mid.frame.serves above
  have hb := sent_spare_spec W s t b
  rw [show decide (t.outstanding.length < t.sentCapacity) = true from decide_eq_true spare] at hb
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  have fx1 : (TcpSpec.zeroWindowProbe t).2.length = 1 := by
    unfold TcpSpec.zeroWindowProbe; split <;> rfl
  have room1 : fx.length < 24 := by omega
  have hz : decide (s.unsent = 0#u64) = t.unsent.isEmpty := by
    cases h : t.unsent with
    | nil =>
      have : s.unsent.val = 0 := by rw [hu, h]; rfl
      simp only [List.isEmpty_nil, decide_eq_true_eq]
      exact UScalar.eq_of_val_eq this
    | cons _ _ =>
      simp only [List.isEmpty_cons, decide_eq_false_iff_not]
      intro h0
      have : s.unsent.val = 0 := by rw [h0]; rfl
      rw [hu, h] at this; simp at this
  have hp : decide (i = 0#u64) = decide (TcpSpec.payloadLimit t = 0) := by
    apply decide_eq_decide.mpr
    rw [← hiv]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  by_cases idle : (t.unsent.isEmpty || decide (TcpSpec.payloadLimit t = 0)) = true
  · -- A bare probe at SND.NXT - 1; the persist interval doubles.
    obtain ⟨iv, hiv1, hivv⟩ := later_spec s.tcb.probe_interval s.tcb.probe_interval
    obtain ⟨at', hat, hatv⟩ := later_spec s.tcb.now iv
    have hd : stored (some at') (some (t.now + 2 * t.probeInterval)) := by
      have pi := r.probeInterval
      have nw := r.now
      have f63 : far = 2 ^ 63 := rfl
      simp only [stored, Option.map_some, Option.some.injEq]
      omega
    obtain ⟨tt, hset, r1⟩ := probe_set_rel r (some at') _ hd
    let t' : TcpSpec.Tcb :=
      { t with probeAt := some (t.now + 2 * t.probeInterval), probeInterval := 2 * t.probeInterval }
    have r2 : TcbRel { s.tcb with timers := tt, probe_interval := iv } t' :=
      { r1 with
        probeInterval := by
          show iv.val = min (2 * t.probeInterval) far
          have pi := r.probeInterval
          have f63 : far = 2 ^ 63 := rfl
          omega }
    have k : Keeps t t' := by constructor <;> rfl
    have m1 := mid_tcb mid r2 k (fun base text c => SendShape.keep k rfl base text c)
    obtain ⟨seg, hseg, hv⟩ :=
      keep_probe_spec W { s with tcb := { s.tcb with timers := tt, probe_interval := iv } } r2 scale
    obtain ⟨s', hemit, -, m'⟩ := emit_mid W m1 seg room1
    refine ⟨s', ?_, ?_⟩
    · unfold rules.Tcp.zero_window_probe
      simp only [hi, hb, bind_ok, hz, hp]
      rw [ite_eq_left (by simpa using idle)]
      simp only [hiv1, hat, hset, bind_ok, lift]
      have emitted := congrArg (fun result => Aeneas.Std.bind result
        (fun probe => rules.Tcp.emit W.asRef W.asMut W.clone W.services
          { s with tcb := { s.tcb with timers := tt, probe_interval := iv } } probe)) hseg
      simpa only [Aeneas.Std.bind_assoc, bind_ok, hemit] using emitted
    · have spec : TcpSpec.zeroWindowProbe t = (t', [.segment (TcpSpec.message
          (seq := TcpSpec.wireSeq (t.sndNext - 1))
          (ack := some (TcpSpec.wireSeq t.rcvNext)) (window := TcpSpec.advertised t))]) := by
        unfold TcpSpec.zeroWindowProbe
        rw [ite_eq_left idle]
      rw [spec]
      have hv' : segment W.view seg = TcpSpec.message (seq := TcpSpec.wireSeq (t.sndNext - 1))
          (ack := some (TcpSpec.wireSeq t.rcvNext)) (window := TcpSpec.advertised t) := by
        have hv2 := hv
        simp only [effect, TcpSpec.Effect.segment.injEq] at hv2
        exact hv2
      rw [← hv']
      exact m'
  · -- One octet of new text, a new queue entry.
    have idle' : t.unsent.isEmpty = false ∧ TcpSpec.payloadLimit t ≠ 0 := by
      simpa using idle
    obtain ⟨x, rest, hxr⟩ : ∃ x rest, t.unsent = x :: rest := by
      cases h : t.unsent with
      | nil => rw [h] at idle'; simp at idle'
      | cons x rest => exact ⟨x, rest, rfl⟩
    have finNone : t.finSeq = none := by
      cases hf : t.finSeq with
      | none => rfl
      | some f =>
        have := (shape.fin (by rw [hf]; rfl)).2
        rw [hxr] at this; cases this
    have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
    have textEq : text = t.unsent := by rw [htext, empty]; simp
    have atNext : base = t.sndNext := by
      have := shape.cursor.unsent_at holds finNone
      rw [textEq] at this; omega
    have cap := side.capacity
    have sroom := side.room
    have lenPos : 1 ≤ t.unsent.length := by rw [hxr]; simp
    have endFits : s.tcb.snd_next.val + 1 < 2 ^ 64 := by
      have := pos.sendEnd
      rw [empty] at sroom
      simp only [TcpSpec.SendReach.dataCells] at sroom
      omega
    have nfits : s.tcb.snd_next.val + (1#u64).val ≤ U64.max := by
      have h1 : (1#u64 : U64).val = 1 := rfl
      rw [h1]; exact le_u64_max _ (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.add_spec nfits)
    have uns1 : (1#u64 : U64).val ≤ s.unsent.val := by
      have h1 : (1#u64 : U64).val = 1 := rfl
      rw [h1, hu]; exact lenPos
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.sub_spec uns1)
    let sp : TcpSpec.Sent :=
      { start := t.sndNext, data := t.unsent.take 1, psh := decide (t.unsent.length ≤ 1),
        firstSentAt := t.now, sentAt := t.now, probe := true }
    let e : send.Sent :=
      { send.Sent.EMPTY with
        start := s.tcb.snd_next, len := 1#u64, psh := (s.unsent <= 1#u64),
        first_sent_at := s.tcb.now, sent_at := s.tcb.now, probe := true }
    have erel : SentRel base text e sp :=
      { start := nxt
        syn := by simp [e, sp, send.Sent.EMPTY]
        fin := by simp [e, sp, send.Sent.EMPTY]
        psh := by
          show decide (s.unsent.val ≤ (1#u64 : U64).val) = decide (t.unsent.length ≤ 1)
          rw [hu]; rfl
        len := by show 1 = (t.unsent.take 1).length; rw [hxr]; simp
        data := by
          show t.unsent.take 1 = (text.drop (((s.tcb.snd_next.val +
            (if send.Sent.EMPTY.syn then 1 else 0) : Nat) : Int) - base).toNat).take 1
          simp only [send.Sent.EMPTY, Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [nxt, atNext, sub_self, Int.toNat_zero, List.drop_zero, textEq]
        retained := by
          show base ≤ ((s.tcb.snd_next.val + (if send.Sent.EMPTY.syn then 1 else 0) : Nat) : Int)
          simp only [send.Sent.EMPTY, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        firstSentAt := r.now
        sentAt := r.now
        transmissions := by simp [e, sp, send.Sent.EMPTY]
        timeoutSent := by simp [e, sp, send.Sent.EMPTY]
        probe := by simp [e, sp]
        probeMtu := by simp [e, sp, send.Sent.EMPTY] }
    obtain ⟨ok_, q', hpush, hbq, hview, -⟩ :=
      sent_push_back_spec s.sent base text t.outstanding (liveStamps t) sv e sp erel
        (by simp [e, send.Sent.EMPTY])
    have lenlt : s.sent.len.val < SENT.val := by
      rw [← ringEntries_length s.sent sv.len, sv.entries.length_eq, ← b.sentCapacity]
      exact spare
    have sv' := hview (hbq.mpr lenlt)
    -- The spec's step.
    let U : TcpSpec.Tcb :=
      { t with
        sndNext := t.sndNext + (t.unsent.take 1).length, unsent := t.unsent.drop 1,
        outstanding := t.outstanding ++ [sp], lastSentAt := t.now, probeAt := none }
    have hspec : TcpSpec.zeroWindowProbe t = (U, [.segment (TcpSpec.render U sp)]) := by
      unfold TcpSpec.zeroWindowProbe
      rw [ite_eq_right idle]
    have take1 : (t.unsent.take 1).length = 1 := by rw [hxr]; simp
    -- The engine's TCB after the probe.
    have r0 : TcbRel { s.tcb with snd_next := i1, last_sent_at := s.tcb.now }
        { t with sndNext := t.sndNext + (t.unsent.take 1).length, lastSentAt := t.now } :=
      { r with
        sndNext := by
          show (i1.val : Int) = t.sndNext + ((t.unsent.take 1).length : Int)
          rw [hi1v, take1]; push_cast; rw [nxt]; rfl
        lastSentAt := r.now }
    obtain ⟨tt, hset, r1⟩ := probe_set_rel r0 none none rfl
    have rU : TcbRel { s.tcb with snd_next := i1, last_sent_at := s.tcb.now, timers := tt } U :=
      { r1 with }
    -- The send side after the probe.
    have hu' : i2.val = U.unsent.length := by
      show i2.val = (t.unsent.drop 1).length
      rw [hi2v.1, hu, List.length_drop]; rfl
    have hu2' : U.unsent = text.drop (text.length - i2.val) := by
      show t.unsent.drop 1 = text.drop (text.length - i2.val)
      rw [hu', textEq]
      show t.unsent.drop 1 = t.unsent.drop (t.unsent.length - (t.unsent.drop 1).length)
      rw [List.length_drop]
      congr 1; omega
    have htext' : text = U.outstanding.flatMap (·.data) ++ U.unsent := by
      show text = (t.outstanding ++ [sp]).flatMap (·.data) ++ t.unsent.drop 1
      rw [empty, textEq]
      simp only [sp, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.take_append_drop]
    have shape' : SendShape base text U :=
      { cursor := fun _ => by
          show base + (text.length : Int) + (if t.finSeq.isSome then 1 else 0) =
            t.sndNext + ((t.unsent.take 1).length : Int) + ((t.unsent.drop 1).length : Int)
          rw [finNone, take1, List.length_drop, textEq, atNext]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        packed := by
          show Packed base (t.outstanding ++ [sp])
          rw [empty]
          exact ⟨by simp [sp, atNext], fun h => absurd rfl h, trivial⟩
        fin := fun h => by
          have : t.finSeq.isSome = true := h
          rw [finNone] at this; cases this
        quiet := fun _ => finNone }
    have board' : BoardView s.peer U :=
      boardView_extend b.board rfl rfl (by show t.sndNext ≤ t.sndNext + _; omega)
        (fun x hx => (side.sackRange x hx).2)
        (by
          show t.sndNext + ((t.unsent.take 1).length : Int) - t.sndUna ≤ 64 * SACK_WORDS.val
          have una : t.sndUna = t.sndNext := by
            have := persist
            simp only [TcpSpec.persisting, Bool.and_eq_true, decide_eq_true_eq] at this
            exact this.1.2
          have sf := b.sackFits
          rw [take1, una]; omega)
    have w0 := b.window
    have ob := mid.outlets
    have f := mid.frame
    have m1 : Mid W
        { s with
          tcb := { s.tcb with snd_next := i1, last_sent_at := s.tcb.now, timers := tt },
          unsent := i2, sent := q' } a U [] fx :=
      { body :=
          { tcb := rU
            window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
            send := ⟨base, text, rv, sv', hu', hu2', htext', shape'⟩
            gather := b.gather
            board := board'
            deferredLen := b.deferredLen
            deferredFull := b.deferredFull
            deferred := b.deferred
            retained := b.retained
            retainedExact := b.retainedExact
            options := b.options
            sentCapacity := b.sentCapacity
            clock := b.clock
            recvFits := b.recvFits
            sackFits := b.sackFits }
        outlets := ⟨ob.ip, ob.user⟩
        frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
          f.recv, f.deferFits⟩
        staged := mid.staged
        releasing := mid.releasing
        released := mid.released
        owed := mid.owed }
    have iU : Inside a.choice (n + 1) U := by
      have inner := TcpSpec.zeroWindowProbe_inner ins.1 (by omega) empty
      have sd := (TcpSpec.SendReach.zeroWindowProbe_side t side sendg).1
      rw [hspec] at inner sd
      exact ⟨inner, SS, Y, D, sd⟩
    have endLt : sentEnd e < 2 ^ 64 := by
      show s.tcb.snd_next.val + (1 + (if send.Sent.EMPTY.syn then 1 else 0) +
        (if send.Sent.EMPTY.fin then 1 else 0)) < 2 ^ 64
      simp only [send.Sent.EMPTY, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact endFits
    obtain ⟨seg, s2, hr, hsegv, -, -, m2⟩ := render _ a (n + 1) U fx base text e sp m1 iU rv erel
      endLt
    obtain ⟨s3, hemit, -, m3⟩ := emit_mid W m2 seg room1
    refine ⟨s3, ?_, ?_⟩
    · unfold rules.Tcp.zero_window_probe
      simp only [hi, hb, bind_ok, hz, hp]
      rw [ite_eq_right (by simpa using idle)]
      simp only [hi1, hi2, hset, bind_ok]
      rw [bind_pair_ok hpush]
      rw [bind_pair_ok hr]
      exact hemit
    · rw [hspec]
      rw [← hsegv]
      exact m3

#print axioms zero_window_probe_of

/-! ## The override arm (RFC 9293 section 3.8.6.2.1) -/

/-- The idle restart reads the RTO only against an idle time below `far`,
so the engine's capped RTO gives the spec's restart. -/
theorem idleRestart_capped (c : TcpSpec.Congestion) (ch : TcpSpec.Choice) (idle rto : Nat)
    (lt : idle < far) :
    TcpSpec.idleRestart c ch idle (min rto far) = TcpSpec.idleRestart c ch idle rto := by
  unfold TcpSpec.idleRestart
  by_cases h1 : idle > rto
  · have h2 : idle > min rto far := by omega
    rw [ite_eq_left h2, ite_eq_left h1]
  · have h2 : ¬ idle > min rto far := by omega
    rw [ite_eq_right h2, ite_eq_right h1]

/-- The override arm: the idle restart, the count both windows and one
segment allow, `dispatch` (T6's contract), and the override timer stops. -/
theorem override_arm (W : World B S)
    (disp : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (ins : Inside a.choice n t)
    (slack : n + 1 ≤ TcpSpec.innerSlack) :
    ∃ idle x c i room i1 i2 count s1 tt,
      control.sub0 s.tcb.now s.tcb.last_sent_at = ok idle ∧
      control.Tcb.rto { s.tcb with user_deadline := s.tcb.user_deadline } = ok x ∧
      control.idle_restart s.tcb.congestion s.choice idle x = ok c ∧
      control.Tcb.usable_right
        { s.tcb with congestion := c, user_deadline := s.tcb.user_deadline } = ok i ∧
      control.sub0 i s.tcb.snd_next = ok room ∧
      rules.Tcp.payload_limit W.asRef W.asMut W.clone W.services
        { s with tcb := { s.tcb with congestion := c, user_deadline := s.tcb.user_deadline } } =
          ok i1 ∧
      control.min64 s.unsent i1 = ok i2 ∧
      control.min64 room i2 = ok count ∧
      rules.Tcp.dispatch W.asRef W.asMut W.clone W.services
        { s with tcb := { s.tcb with congestion := c, user_deadline := s.tcb.user_deadline } }
          count = ok s1 ∧
      control.Tcb.set_deadline s1.tcb control.OVERRIDE none = ok { s1.tcb with timers := tt } ∧
      Mid W { s1 with tcb := { s1.tcb with timers := tt } } a
        { (TcpSpec.dispatch (TcpSpec.restarted t a.choice) a.choice
            (TcpSpec.ownCount t a.choice)).1 with overrideAt := none } []
        (TcpSpec.dispatch (TcpSpec.restarted t a.choice) a.choice
          (TcpSpec.ownCount t a.choice)).2 := by
  have b := mid.body
  have r := b.tcb
  have clock := b.clock
  have pos := ins.1.positions
  have f63 : far = 2 ^ 63 := rfl
  obtain ⟨idle, hidle, hidlev⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.now s.tcb.last_sent_at)
  obtain ⟨x, hx, hxv⟩ := rto_spec (tc := { s.tcb with user_deadline := s.tcb.user_deadline }) r
  obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec
    (idle_restart_spec s.tcb.congestion s.choice idle x)
  have idleLt : idle.val < far := by
    have nw : s.tcb.now.val = t.now := r.now
    have c0 : t.now < TcpSpec.horizon := clock
    have hz : TcpSpec.horizon = 4611686001247518720 := rfl
    rw [hz] at c0
    have c1 : s.tcb.now.val < 4611686001247518720 := by rw [nw]; exact c0
    rw [hidlev, f63]
    omega
  have hcong : cong c = (TcpSpec.restarted t a.choice).congestion := by
    rw [hcv, r.congestion, mid.frame.choice, hxv, idleRestart_capped _ _ _ _ idleLt, hidlev,
      r.now, r.lastSentAt]
    rfl
  let u := TcpSpec.restarted t a.choice
  have ru : TcbRel { s.tcb with congestion := c, user_deadline := s.tcb.user_deadline } u :=
    { r with congestion := hcong }
  have k : Keeps t u := by constructor <;> rfl
  have mu := mid_tcb mid ru k (fun base text sh => SendShape.keep k rfl base text sh)
  have iu : Inside a.choice n u := by
    obtain ⟨SS, Y, D, side⟩ := ins.2
    exact ⟨ins.1.keep ins.1.wf (TcpSpec.Kept.refl t) (TcpSpec.Tcb.Frame.refl t) ins.1.carried
      ins.1.segments ins.1.iss ins.1.sack, SS, Y, D, side.of_view rfl⟩
  have above : ∀ e ∈ u.held, u.rcvNext < e.1 := fun e he => (ins.1.wf.2.2.1.2.2.2.2.1 e he).1
  obtain ⟨i1, hi1, hi1v⟩ := payload_limit_spec W mu.body mu.frame.serves above
  obtain ⟨i, hi, hiv⟩ := usable_right_spec ru pos.sendWindow
  obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec (sub0_spec i s.tcb.snd_next)
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (min64_spec s.unsent i1)
  obtain ⟨count, hcount, hcountv⟩ := TableProofs.ok_of_spec (min64_spec room i2)
  have unsent : s.unsent.val = t.unsent.length := by
    obtain ⟨-, -, -, -, hu, -⟩ := b.send; exact hu
  have hcnt : count.val = TcpSpec.ownCount t a.choice := by
    have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
    unfold TcpSpec.ownCount
    rw [hcountv, hroomv, hi2v, unsent, hi1v]
    show min (i.val - s.tcb.snd_next.val) (min t.unsent.length (TcpSpec.payloadLimit u)) =
      min (u.sndUna + ((min u.sndWindow (u.congestion.cwnd + TcpSpec.limitedTransmit u.congestion)
        : Nat) : Int) - u.sndNext).toNat (min u.unsent.length (TcpSpec.payloadLimit u))
    have : (u.sndUna + ((min u.sndWindow (u.congestion.cwnd + TcpSpec.limitedTransmit
        u.congestion) : Nat) : Int) - u.sndNext).toNat = i.val - s.tcb.snd_next.val := by
      rw [← hiv]
      show ((i.val : Int) - t.sndNext).toNat = i.val - s.tcb.snd_next.val
      omega
    rw [this]; rfl
  obtain ⟨s1, hs1, m1⟩ := disp _ a n u [] count mu iu slack
    (by simpa using (TcpSpec.dispatch_effects u a.choice count.val).trans (by norm_num))
  rw [hcnt, List.nil_append] at m1
  obtain ⟨tt, htt, r1⟩ := override_clear_rel m1.body.tcb
  have k1 : Keeps (TcpSpec.dispatch u a.choice (TcpSpec.ownCount t a.choice)).1
      { (TcpSpec.dispatch u a.choice (TcpSpec.ownCount t a.choice)).1 with overrideAt := none } := by
    constructor <;> rfl
  have m2 := mid_tcb m1 r1 k1 (fun base text sh => SendShape.keep k1 rfl base text sh)
  exact ⟨idle, x, c, i, room, i1, i2, count, s1, tt, hidle, hx, hc, hi, hroom, hi1, hi2, hcount,
    hs1, htt, m2⟩

/-! ## The poll -/

/-- `poll` is `TcpSpec.poll`, the ten arms joined, from the contracts of
`timeout`, `zero_window_probe` and `dispatch`. -/
theorem poll_of (W : World B S)
    (tmo : TimeoutContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (zwp : ZeroWindowProbeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (disp : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    PollContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t mid ins slack
  have r := mid.body.tcb
  have clock := mid.body.clock
  have pos := ins.1.positions
  have rcvBound := pos.rcvHigh
  have scale := pos.scale
  have hc : choice s.choice = a.choice := mid.frame.choice
  have effects := TcpSpec.poll_effects t a.choice
  by_cases pending : t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true
  · exact poll_pending_mid W a.choice mid rcvBound pending
  by_cases app : TcpSpec.due t.now t.applicationDeadline = true
  · exact poll_application_mid W a.choice mid rcvBound pending app
  have application : TcpSpec.due t.now t.applicationDeadline = false := by simpa using app
  by_cases user : TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true
  · exact poll_user_mid W a.choice mid rcvBound pending application user
  by_cases timeWait : t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true
  · exact poll_time_wait_mid W a.choice mid rcvBound application user timeWait
  by_cases retransmit : TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · obtain ⟨s', hs, m⟩ := tmo s a n t [] mid ins pending application user timeWait retransmit
      (by simp only [List.length_nil, Nat.zero_add]; omega)
    refine ⟨s', ?_, by simpa only [List.nil_append] using m⟩
    poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit,
        failure_ready_body W s t mid.body, flight_spec r, bind_ok, application, user,
        retransmit, state, Bool.and_eq_true, decide_true, and_self,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, hs]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
  by_cases ack : TcpSpec.due t.now t.ackDue = true
  · exact poll_ack_mid W a.choice mid scale pending application user timeWait retransmit ack
  have ack' : TcpSpec.due t.now t.ackDue = false := by simpa using ack
  by_cases probe : TcpSpec.persisting t = true ∧ TcpSpec.due t.now t.probeAt = true
  · obtain ⟨s', hs, m⟩ := zwp s a n t [] mid ins slack probe.1
      (by
        have : (TcpSpec.zeroWindowProbe t).2.length = 1 := by
          unfold TcpSpec.zeroWindowProbe; split <;> rfl
        simp only [List.length_nil, Nat.zero_add, this]; omega)
    have spec : TcpSpec.poll t a.choice = TcpSpec.zeroWindowProbe t := by
      simp only [TcpSpec.poll, pending, application, user, timeWait, retransmit, ack', probe,
        and_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨s', ?_, by rw [spec]; simpa only [List.nil_append] using m⟩
    poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
        due_spec W s r clock _ r.probe, persisting_spec W s t mid.body,
        failure_ready_body W s t mid.body, flight_spec r, bind_ok, application, user, ack',
        probe, state, Bool.and_eq_true, decide_eq_true_eq, retransmit, and_self,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, hs]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
  by_cases override : TcpSpec.due t.now t.overrideAt = true
  · obtain ⟨idle, x, c, i, room, i1, i2, count, s1, tt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      m⟩ := override_arm W disp mid ins slack
    have spec : TcpSpec.poll t a.choice =
        ({ (TcpSpec.dispatch (TcpSpec.restarted t a.choice) a.choice
            (TcpSpec.ownCount t a.choice)).1 with overrideAt := none },
          (TcpSpec.dispatch (TcpSpec.restarted t a.choice) a.choice
            (TcpSpec.ownCount t a.choice)).2) := by
      simp only [TcpSpec.poll, pending, application, user, timeWait, retransmit, ack', probe,
        override, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine ⟨{ s1 with tcb := { s1.tcb with timers := tt } }, ?_, by rw [spec]; exact m⟩
    unfold rules.Tcp.poll
    split
    case h_1 hu =>
      rw [bind_pair_ok rfl, poll_self hu]
      have hD := user_due_spec r clock
      rw [hu, Option.any_none] at hD
      rw [hu] at h2 h4 h6 h9
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
        due_spec W s r clock _ r.probe, due_spec W s r clock _ r.override,
        persisting_spec W s t mid.body,
        failure_ready_body W s t mid.body, flight_spec r, bind_ok, application, ack',
        probe, override, state, Bool.and_eq_true, decide_eq_true_eq, retransmit,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
    case h_2 _ hu =>
      rw [bind_pair_ok rfl, poll_self rfl]
      have hD := user_due_spec r clock
      rw [hu, Option.any_some] at hD
      rw [hD]
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
        due_spec W s r clock _ r.probe, due_spec W s r clock _ r.override,
        persisting_spec W s t mid.body,
        failure_ready_body W s t mid.body, flight_spec r, bind_ok, application, user, ack',
        probe, override, state, Bool.and_eq_true, decide_eq_true_eq, retransmit,
        Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
  have override' : TcpSpec.due t.now t.overrideAt = false := by simpa using override
  by_cases keep : TcpSpec.keepAliveEligible t = true ∧ TcpSpec.due t.now t.keepAt = true
  · exact poll_keep_mid W a.choice mid scale rcvBound hc pending application user timeWait
      retransmit ack' probe override' keep
  · obtain ⟨he, -, m⟩ := poll_idle_mid W a.choice mid pending application user timeWait
      retransmit ack' probe override' keep
    exact ⟨s, he, m⟩

#print axioms override_arm
#print axioms poll_of

/-! ## The path probe (RFC 4821, RFC 8899) -/

/-- The engine's mark of the probe's entry: the entry that starts at the
old SND.NXT and carries text takes the probed MTU. -/
def probeMark (mtu next : U64) (e : send.Sent) : send.Sent :=
  if (e.start = next) && (e.len > 0#u64) then { e with probe_mtu := some mtu } else e

/-- The spec's mark (`stepCore`'s `.probePath`). -/
def specMark (mtu : Nat) (next : Int) (s : TcpSpec.Sent) : TcpSpec.Sent :=
  if next = s.start ∧ ¬s.data.isEmpty then { s with probeMtu := some mtu } else s

/-- Replacing the place after a prefix. -/
theorem set_after {α : Type} (P R : List α) (e m : α) :
    (P ++ e :: R).set P.length m = P ++ m :: R := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

/-- `probe_path`'s loop marks every entry from place `j` on. -/
theorem probe_path_loop_spec (mtu next : U64) :
    ∀ (R P : List send.Sent) (x : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (j : Usize),
      x.sent.head.val < SENT.val → x.sent.len.val ≤ SENT.val →
      x.sent.text.val = textCount (ringEntries x.sent) →
      ringEntries x.sent = P ++ R → j.val = P.length →
      ∃ q', rules.Tcp.probe_path_loop x mtu next j =
          ok (x.tcb, x.unsent, q', x.ranges, x.window, x.peer, x.ip, x.user, x.fx, x.fx_len,
            x.deferred, x.deferred_len, x.releasing, x.retained_syn, x.services, x.choice,
            x.batch_reserve, x.owed) ∧
        q'.head = x.sent.head ∧ q'.len = x.sent.len ∧ q'.text.val = textCount (ringEntries q') ∧
        ringEntries q' = P ++ R.map (probeMark mtu next) := by
  intro R
  induction R with
  | nil =>
    intro P x j hh hl ht he hj
    have len := ringEntries_length x.sent hl
    rw [he, List.append_nil] at len
    refine ⟨x.sent, ?_, rfl, rfl, ht, by rw [he]; simp⟩
    unfold rules.Tcp.probe_path_loop send.SentRing.impl.len
    have : ¬ j < x.sent.len := by
      intro h; have : j.val < x.sent.len.val := h; omega
    simp only [bind_ok, this, ↓reduceIte]
  | cons e R ih =>
    intro P x j hh hl ht he hj
    have len := ringEntries_length x.sent hl
    rw [he] at len
    simp only [List.length_append, List.length_cons] at len
    have hjl : j.val < x.sent.len.val := by omega
    have hlt : j < x.sent.len := hjl
    obtain ⟨e', hget, he'⟩ := get_spec x.sent hh hl j hjl
    have ee : e' = e := by
      rw [he, hj] at he'
      simp at he'
      exact he'.symm
    subst ee
    obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := j) (y := 1#usize) (usize_add_le _ _ SENT (by simp; omega)))
    have j1v : j1.val = (P ++ [e']).length := by
      rw [hj1v]; simp [hj]
    unfold rules.Tcp.probe_path_loop send.SentRing.impl.len
    simp only [bind_ok, hlt, ↓reduceIte, hget]
    by_cases hc : ((e'.start = next) && (e'.len > 0#u64)) = true
    · obtain ⟨q1, hset, hh1, hl1, hring, ht1⟩ := sent_set_ring x.sent hh hl ht j
        { e' with probe_mtu := some mtu }
      have pm : probeMark mtu next e' = { e' with probe_mtu := some mtu } := by
        unfold probeMark; rw [ite_eq_left hc]
      have hring' : ringEntries q1 = (P ++ [probeMark mtu next e']) ++ R := by
        rw [hring, he, hj, set_after, pm]
        simp
      obtain ⟨q', hq, hqh, hql, hqt, hqe⟩ := ih (P ++ [probeMark mtu next e']) { x with sent := q1 }
        j1 (by rw [hh1]; exact hh) (by rw [hl1]; exact hl) ht1 hring' (by rw [j1v]; simp)
      refine ⟨q', ?_, by rw [hqh, hh1], by rw [hql, hl1], hqt, by rw [hqe]; simp⟩
      simp only [hc, ↓reduceIte, hset, bind_ok, hj1]
      exact hq
    · have hc' : ((e'.start = next) && (e'.len > 0#u64)) = false := by simpa using hc
      have pm : probeMark mtu next e' = e' := by
        unfold probeMark; rw [ite_eq_right hc]
      have hring' : ringEntries x.sent = (P ++ [probeMark mtu next e']) ++ R := by
        rw [he, pm]; simp
      obtain ⟨q', hq, hqh, hql, hqt, hqe⟩ := ih (P ++ [probeMark mtu next e']) { x with sent := x.sent }
        j1 hh hl ht hring' (by rw [j1v]; simp)
      refine ⟨q', ?_, hqh, hql, hqt, by rw [hqe]; simp⟩
      simp only [hc', Bool.false_eq_true, ↓reduceIte, bind_ok, hj1]
      exact hq

/-- The two marks agree on related entries. -/
theorem mark_rel {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (h : SentRel base text e s) (mtu next : U64) (tn : Int) (hn : spos next tn) :
    SentRel base text (probeMark mtu next e) (specMark mtu.val tn s) := by
  have st : (e.start.val : Int) = s.start := h.start
  have nx : (next.val : Int) = tn := hn
  have iff : ((e.start = next) && (e.len > 0#u64)) = true ↔ (tn = s.start ∧ ¬s.data.isEmpty) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [← st, ← nx, h1], fun h0 => ?_⟩
      have : e.len.val = 0 := by rw [h.len, h0]; rfl
      have : (0#u64 : U64).val < e.len.val := h2
      simp_all
    · rintro ⟨h1, h2⟩
      have h1' : (e.start.val : Int) = next.val := by omega
      refine ⟨UScalar.eq_of_val_eq (by exact_mod_cast h1'), ?_⟩
      show (0#u64 : U64).val < e.len.val
      rw [h.len]
      cases hd : s.data with
      | nil => exact absurd hd h2
      | cons _ _ => simp
  unfold probeMark specMark
  by_cases hc : ((e.start = next) && (e.len > 0#u64)) = true
  · rw [ite_eq_left hc, ite_eq_left (iff.mp hc)]
    exact { h with probeMtu := by simp }
  · have hs : ¬ (tn = s.start ∧ ¬s.data.isEmpty) := fun h' => hc (iff.mpr h')
    rw [ite_eq_right hc, ite_eq_right hs]
    exact h

theorem probeMark_ts (mtu next : U64) (e : send.Sent) :
    (probeMark mtu next e).ts = e.ts ∧ sentEnd (probeMark mtu next e) = sentEnd e := by
  unfold probeMark; split <;> exact ⟨rfl, rfl⟩

theorem specMark_keeps (mtu : Nat) (next : Int) (s : TcpSpec.Sent) :
    (specMark mtu next s).start = s.start ∧ (specMark mtu next s).syn = s.syn ∧
      (specMark mtu next s).fin = s.fin ∧ (specMark mtu next s).data = s.data := by
  unfold specMark; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Marking keeps the packed text. -/
theorem packed_mark (mtu : Nat) (next : Int) :
    ∀ (b : Int) (l : List TcpSpec.Sent), Packed b l → Packed b (l.map (specMark mtu next)) := by
  intro b l
  induction l generalizing b with
  | nil => intro _; trivial
  | cons s rest ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := specMark_keeps mtu next s
    refine ⟨by rw [k1, k2]; exact h1, fun hr => by rw [k3]; exact h2 (by simpa using hr), ?_⟩
    rw [k4]; exact ih _ h3

theorem flatMap_mark (mtu : Nat) (next : Int) (l : List TcpSpec.Sent) :
    (l.map (specMark mtu next)).flatMap (·.data) = l.flatMap (·.data) := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons, List.flatMap_cons, ih, (specMark_keeps mtu next s).2.2.2]

/-- The queue view after the marks. -/
theorem view_mark {q q' : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (view : SentView q base text out live) (mtu next : U64) (tn : Int) (hn : spos next tn)
    (hh : q'.head = q.head) (hl : q'.len = q.len) (ht : q'.text.val = textCount (ringEntries q'))
    (he : ringEntries q' = (ringEntries q).map (probeMark mtu next)) :
    SentView q' base text (out.map (specMark mtu.val tn)) live := by
  have rel : List.Forall₂ (SentRel base text) ((ringEntries q).map (probeMark mtu next))
      (out.map (specMark mtu.val tn)) := by
    have gen : ∀ (l1 : List send.Sent) (l2 : List TcpSpec.Sent),
        List.Forall₂ (SentRel base text) l1 l2 →
        List.Forall₂ (SentRel base text) (l1.map (probeMark mtu next))
          (l2.map (specMark mtu.val tn)) := by
      intro l1 l2 h
      induction h with
      | nil => exact List.Forall₂.nil
      | cons hxy _ ih => exact List.Forall₂.cons (mark_rel hxy mtu next tn hn) ih
    exact gen _ _ view.entries
  refine
    { head := by rw [hh]; exact view.head
      len := by rw [hl]; exact view.len
      entries := by rw [he]; exact rel
      texts := ht
      stamps := ?_
      keyed := view.keyed }
  intro h
  rw [view.stamps h, he]
  constructor
  · rintro ⟨x, hx, v, sent, hts, rfl⟩
    refine ⟨probeMark mtu next x, List.mem_map_of_mem hx, v, sent, ?_, ?_⟩
    · rw [(probeMark_ts mtu next x).1]; exact hts
    · rw [(probeMark_ts mtu next x).2]
  · rintro ⟨y, hy, v, sent, hts, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    refine ⟨x, hx, v, sent, ?_, ?_⟩
    · rw [← (probeMark_ts mtu next x).1]; exact hts
    · rw [(probeMark_ts mtu next x).2]

/-- `probe_path` is `stepCore`'s `.probePath`, from `dispatch`'s contract. -/
theorem probe_path_of (W : World B S)
    (disp : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ProbePathContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t mtu mid ins slack small
  have r := mid.body.tcb
  have valid : rules.Tcp.mtu_valid W.asRef W.asMut W.clone W.services s mtu =
      ok (decide ((if t.ipv6 then 1280 else 68) ≤ mtu.val ∧
        mtu.val ≤ (if t.ipv6 then 65575 else 65535))) := by
    unfold rules.Tcp.mtu_valid
    rw [r.ipv6]
    cases t.ipv6 <;> congr 1
  by_cases hv : (if t.ipv6 then 1280 else 68) ≤ mtu.val ∧
      mtu.val ≤ (if t.ipv6 then 65575 else 65535)
  swap
  · obtain ⟨s', hs, -, hm⟩ := fail_mid W mid .Invalid (by simp)
    refine ⟨s', ?_, ?_⟩
    · unfold rules.Tcp.probe_path
      simp only [valid, hv, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact hs
    · simpa [TcpSpec.stepCore, hv, error] using hm
  -- Install the candidate MTU, send as much as one segment allows, mark it.
  obtain ⟨s1, hs1, m1⟩ := update_path_mid W mid mtu
  let P := TcpSpec.updatePath t mtu.val
  have iP : Inside a.choice n P := by
    obtain ⟨SS, Y, D, side⟩ := ins.2
    exact ⟨TcpSpec.updatePath_inner mtu.val ins.1, SS, Y, D, side.of_view rfl⟩
  have aboveP : ∀ e ∈ P.held, P.rcvNext < e.1 := fun e he => (ins.1.wf.2.2.1.2.2.2.2.1 e he).1
  obtain ⟨lim, hlim, hlimv⟩ := payload_limit_spec W m1.body m1.frame.serves aboveP
  obtain ⟨s2, hs2, m2⟩ := disp s1 a n P [] lim m1 iP slack
    (by simpa using (TcpSpec.dispatch_effects P a.choice lim.val).trans (by norm_num))
  rw [hlimv, List.nil_append] at m2
  let D := TcpSpec.dispatch P a.choice (TcpSpec.payloadLimit P)
  have b2 := m2.body
  have r2 := b2.tcb
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b2.send
  obtain ⟨q', hloop, hqh, hql, hqt, hqe⟩ := probe_path_loop_spec mtu s.tcb.snd_next
    (ringEntries s2.sent) [] s2 0#usize sv.head sv.len sv.texts (by simp) rfl
  rw [List.nil_append] at hqe
  obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
    (min64_spec s.tcb.congestion.cwnd s2.tcb.congestion.cwnd)
  have sv' := view_mark sv mtu s.tcb.snd_next t.sndNext r.sndNext hqh hql hqt hqe
  let V : TcpSpec.Tcb :=
    { D.1 with
      pathMtu := t.pathMtu, outstanding := D.1.outstanding.map (specMark mtu.val t.sndNext),
      congestion := { D.1.congestion with
        mss := t.congestion.mss, cwnd := min t.congestion.cwnd D.1.congestion.cwnd } }
  have hspec : TcpSpec.stepCore t a.choice (.probePath mtu.val) = (V, D.2, false) := by
    simp only [TcpSpec.stepCore, ite_eq_left hv]
    rfl
  have hcong : cong { s2.tcb.congestion with cwnd := i5, mss := s.tcb.congestion.mss } =
      V.congestion := by
    have c2 := r2.congestion
    have c0 := r.congestion
    show ({ cong s2.tcb.congestion with cwnd := i5.val, mss := s.tcb.congestion.mss.val } :
      TcpSpec.Congestion) = _
    have hw : i5.val = min t.congestion.cwnd D.1.congestion.cwnd := by
      rw [hi5v, ← c0, ← c2]; rfl
    have hm : s.tcb.congestion.mss.val = t.congestion.mss := by rw [← c0]; rfl
    rw [hw, hm, c2]
  have rV : TcbRel { s2.tcb with
      congestion := { s2.tcb.congestion with cwnd := i5, mss := s.tcb.congestion.mss },
      path_mtu := s.tcb.path_mtu } V :=
    { r2 with congestion := hcong, pathMtu := r.pathMtu }
  have htext' : text = V.outstanding.flatMap (·.data) ++ V.unsent := by
    show text = (D.1.outstanding.map (specMark mtu.val t.sndNext)).flatMap (·.data) ++ D.1.unsent
    rw [flatMap_mark]; exact htext
  have shape' : SendShape base text V :=
    { cursor := shape.cursor
      packed := packed_mark mtu.val t.sndNext base _ shape.packed
      fin := shape.fin
      quiet := shape.quiet }
  have w0 := b2.window
  have bd := b2.board
  have ob := m2.outlets
  have f := m2.frame
  have mV : Mid W { s2 with
      tcb := { s2.tcb with
        congestion := { s2.tcb.congestion with cwnd := i5, mss := s.tcb.congestion.mss },
        path_mtu := s.tcb.path_mtu },
      sent := q' } a V [] D.2 :=
    { body :=
        { tcb := rV
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, sv', hu, hu2, htext', shape'⟩
          gather := b2.gather
          board := ⟨bd.words, bd.span, bd.una, bd.marked, bd.clear, bd.count⟩
          deferredLen := b2.deferredLen
          deferredFull := b2.deferredFull
          deferred := b2.deferred
          retained := b2.retained
          retainedExact := b2.retainedExact
          options := b2.options
          sentCapacity := b2.sentCapacity
          clock := b2.clock
          recvFits := b2.recvFits
          sackFits := b2.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := m2.staged
      releasing := m2.releasing
      released := m2.released
      owed := m2.owed }
  refine ⟨{ s2 with
      tcb := { s2.tcb with
        congestion := { s2.tcb.congestion with cwnd := i5, mss := s.tcb.congestion.mss },
        path_mtu := s.tcb.path_mtu },
      sent := q' }, ?_, by rw [hspec]; exact mV⟩
  unfold rules.Tcp.probe_path
  simp only [valid, hv, and_self, decide_true, ↓reduceIte, hs1, hlim, hs2, hloop, bind_ok]
  change (do
    let i5 ← control.min64 s.tcb.congestion.cwnd s2.tcb.congestion.cwnd
    ok ({ tcb := { s2.tcb with
            congestion := { s2.tcb.congestion with cwnd := i5, mss := s.tcb.congestion.mss },
            path_mtu := s.tcb.path_mtu },
          unsent := s2.unsent, sent := q', ranges := s2.ranges, window := s2.window,
          peer := s2.peer, ip := s2.ip, user := s2.user, fx := s2.fx, fx_len := s2.fx_len,
          deferred := s2.deferred, deferred_len := s2.deferred_len, releasing := s2.releasing,
          retained_syn := s2.retained_syn, services := s2.services, choice := s2.choice,
          batch_reserve := s2.batch_reserve, owed := s2.owed } :
        Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)) = _
  rw [hi5, bind_tc_ok]

#print axioms probe_path_loop_spec
#print axioms probe_path_of

end TcpEngineRefines
