import TcpEngineRefines.RelWitness
import TcpEngineRefines.Batch
import TcpEngineRefines.Send.Ranges

/-! # A reception batch with a deferred segment

Fable's round-17 finding 1: the only inhabited `Rel` (`established_rel`) has
no deferred segment, so `hold_release_mid` and `finish_batch_core` had only
been shown to run with an empty release. `batch_rel` builds a `Rel` in the
middle of a reception batch (RFC 9293 section 3.10.7.4, RFC 1122 section
4.2.3.2): the established connection of `RelWitness.lean` at time 10, with
the batch open and one deferred segment in slot 0. The segment is a
retransmission of wire range `[100, 104)` (ACK and PSH) made at time 10 by an earlier
arrival of the batch, when RCV.NXT was 0 and the window 64; a later arrival
of the batch then took two octets. So the queue entry was first
sent at 5, last sent at 10, and has two transmissions; its timestamp record
is still the first transmission's `(77, 5, 4294967400)`, since the retransmission
has not been decorated yet. The deferred segment is raw: it has no option,
as the core builds it (`decorate` adds the timestamp when it is queued).

Fable's round-18 findings:
- 1: the release must rewrite something. The stored segment carries the
  stale acknowledgment 0 and window 64; the conclusion pins the released
  segment, on the spec side (`releasedBy`) and on the engine side (the
  released slots `taken s'.deferred s'.releasing`), to acknowledgment 2
  (RCV.NXT) and window 62 (the advertised window).
- 2: the state meets the part of the machine's `Inv` that holds between two
  inputs of one step: `Wf`, `Fits`, `Sized engineReserve`, `Allowed`,
  `EStamp`, `ValidConfig`, and the settings of the start for
  `Witness.config`. `Inv` itself asks for no open batch, so it cannot hold
  here.

The state is still built by hand; it shows the premises of the two
theorems hold with a segment present, not that a run reaches it. The
reached form (an `Inv` state, one `TakeBelow` arrival with `more` set that
defers a segment, then `finish_batch`) comes with the arrival core (step 8
of HANDOFF.md).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

namespace BatchWitness

open Witness

/-- Four octets of text, 9 each: the buffer the segment's range covers. -/
def text4 : Slice U8 := Array.to_slice (Array.make 4#usize (List.replicate 4 9#u8))

/-- No option: the segment as the core builds it, before `decorate`. -/
def opts : types.Options :=
  { mss := none, window_scale := none, timestamps := none, sack_permitted := false,
    sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, sack_len := 0#u8 }

/-- The deferred segment: the retransmission of wire range `[100, 104)` with ACK and PSH
(flags 0x18), acknowledgment 0 and window 64, as they were when it was
deferred. -/
def seg : types.Segment (Slice U8) :=
  { seq := 100#u32, ack := 0#u32, flags := 24#u8, window := 64#u16, urgent := 0#u16,
    options := opts, payload := { range := some { bytes := text4, start := 0#usize, «end» := 4#usize } } }

/-- The deferred array: the segment in slot 0. -/
def deferred1 : Array (Option (types.Segment (Slice U8))) 32#usize :=
  Array.make 32#usize (some seg :: List.replicate 31 none)

/-- The queue entry `[4294967396, 4294967400)`: first sent at 5 with timestamp 77,
retransmitted at 10. -/
def entryB : send.Sent :=
  { entry with sent_at := 10#u64, transmissions := 2#u64 }

def ringB : send.SentRing 1#usize :=
  { entries := Array.repeat 1#usize entryB, head := 0#usize, len := 1#usize, text := 1#usize }

/-- The spec's queue entry. -/
def sentSpecB : TcpSpec.Sent :=
  { sentSpec with sentAt := 10, transmissions := 2 }

/-- The witness TCB with a reception batch open and the retransmission
made at 10. -/
def tcbB (tab : timers.TimerTable 8#usize 8#usize) : control.Tcb :=
  { tcb tab with batch_pending := true, last_sent_at := 10#u64 }

def engineB (tab : timers.TimerTable 8#usize 8#usize) (w : receive.Window 64#usize 1#usize)
    (ip : queue.Queue (types.IpOutput (Slice U8)) 32#usize)
    (user : queue.Queue (types.Notice (Slice U8)) 32#usize) : Engine :=
  let e := engine tab w ip user
  { e with tcb := tcbB tab, sent := ringB, deferred := deferred1, deferred_len := 1#usize }

def baseB {B S : Type} (W : World B S) (w : receive.Window 64#usize 1#usize) : TcpSpec.Tcb :=
  { base W w with outstanding := [sentSpecB], deferredSegments := [segment id seg] }

def shellB {B S : Type} (W : World B S) (tab : timers.TimerTable 8#usize 8#usize)
    (w : receive.Window 64#usize 1#usize) : TcpSpec.Shell :=
  { engine := { pair := W.pair, tcb := tcbOf (baseB W w) (tcbB tab), ipCapacity := 32,
                userCapacity := 32, batchReserve := 0 },
    choice := choice choice0 }

/-- The released segment: acknowledgment 2, window 62. -/
def segOut : types.Segment (Slice U8) :=
  { seg with ack := 2#u32, window := 62#u16 }

theorem ringEntriesB : ringEntries ringB = [entryB] :=
  rfl

theorem sent_viewB (live : List (UInt32 × TcpSpec.Tick × Int))
    (hl : live = [(seq 77#u32, 5, 4294967400)]) :
    SentView ringB 4294967396 (gatherText ranges8) [sentSpecB] live where
  head := by decide
  len := by decide
  entries := by
    rw [ringEntriesB]
    refine List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      List.Forall₂.nil
    · rw [gatherText8]; decide
    · decide
  texts := by rw [ringEntriesB]; decide
  stamps := by
    intro h
    subst hl
    rw [ringEntriesB]
    simp only [List.mem_singleton, exists_eq_left, entryB, entry, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨77#u32, 5#u64, ⟨rfl, rfl⟩, by decide⟩
    · rintro ⟨v, sent, ⟨rfl, rfl⟩, rfl⟩; decide
  keyed := by subst hl; simp

/-- E10 and the send-side invariant at the batch state: as for the
established witness, with the retransmitted entry and the deferred raw
segment (at most nine octets, no option). -/
theorem batch_estamp {B S : Type} (W : World B S) (tab : timers.TimerTable 8#usize 8#usize)
    (w : receive.Window 64#usize 1#usize) : TcpSpec.EStamp (shellB W tab w).engine := by
  refine ⟨⟨?_, fun old h => by cases h⟩, (shellB W tab w).engine.tcb.sendCapacity, 0, ?_,
    fun old h => by cases h⟩
  · refine ⟨?_, Or.inl ?_, ?_, ?_⟩ <;>
      simp [TcpSpec.Stamps.kv, TcpSpec.Stamps.Keyed, TcpSpec.Stamps.High, TcpSpec.Stamps.Ends,
        shellB, tcbOf, baseB, base, tcbB, tcb, sentSpecB, sentSpec, TcpSpec.Sent.length, state]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [TcpSpec.SendReach.view, TcpSpec.SendReach.Chain, TcpSpec.SendReach.dataCells,
        TcpSpec.SendReach.synCount, TcpSpec.SendReach.finCount, TcpSpec.holdsSequence,
        TcpSpec.SendReach.PlainSeg, shellB, tcbOf, baseB, base, tcbB, tcb, sentSpecB, sentSpec,
        TcpSpec.Sent.length, state, segment, seg, opts, payload, payloadOctets, text4, octets, options,
        Array.to_slice, Array.make]

end BatchWitness

open Witness BatchWitness

/-- Fable's round-17 finding 1, with round 18's two findings: `Rel` holds in
the middle of a reception batch with one deferred segment whose
acknowledgment and window are stale, and the state meets every part of the
machine's invariant that holds between two inputs of one step. From it the
translated `finish_batch` releases that segment as the spec's `finishBatch`
does: the engine's `releasing` becomes 1, and the released segment, on both
sides, carries RCV.NXT (2) and the advertised window (62) in place of the
stored 0 and 64. After the event the spec TCB has no batch and no deferred
segment. -/
theorem batch_rel (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ (s : Witness.Engine) (a : TcpSpec.Shell),
      Rel (plainWorld src pair) s a ∧ a.engine.tcb.batchPending = true ∧
      a.engine.tcb.deferredSegments = [segment id seg] ∧ s.deferred_len.val = 1 ∧
      taken s.deferred s.deferred_len = [seg] ∧ seg.ack ≠ 2#u32 ∧ seg.window ≠ 62#u16 ∧
      a.engine.Wf ∧ a.engine.Fits ∧ a.engine.Sized TcpSpec.engineReserve ∧
      TcpSpec.Allowed a.engine.tcb a.choice ∧ TcpSpec.EStamp a.engine ∧
      TcpSpec.ValidConfig a.engine.tcb ∧
      SameSettings a.engine.tcb
        (startOf (plainWorld src pair) 32#usize 32#usize 1#usize Witness.config).engine.tcb ∧
      ∃ s', rules.TcpConnection.finish_batch (plainWorld src pair).asRef (plainWorld src pair).asMut
          (plainWorld src pair).clone (plainWorld src pair).services s = ok s' ∧
        Mid (plainWorld src pair) s' a (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1
          (TcpSpec.releasedBy a.engine.tcb a.choice .finishBatch) [] ∧
        s'.releasing.val = 1 ∧
        TcpSpec.releasedBy a.engine.tcb a.choice .finishBatch =
          [.segment { segment id seg with
            header := { (segment id seg).header with ack := 2, window := 62 } }] ∧
        taken s'.deferred s'.releasing = [segOut] ∧
        (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1.batchPending = false ∧
        (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1.deferredSegments = [] := by
  obtain ⟨tab, -, len0, slots⟩ := TimersProofs.new_spec 8#usize 8#usize
  have table := (TimersProofs.inv_of_empty len0 slots).1
  have rows : ∀ r, TimersProofs.specDeadline tab r = none := by
    intro r
    unfold TimersProofs.specDeadline
    rw [len0]
    simp
  obtain ⟨w0, wr, w1, w2, w3, t, -, -, -, -, -, -, -, -, -, ready3, -, sh3, re3, start3, held3⟩ :=
    retain_retain_drain
  obtain ⟨ipq, -, hip⟩ := QueueProofs.new_spec (types.IpOutput (Slice U8)) 32#usize
  obtain ⟨userq, -, huser⟩ := QueueProofs.new_spec (types.Notice (Slice U8)) 32#usize
  let W := plainWorld src pair
  have ok : TcbOk (tcbB tab) :=
    { userDeadline := fun x h => by cases h
      ecnBlocked := fun x h => by cases h
      quietUntil := fun x h => by cases h
      rows := fun r x h => by
        unfold row at h
        rw [show (tcbB tab).timers = tab from rfl, rows r] at h
        cases h
      probeInterval := by simp [tcbB, tcb, far]
      table := table
      rtt := by
        refine ⟨?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
        · simp [RttProofs.config, tcbB, tcb, RttSpec.Tcp.Config.Valid]
        · simp [RttProofs.tcp, tcbB, tcb, RttSpec.FiniteTcp.State.Bounded, RttSpec.clockLimit]
        · simp [rttOf, tcbB, tcb, RttSpec.clockLimit]
        · simp [rttOf, tcbB, tcb]
        · rfl
      rttInitial := rfl
      sackHistoryLen := by simp [tcbB, tcb]
      tsClockRange := by simp [tcbB, tcb]
      sendFraction := by simp [tcbB, tcb]
      receiveFraction := by simp [tcbB, tcb] }
  have live : liveStamps (shellB W tab w3).engine.tcb = [(seq 77#u32, 5, 4294967400)] := by
    simp [liveStamps, shellB, tcbOf, baseB, base, tcbB, tcb]
  have hview : W.view = id := rfl
  have rel : Rel W (engineB tab w3 ipq userq) (shellB W tab w3) :=
    { body :=
        { tcb := tcbRel_tcbOf _ ok
          window := by
            refine ⟨sh3, re3, ?_, rfl, List.Perm.refl _⟩
            show nextPos w3 + (if false = true then 1 else 0) = rposOf 4294967298#u64
            simp only [nextPos, rposOf, start3, ready3, Bool.false_eq_true, ↓reduceIte, add_zero]
            rfl
          send := ⟨4294967396, gatherText ranges8, ranges8_view W, sent_viewB _ live, rfl,
            by rw [gatherText8]; rfl, by rw [gatherText8]; rfl,
            ⟨fun _ => by rw [gatherText8]; rfl,
              by simp [Packed, shellB, tcbOf, baseB, base, sentSpecB, sentSpec],
              by simp [shellB, tcbOf, tcbB, tcb],
              by simp [shellB, tcbOf, tcbB, tcb, state, TcpSpec.holdsSequence]⟩⟩
          gather := by show (alloc.vec.Vec.val ring8).length = (8#u64 : U64).val; decide
          board := board_view _ rfl rfl rfl
          deferredLen := by show (1#usize : Usize).val ≤ (32#usize : Usize).val; decide
          deferredFull := by
            intro _ o ho
            simp [engineB, engine, deferred1] at ho
            rw [ho]; rfl
          deferred := by
            show [segment id seg] = _
            simp [engineB, engine, deferred1, taken, hview]
          deferredExact := by
            intro p hp
            simp only [engineB, engine, deferred1, taken] at hp
            have hp' : p = seg := by simpa using hp
            subst p
            have hf : Formed W.view (payloadOctets seg.payload) := by
              show (0#usize : Usize).val ≤ (4#usize : Usize).val ∧
                (4#usize : Usize).val ≤ (W.view text4).val.length
              rw [hview]
              simp [text4, Array.to_slice, Array.make]
            exact ⟨formed_length W.view _ hf, rfl, rfl⟩
          retained := rfl
          retainedExact := fun _ h => by cases h
          retainedFormed := fun _ h => by cases h
          options := rfl
          sentCapacity := rfl
          recvFits := by simp [shellB, tcbOf, tcbB, tcb]
          sackFits := by simp [shellB, tcbOf, tcbB, tcb]
          clock := by simp [shellB, tcbOf, tcbB, tcb, TcpSpec.horizon] }
      outlets := ⟨⟨[], hip, rfl⟩, ⟨[], huser, rfl⟩⟩
      frame := ⟨rfl, rfl, rfl, rfl, rfl, trivial, by decide, by decide⟩
      idle := ⟨rfl, rfl⟩
      owed := rfl
      stale := by
        intro h hh le
        simp only [shellB, tcbOf, baseB, base, List.mem_singleton] at hh
        subst hh
        simp [shellB, tcbOf, tcbB, tcb] at le
      positions := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [shellB, tcbOf, baseB, base, tcbB, tcb, rposOf, TcpSpec.honoredWindow,
            TcpSpec.largestWindow]
      cached := ⟨by
        show false = true ↔ _
        simp [TcpSpec.Engine.Spent, shellB, tcbOf, baseB, base, tcbB, tcb, cong, cong0, sentSpecB,
          sentSpec, rposOf, TcpSpec.horizon]⟩ }
  -- The part of `Inv` that holds between two inputs.
  have keys : (heldList w3).map Prod.fst = [4, 5] := by
    simp only [heldList, start3, ready3, held3]
    show (heldFrom 64 [48#u64] w3.bytes.val 4294967298 62).map Prod.fst = _
    rw [heldFrom_fst]
    exact held_keys
  have readyLen : (readyList w3).length = 2 := by simp [readyList, ready3]
  let start := startOf W 32#usize 32#usize 1#usize Witness.config
  have acc := config_accepts src pair
  have same : SameSettings (shellB W tab w3).engine.tcb start.engine.tcb :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have rttEq : (shellB W tab w3).engine.tcb.rtt = start.engine.tcb.rtt := by
    simp [shellB, tcbOf, rttOf, tcbB, tcb, start, startOf, TcpSpec.initial, specConfig,
      Witness.config, defaultConfig]
  have valid : TcpSpec.ValidConfig (shellB W tab w3).engine.tcb := same.validConfig rttEq acc.1
  have tcbEq : (shellB W tab w3).engine.tcb = tcbOf (baseB W w3) (tcbB tab) := rfl
  have fits : (shellB W tab w3).engine.Fits := by
    simp [TcpSpec.Engine.Fits, shellB, tcbOf, baseB, base, tcbB, tcb]
  have sized : (shellB W tab w3).engine.Sized TcpSpec.engineReserve := by
    simp [TcpSpec.Engine.Sized, TcpSpec.engineReserve, shellB]
  have allowed : TcpSpec.Allowed (shellB W tab w3).engine.tcb (shellB W tab w3).choice := by
    intro d h
    simp [shellB, choice, choice0] at h
  have wf : (shellB W tab w3).engine.Wf := by
    refine ⟨?_, fun old h => by cases h⟩
    rw [tcbEq]
    refine ⟨⟨(by simp [tcbOf, baseB, base]), (by simp [tcbOf, baseB, base])⟩,
      ⟨(by simp [tcbOf, tcbB, tcb]), ?seq, (fun _ => by simp [tcbOf, tcbB, tcb])⟩,
      ⟨(by simp [tcbOf, tcbB, tcb]), ?honored, ?fitsW, ?held⟩,
      (fun h => by simp [tcbOf, tcbB, tcb, state, TcpSpec.beforeEstablished] at h),
      (fun h => by simp [tcbOf, tcbB, tcb, state] at h)⟩
    case seq =>
      intro e he
      simp only [tcbOf, baseB, List.mem_singleton] at he
      subst he
      simp [tcbOf, tcbB, tcb, sentSpecB, sentSpec, TcpSpec.Sent.length]
    case honored =>
      simp [TcpSpec.honoredWindow, tcbOf, tcbB, tcb, rposOf, TcpSpec.largestWindow]
    case fitsW =>
      simp only [TcpSpec.Tcb.WindowFits, TcpSpec.honoredWindow, tcbOf, baseB, base, tcbB, tcb,
        rposOf]
      rw [readyLen]
      simp
    case held =>
      refine ⟨?_, (fun e he => ?_), (fun f h => by simp [tcbOf, tcbB, tcb] at h)⟩
      · show ((heldList w3).map Prod.fst).Nodup
        rw [keys]
        decide
      · have hk : e.1 ∈ (heldList w3).map Prod.fst := List.mem_map_of_mem he
        rw [keys] at hk
        simp only [TcpSpec.honoredWindow, tcbOf, baseB, base, tcbB, tcb, rposOf]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h | h <;> rw [h] <;> simp
  -- The release.
  obtain ⟨mid, quiet⟩ := rel.mid
  obtain ⟨s', hrun, m, -, -, ack, sw, w, hack, -, hw, htaken⟩ :=
    finish_batch_core W (shellB W tab w3).choice mid quiet (by simp [shellB, tcbOf, tcbB, tcb])
  have ack2 : ack = 2#u32 := by
    rw [← seq_eq]
    rw [hack]
    simp [shellB, tcbOf, tcbB, tcb, rposOf, TcpSpec.wireSeq, seq, TcpSpec.modulus,
      SerialArithmetic.modulus, SerialArithmetic.tcpBits]
  have w62 : w.val = 62 := by
    rw [hw]
    simp [TcpSpec.advertised, shellB, tcbOf, tcbB, tcb]
  have took : taken (engineB tab w3 ipq userq).deferred (engineB tab w3 ipq userq).deferred_len =
      [seg] := by
    simp [engineB, engine, deferred1, taken]
  have out : taken s'.deferred s'.releasing = [segOut] := by
    rw [htaken, took]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have c62 : (UScalar.cast .U16 w : U16) = 62#u16 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      rw [w62]
      rfl
    have nosyn : seg.flags.val.testBit 1 = false := by decide
    simp only [relabel, nosyn, Bool.false_eq_true, ↓reduceIte, c62, ack2, segOut]
  have relEq : TcpSpec.releasedBy (shellB W tab w3).engine.tcb (shellB W tab w3).choice
      .finishBatch = [.segment { segment id seg with
        header := { (segment id seg).header with ack := 2, window := 62 } }] := by
    simp [TcpSpec.releasedBy, TcpSpec.released, shellB, tcbOf, baseB, tcbB, tcb, rposOf,
      TcpSpec.wireSeq, TcpSpec.advertised, TcpSpec.modulus, segment, seg, flags,
      TcpSpec.Segment.syn]
    decide
  have hlen : (TcpSpec.releasedBy (shellB W tab w3).engine.tcb (shellB W tab w3).choice
      .finishBatch).length = 1 := by
    rw [relEq]; rfl
  have hrel := m.released
  have taken1 : (taken s'.deferred s'.releasing).length = 1 := by
    have h := congrArg List.length hrel
    rw [releasedFx, List.length_map, hlen] at h
    exact h.symm
  have hreleasing : s'.releasing.val = 1 := by
    rcases m.releasing with h0 | hd
    · rw [taken_zero_len _ h0] at taken1
      cases taken1
    · obtain ⟨hd, full⟩ := hd
      have le := m.body.deferredLen
      have e : (taken s'.deferred s'.deferred_len).length = s'.deferred_len.val :=
        taken_length _ _ le full
      have hdl : s'.deferred_len = s'.releasing := by
        apply UScalar.eq_of_val_eq; exact hd.symm
      rw [← hdl, e] at taken1
      rw [hd]; exact taken1
  refine ⟨engineB tab w3 ipq userq, shellB W tab w3, rel, rfl, rfl, rfl, took, by decide,
    by decide, wf, fits, sized, allowed, batch_estamp W tab w3, valid, same, s', hrun, m,
    hreleasing, relEq, out, ?_, ?_⟩
  · simp [TcpSpec.stepCore, TcpSpec.holdAcks_false]
  · simp [TcpSpec.stepCore, TcpSpec.holdAcks_false]

#print axioms batch_rel

end TcpEngineRefines
