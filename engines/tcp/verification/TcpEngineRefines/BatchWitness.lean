import TcpEngineRefines.RelWitness
import TcpEngineRefines.Batch

/-! # A reception batch with a deferred segment

Fable's round-17 finding 1: the only inhabited `Rel` (`established_rel`) has
no deferred segment, so `hold_release_mid` and `finish_batch_core` had only
been shown to run with an empty release. `batch_rel` builds a `Rel` in the
middle of a reception batch (RFC 9293 section 3.10.7.4, RFC 1122 section
4.2.3.2): the established witness of `RelWitness.lean` with the batch open
and one deferred data segment (`[100, 104)`, ACK and PSH, a timestamp
option), on the spec side `batchPending` and that segment in
`deferredSegments`. From it (`Rel.mid`), the translated `finish_batch`
releases the segment: `releasing = 1`, the spec's `releasedBy` has one
element, and the TCB after the event has no batch and no deferred segment.

The state is built by hand, like `established_rel`'s; it shows the premises
of the two theorems hold with a segment present, not that a run reaches it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

namespace BatchWitness

open Witness

/-- Four octets of text, 9 each. -/
def text4 : byte_stream.octets.Short :=
  { len := 4#usize
    octets := Array.make 64#usize (List.replicate 4 9#u8 ++ List.replicate 60 0#u8) }

/-- No text. -/
def empty : byte_stream.octets.Short :=
  { len := 0#usize, octets := Array.repeat 64#usize 0#u8 }

/-- A timestamp option (RFC 7323 section 3), no other option. -/
def opts : types.Options :=
  { mss := none, window_scale := none, timestamps := some { value := 77#u32, echo := 55#u32 },
    sack_permitted := false, sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
    sack_len := 0#u8 }

/-- The deferred segment: `[100, 104)` with ACK and PSH (flags 0x18). -/
def seg : types.Segment (Slice U8) :=
  { seq := 100#u32, ack := 2#u32, flags := 24#u8, window := 62#u16, urgent := 0#u16,
    options := opts, payload := { first := .Short text4, second := .Short empty } }

/-- The deferred array: the segment in slot 0. -/
def deferred1 : Array (Option (types.Segment (Slice U8))) 32#usize :=
  Array.make 32#usize (some seg :: List.replicate 31 none)

/-- The witness TCB with a reception batch open. -/
def tcbB (tab : timers.TimerTable 8#usize 8#usize) : control.Tcb :=
  { tcb tab with batch_pending := true }

def engineB (tab : timers.TimerTable 8#usize 8#usize) (w : receive.Window 64#usize 1#usize)
    (ip : queue.Queue (types.IpOutput (Slice U8)) 32#usize)
    (user : queue.Queue (types.Notice (Slice U8)) 32#usize) : Engine :=
  { engine tab w ip user with tcb := tcbB tab, deferred := deferred1, deferred_len := 1#usize }

def baseB {B S : Type} (W : World B S) (w : receive.Window 64#usize 1#usize) : TcpSpec.Tcb :=
  { base W w with deferredSegments := [segment id seg] }

def shellB {B S : Type} (W : World B S) (tab : timers.TimerTable 8#usize 8#usize)
    (w : receive.Window 64#usize 1#usize) : TcpSpec.Shell :=
  { engine := { pair := W.pair, tcb := tcbOf (baseB W w) (tcbB tab), ipCapacity := 32,
                userCapacity := 32, batchReserve := 0 },
    choice := choice choice0 }

end BatchWitness

open Witness BatchWitness

/-- Fable's round-17 finding 1: `Rel` holds with a reception batch open and
one deferred segment, and from it the translated `finish_batch` releases
that segment as the spec's `finishBatch` does. The engine's `releasing`
becomes 1, the spec's released segments (`releasedBy`) are one, and after
the event the spec TCB has no batch and no deferred segment. -/
theorem batch_rel (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ (s : Witness.Engine) (a : TcpSpec.Shell),
      Rel (plainWorld src pair) s a ∧ a.engine.tcb.batchPending = true ∧
      a.engine.tcb.deferredSegments.length = 1 ∧ s.deferred_len.val = 1 ∧
      ∃ s', rules.Tcp.finish_batch (plainWorld src pair).asRef (plainWorld src pair).asMut
          (plainWorld src pair).clone (plainWorld src pair).services s = ok s' ∧
        Mid (plainWorld src pair) s' a (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1
          (TcpSpec.releasedBy a.engine.tcb a.choice .finishBatch) [] ∧
        s'.releasing.val = 1 ∧
        (TcpSpec.releasedBy a.engine.tcb a.choice .finishBatch).length = 1 ∧
        (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1.batchPending = false ∧
        (TcpSpec.stepCore a.engine.tcb a.choice .finishBatch).1.deferredSegments = [] := by
  obtain ⟨tab, -, len0, slots⟩ := TimersProofs.new_spec 8#usize 8#usize
  have table := (TimersProofs.inv_of_empty len0 slots).1
  have rows : ∀ r, TimersProofs.specDeadline tab r = none := by
    intro r
    unfold TimersProofs.specDeadline
    rw [len0]
    simp
  obtain ⟨w0, w1, w2, w3, t, -, -, -, -, -, -, -, -, ready3, -, sh3, re3, start3, -⟩ :=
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
      table := table
      rtt := by
        refine ⟨?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, (fun h => ?_), (fun h => ?_)⟩
        · simp [RttProofs.config, tcbB, tcb, RttSpec.Tcp.Config.Valid]
        · simp [RttProofs.tcp, tcbB, tcb, RttSpec.FiniteTcp.State.Bounded, RttSpec.clockLimit]
        · simp [rttOf, tcbB, tcb, RttSpec.clockLimit]
        · simp [rttOf, tcbB, tcb]
        · simp [tcbB, tcb] at h
        · simp [tcbB, tcb] at h
      rttInitial := rfl
      sackHistoryLen := by simp [tcbB, tcb]
      sendFraction := by simp [tcbB, tcb]
      receiveFraction := by simp [tcbB, tcb] }
  have live : liveStamps (shellB W tab w3).engine.tcb = [(seq 77#u32, 5, 104)] := by
    simp [liveStamps, shellB, tcbOf, baseB, base, tcbB, tcb]
  have hview : W.view = id := rfl
  have rel : Rel W (engineB tab w3 ipq userq) (shellB W tab w3) :=
    { body :=
        { tcb := tcbRel_tcbOf _ ok
          window := by
            refine ⟨sh3, re3, ?_, rfl, List.Perm.refl _⟩
            show nextPos w3 = rposOf 2#u64
            simp only [nextPos, rposOf, start3, ready3]
            rfl
          send := ⟨100, gatherText ranges8, ranges8_view W, sent_view _ live, rfl,
            by rw [gatherText8]; rfl⟩
          gather := by show (alloc.vec.Vec.val ring8).length = (8#u64 : U64).val; decide
          board := board_view _ rfl rfl rfl
          deferredLen := by show (1#usize : Usize).val ≤ (32#usize : Usize).val; decide
          deferredFull := by
            intro o ho
            simp [engineB, engine, deferred1] at ho
            rw [ho]; rfl
          deferred := by
            show [segment id seg] = _
            simp [engineB, engine, deferred1, taken, hview]
          retained := rfl
          options := rfl
          sentCapacity := rfl
          clock := by simp [shellB, tcbOf, tcbB, tcb, TcpSpec.horizon] }
      outlets := ⟨⟨[], hip, rfl⟩, ⟨[], huser, rfl⟩⟩
      frame := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      idle := ⟨rfl, rfl⟩
      owed := rfl
      stale := by
        intro h hh le
        simp only [shellB, tcbOf, baseB, base, List.mem_singleton] at hh
        subst hh
        simp [shellB, tcbOf, tcbB, tcb] at le }
  obtain ⟨mid, quiet⟩ := rel.mid
  obtain ⟨s', hrun, m⟩ := finish_batch_core W (shellB W tab w3).choice mid quiet
    (by simp [shellB, tcbOf, tcbB, tcb])
  have hlen : (TcpSpec.releasedBy (shellB W tab w3).engine.tcb (shellB W tab w3).choice
      .finishBatch).length = 1 := by
    simp [TcpSpec.releasedBy, TcpSpec.released, shellB, tcbOf, baseB]
  have hrel := m.1.released
  have taken1 : (taken s'.deferred s'.releasing).length = 1 := by
    have h := congrArg List.length hrel
    rw [releasedFx, List.length_map, hlen] at h
    exact h.symm
  have hreleasing : s'.releasing.val = 1 := by
    rcases m.1.releasing with h0 | hd
    · rw [taken_zero_len _ h0] at taken1
      cases taken1
    · have full := m.1.body.deferredFull
      have le := m.1.body.deferredLen
      have e : (taken s'.deferred s'.deferred_len).length = s'.deferred_len.val :=
        taken_length _ _ le full
      have hdl : s'.deferred_len = s'.releasing := by
        apply UScalar.eq_of_val_eq; exact hd.symm
      rw [← hdl, e] at taken1
      rw [hd]; exact taken1
  refine ⟨engineB tab w3 ipq userq, shellB W tab w3, rel, rfl, ?_, rfl, s', hrun, m.1,
    hreleasing, hlen, ?_, ?_⟩
  · simp [shellB, tcbOf, baseB]
  · simp [TcpSpec.stepCore, TcpSpec.holdAcks_false]
  · simp [TcpSpec.stepCore, TcpSpec.holdAcks_false]

#print axioms batch_rel

end TcpEngineRefines
