import TcpEngineRefines.Contracts
import TcpEngineRefines.Send.RenderAll
import TcpEngineRefines.Send.Acknowledge
import TcpEngineRefines.SettleReads
import TcpEngineRefines.ReportCount
import TcpEngineRefines.Wake
import TcpEngineRefines.Events.Abort
import TcpEngineSpec.InnerKeep
import TcpEngineRefines.Congestion
import TcpEngineRefines.Timers.Finalize
import TcpEngineRefines.Board.Clear
import TcpEngineRefines.Events.TimeWait

/-! # Retransmitting the head of the queue (RFC 9293 section 3.8.6, RFC 7323 section 2.4)

`retransmit_head_mid`: the translated `retransmit_head`, in the middle of an
event, is `TcpSpec.retransmitHead`: the oldest outstanding entry is sent
again within the window's budget; a part shorter than the entry splits it
when the queue has a free place, and otherwise the entry stays whole; the
sent part's segment is staged.

The spec side is stated over `SendReach.headPart`, `keptHead` and
`splitHead` (`retransmitHead_cons`), with the two facts the relation needs
about the new queue: it carries the same text (`splitHead_flat`) and is
still packed from the same base (`packed_splitHead`). The timestamp
records stay those of the queue before: the whole entry keeps its stamp at
its end, and on a split the tail keeps it and the sent prefix carries none
(Astra 18:34 must-fix 6).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core
open TcpSpec.SendReach (headPart keptHead splitHead resend headPart_len headPart_length
  headPart_fin tail_facts)

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The spec's retransmission, by cases -/

/-- One unit of the peer's window scale (RFC 7323 section 2.3). -/
def scaleUnit (t : TcpSpec.Tcb) : Nat := 2 ^ t.sendScale

/-- RFC 7323 section 2.4: whether a retransmission of `s` may ignore a
retracted window (a first transmission, or a retraction under one unit of
the window's scale). -/
def ordinaryB (t : TcpSpec.Tcb) (s : TcpSpec.Sent) : Bool :=
  !t.scaling || decide (s.transmissions = 1) ||
    decide (s.start + (s.length : Int) - (t.sndUna + (t.sndWindow : Int)) < (scaleUnit t : Int))

/-- The budget `TcpSpec.retransmitHead` gives the head entry `s`. -/
def headBudget (t : TcpSpec.Tcb) (s : TcpSpec.Sent) : Nat :=
  if s.syn then s.length else if t.sndWindow = 0 then 1
    else if ordinaryB t s then TcpSpec.payloadLimit t
    else min (t.sndUna + (t.sndWindow : Int) - s.start).toNat (TcpSpec.payloadLimit t)

theorem headBudget_syn (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (h : s.syn = true) :
    headBudget t s = s.length := by
  unfold headBudget
  rw [ite_eq_left h]

theorem headBudget_zero (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (h : s.syn = false)
    (w : t.sndWindow = 0) : headBudget t s = 1 := by
  unfold headBudget
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true),
    ite_eq_left w]

theorem headBudget_ord (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (h : s.syn = false)
    (w : ¬ t.sndWindow = 0) (o : ordinaryB t s = true) :
    headBudget t s = TcpSpec.payloadLimit t := by
  unfold headBudget
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true),
    ite_eq_right w, ite_eq_left o]

theorem headBudget_retracted (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (h : s.syn = false)
    (w : ¬ t.sndWindow = 0) (o : ordinaryB t s = false) :
    headBudget t s =
      min (t.sndUna + (t.sndWindow : Int) - s.start).toNat (TcpSpec.payloadLimit t) := by
  unfold headBudget
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true),
    ite_eq_right w,
    ite_eq_right (by rw [o]; exact Bool.false_ne_true)]

/-- The TCB after a retransmission of part of the head entry `s`. -/
def rhTcb (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (rest : List TcpSpec.Sent) : TcpSpec.Tcb :=
  let p := headPart s (headBudget t s)
  { t with
    outstanding := splitHead s (headBudget t s)
      (decide (t.outstanding.length < t.sentCapacity)) t.now rest
    timing := t.timing.filter (fun m => decide
      (p.start + p.length ≤ m.start ∨ m.stop ≤ p.start))
    lastSentAt := t.now }

/-- `TcpSpec.retransmitHead` with the head entry `s`. -/
def rhRes (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (rest : List TcpSpec.Sent) :
    TcpSpec.Tcb × List TcpSpec.Effect :=
  if (headPart s (headBudget t s)).length = 0 then (t, []) else
    (rhTcb t s rest, [.segment (TcpSpec.render (rhTcb t s rest) (headPart s (headBudget t s)))])

theorem retransmitHead_nil (t : TcpSpec.Tcb) (h : t.outstanding = []) :
    TcpSpec.retransmitHead t = (t, []) := by
  unfold TcpSpec.retransmitHead
  split
  · rfl
  · rename_i s rest heq
    rw [h] at heq
    cases heq

theorem retransmitHead_cons (t : TcpSpec.Tcb) (s : TcpSpec.Sent) (rest : List TcpSpec.Sent)
    (h : t.outstanding = s :: rest) : TcpSpec.retransmitHead t = rhRes t s rest := by
  unfold TcpSpec.retransmitHead
  split
  · rename_i heq
    rw [h] at heq
    cases heq
  · rename_i s' rest' heq
    rw [h] at heq
    injection heq with h1 h2
    subst h1
    subst h2
    rfl

theorem take_append_drop_min {α : Type} (l : List α) (b : Nat) :
    l.take b ++ l.drop (min b l.length) = l := by
  rcases le_total b l.length with h | h
  · rw [Nat.min_eq_left h, List.take_append_drop]
  · rw [Nat.min_eq_right h, List.drop_length, List.append_nil, List.take_of_length_le h]

/-- A part as long as its entry is the whole entry. -/
theorem headPart_whole (s : TcpSpec.Sent) (b : Nat) (h : ¬ (headPart s b).length < s.length) :
    s.data.length ≤ b ∧ (s.fin = true → s.length ≤ b) := by
  have pl := headPart_len s b
  have le := headPart_length s b
  have eq : (headPart s b).length = s.length := by omega
  have sl : s.length = s.data.length + (if s.syn then 1 else 0) + (if s.fin then 1 else 0) := rfl
  have hm := Nat.min_le_right b s.data.length
  rcases Bool.eq_false_or_eq_true s.fin with hf | hf
  · by_cases hb : s.length ≤ b
    · refine ⟨?_, fun _ => hb⟩
      rw [sl] at hb
      omega
    · simp only [hf, hb, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at pl
      simp only [hf, ↓reduceIte] at sl
      omega
  · simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at pl
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at sl
    refine ⟨by omega, fun h => by rw [hf] at h; cases h⟩

theorem headPart_whole_eq (s : TcpSpec.Sent) (b : Nat) (h : ¬ (headPart s b).length < s.length) :
    (headPart s b).data = s.data ∧ (headPart s b).fin = s.fin ∧ (headPart s b).psh = s.psh := by
  obtain ⟨dl, fl⟩ := headPart_whole s b h
  refine ⟨List.take_of_length_le dl, ?_, ?_⟩
  · show (s.fin && decide (s.length ≤ b)) = s.fin
    rcases Bool.eq_false_or_eq_true s.fin with hf | hf
    · rw [hf, decide_eq_true (fl hf)]; rfl
    · rw [hf]; rfl
  · show (s.psh && decide (s.data.length ≤ b)) = s.psh
    rw [decide_eq_true dl, Bool.and_true]

theorem splitHead_whole (s : TcpSpec.Sent) (b : Nat) (spare : Bool) (now : TcpSpec.Tick)
    (rest : List TcpSpec.Sent) (h : ¬ (headPart s b).length < s.length) :
    splitHead s b spare now rest = resend (headPart s b) (s.transmissions + 1) now :: rest := by
  simp [splitHead, keptHead, h]

theorem splitHead_kept (s : TcpSpec.Sent) (b : Nat) (now : TcpSpec.Tick)
    (rest : List TcpSpec.Sent) (h : (headPart s b).length < s.length) :
    splitHead s b false now rest =
      resend { s with probeMtu := none } (s.transmissions + 1) now :: rest := by
  simp [splitHead, keptHead, h]

theorem splitHead_split (s : TcpSpec.Sent) (b : Nat) (now : TcpSpec.Tick)
    (rest : List TcpSpec.Sent) (h : (headPart s b).length < s.length) :
    splitHead s b true now rest =
      resend (headPart s b) (s.transmissions + 1) now ::
        s.after (s.start + (headPart s b).length) :: rest := by
  simp [splitHead, keptHead, h]

/-- A short part has no FIN: its length is its text and its SYN. -/
theorem headPart_short_len (s : TcpSpec.Sent) (b : Nat) (short : (headPart s b).length < s.length) :
    (headPart s b).length = min b s.data.length + (if s.syn then 1 else 0) := by
  have pl := headPart_len s b
  have f0 : (s.fin && decide (s.length ≤ b)) = false := headPart_fin s b short
  rw [f0] at pl
  simpa using pl

/-- The tail a split leaves is the entry's text after the part's. -/
theorem split_after_data (s : TcpSpec.Sent) (b : Nat) (short : (headPart s b).length < s.length) :
    (s.after (s.start + (headPart s b).length)).data = s.data.drop (min b s.data.length) := by
  have pl := headPart_short_len s b short
  show s.data.drop ((s.start + ((headPart s b).length : Int) - s.start).toNat -
    (if s.syn then 1 else 0)) = _
  congr 1
  rcases Bool.eq_false_or_eq_true s.syn with hs | hs <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true] at pl ⊢ <;> omega

/-- RFC 9293 section 3.8.6: a retransmission keeps the queue's text. -/
theorem splitHead_flat (s : TcpSpec.Sent) (b : Nat) (spare : Bool) (now : TcpSpec.Tick)
    (rest : List TcpSpec.Sent) :
    (splitHead s b spare now rest).flatMap (·.data) = (s :: rest).flatMap (·.data) := by
  by_cases short : (headPart s b).length < s.length
  · cases spare
    · rw [splitHead_kept s b now rest short]
      rfl
    · rw [splitHead_split s b now rest short]
      simp only [List.flatMap_cons, resend]
      rw [split_after_data s b short, ← List.append_assoc]
      congr 1
      exact take_append_drop_min s.data b
  · rw [splitHead_whole s b spare now rest short]
    simp only [List.flatMap_cons, resend]
    rw [(headPart_whole_eq s b short).1]

/-- RFC 9293 sections 3.3.1 and 3.8.1: the new queue carries the text from
the same base, a SYN only first and a FIN only last. -/
theorem packed_splitHead (base : Int) (s : TcpSpec.Sent) (b : Nat) (spare : Bool)
    (now : TcpSpec.Tick) (rest : List TcpSpec.Sent) (p : Packed base (s :: rest))
    (pos : 0 < (headPart s b).length) : Packed base (splitHead s b spare now rest) := by
  obtain ⟨ps, pfin, prest⟩ := p
  by_cases short : (headPart s b).length < s.length
  · cases spare
    · rw [splitHead_kept s b now rest short]
      exact ⟨ps, pfin, prest⟩
    · rw [splitHead_split s b now rest short]
      obtain ⟨ts, tl, td, tsyn, tfin⟩ := tail_facts s b pos short
      have f0 := headPart_fin s b short
      have pl := headPart_short_len s b short
      have dlen : (s.data.take b).length = min b s.data.length := List.length_take
      have hm := Nat.min_le_right b s.data.length
      refine ⟨ps, fun _ => f0, ?_, ?_, ?_⟩
      · show (s.after (s.start + ((headPart s b).length : Int))).start +
            (if (s.after (s.start + ((headPart s b).length : Int))).syn then 1 else 0) =
          base + ((s.data.take b).length : Int)
        rw [ts, tsyn, dlen, pl, ← ps]
        rcases Bool.eq_false_or_eq_true s.syn with hs | hs <;>
          simp only [hs, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> omega
      · intro ne
        rw [tfin]
        exact pfin ne
      · have e2 : base + ((s.data.take b).length : Int) +
            ((s.after (s.start + ((headPart s b).length : Int))).data.length : Int) =
            base + (s.data.length : Int) := by
          rw [dlen, td]
          push_cast [Nat.sub_add_cancel hm]
          omega
        show Packed (base + ((s.data.take b).length : Int) +
          ((s.after (s.start + ((headPart s b).length : Int))).data.length : Int)) rest
        rw [e2]
        exact prest
  · rw [splitHead_whole s b spare now rest short]
    obtain ⟨hd, hf, -⟩ := headPart_whole_eq s b short
    refine ⟨ps, fun ne => ?_, ?_⟩
    · show (headPart s b).fin = false
      rw [hf]
      exact pfin ne
    · show Packed (base + ((headPart s b).data.length : Int)) rest
      rw [hd]
      exact prest

/-! ## The engine's queue after a retransmission -/

/-- The records of a queue whose oldest entry is `e`: `e`'s own, and the
rest of the records, keyed elsewhere. -/
theorem live_head {q : send.SentRing SENT} {base : Int} {text : List UInt8} {e : send.Sent}
    {es : List send.Sent} {out : List TcpSpec.Sent} {L : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out L) (hre : ringEntries q = e :: es)
    (nd : ((ringEntries q).map sentEnd).Nodup) (h : UInt32 × TcpSpec.Tick × Int) :
    h ∈ L ↔ h ∈ stampOf e ++ L.filter (fun h => decide (h.2.2 ≠ (sentEnd e : Int))) := by
  rw [List.mem_append, List.mem_filter, decide_eq_true_iff, mem_stampOf]
  constructor
  · intro hm
    by_cases hk : h.2.2 = (sentEnd e : Int)
    · left
      obtain ⟨x, hx, v', st, hts, rfl⟩ := (v.stamps _).mp hm
      rw [hre] at hx
      rcases List.mem_cons.mp hx with hxe | hx'
      · subst hxe
        exact ⟨v', st, hts, rfl⟩
      · exfalso
        rw [hre, List.map_cons] at nd
        apply (List.nodup_cons.mp nd).1
        have hk' : ((sentEnd x : Nat) : Int) = (sentEnd e : Int) := hk
        have hxe : sentEnd x = sentEnd e := by exact_mod_cast hk'
        rw [← hxe]
        exact List.mem_map_of_mem hx'
    · exact Or.inr ⟨hm, hk⟩
  · rintro (⟨v', st, hts, rfl⟩ | ⟨hm, -⟩)
    · exact (v.stamps _).mpr ⟨e, by rw [hre]; exact List.mem_cons_self, v', st, hts, rfl⟩
    · exact hm

/-- An entry with the same stamp and end carries the same record. -/
theorem stampOf_congr {x e : send.Sent} (ts : x.ts = e.ts) (en : sentEnd x = sentEnd e) :
    stampOf x = stampOf e := by
  unfold stampOf
  rw [ts, en]

/-- The same queue with records named by another list of the same members. -/
theorem SentView.relive {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {L L' : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out L') (iff : ∀ h, h ∈ L ↔ h ∈ L')
    (nd : (L.map fun h => h.2.2).Nodup) : SentView q base text out L :=
  ⟨v.head, v.len, v.entries, v.texts, fun h => (iff h).trans (v.stamps h), nd⟩

/-- The relation after a retransmission: the TCB less its new queue, its
timing and the time of the last send, and the ring `q` holding the new queue
`out'`, which carries the same text, packed from the same base. -/
theorem mid_resent (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    {base : Int} {text : List UInt8} (rv : RangesView W s.ranges base text)
    (hu : s.unsent.val = t.unsent.length)
    (hu2 : t.unsent = text.drop (text.length - s.unsent.val))
    (htext : text = t.outstanding.flatMap (·.data) ++ t.unsent)
    (shape : SendShape base text t)
    (out' : List TcpSpec.Sent) (q : send.SentRing SENT)
    (view : SentView q base text out' (liveStamps t))
    (flat : out'.flatMap (·.data) = t.outstanding.flatMap (·.data))
    (packed : Packed base out')
    (o2 : Option control.Timed) (tm : Option TcpSpec.Timed) (htm : o2.map timed = tm) :
    Mid W { s with tcb := { s.tcb with last_sent_at := s.tcb.now, timing := o2 }, sent := q } a
      { t with outstanding := out', timing := tm, lastSentAt := t.now } [] fx := by
  have b := mid.body
  have r := b.tcb
  have w0 := b.window
  have bv := b.board
  have ob := mid.outlets
  have f := mid.frame
  exact
    { body :=
        { tcb := { r with lastSentAt := r.now, timing := htm }
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, view, hu, hu2, by rw [flat]; exact htext,
            ⟨shape.cursor, packed, shape.fin, shape.quiet⟩⟩
          gather := b.gather
          board := ⟨bv.words, bv.span, bv.una, bv.marked, bv.clear, bv.count⟩
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- The part of the head entry `e` that `retransmit_head` sends: `len`
octets of text, the FIN when the whole entry fits the budget, no path-MTU
probe. -/
abbrev partE (e : send.Sent) (len budget whole : U64) : send.Sent :=
  { e with
    len := len,
    fin := (e.fin && (whole <= budget)),
    psh := (e.psh && (e.len <= budget)),
    probe_mtu := none }

/-- The TCB after a retransmission whose queue is `out'` and whose sent
part is `p`. -/
abbrev resentTcb (t : TcpSpec.Tcb) (out' : List TcpSpec.Sent) (p : TcpSpec.Sent) : TcpSpec.Tcb :=
  { t with
    outstanding := out',
    timing := t.timing.filter (fun m => decide (p.start + p.length ≤ m.start ∨ m.stop ≤ p.start)),
    lastSentAt := t.now }

/-- The end of `retransmit_head`, once the ring `q` holds the new queue:
the timed segment is kept only when the part sent misses it (RFC 6298
section 3, Karn), and the part's segment is rendered and staged. -/
theorem retransmit_finish (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    {base : Int} {text : List UInt8} (rv : RangesView W s.ranges base text)
    (hu : s.unsent.val = t.unsent.length)
    (hu2 : t.unsent = text.drop (text.length - s.unsent.val))
    (htext : text = t.outstanding.flatMap (·.data) ++ t.unsent)
    (shape : SendShape base text t)
    (e : send.Sent) (i3 bud i4 : U64) (p : TcpSpec.Sent)
    (prel : SentRel base text (partE e i3 bud i4) p)
    (pfits : sentEnd (partE e i3 bud i4) < 2 ^ 64)
    (out' : List TcpSpec.Sent) (q : send.SentRing SENT)
    (view : SentView q base text out' (liveStamps t))
    (flat : out'.flatMap (·.data) = t.outstanding.flatMap (·.data))
    (packed : Packed base out')
    (ins : Inside a.choice n (resentTcb t out' p))
    (room : fx.length < 24) :
    ∃ s', (do
        let part_end ← send.Sent.end (partE e i3 bud i4)
        let (sr3, o2) ←
          match s.tcb.timing with
          | none => ok (q, none)
          | some m =>
            do
            let o3 ←
              if (part_end <= m.start) || (m.stop <= e.start)
              then ok s.tcb.timing
              else ok none
            ok (q, o3)
        let (segment, self1) ←
          rules.TcpConnection.render W.asRef W.asMut W.clone W.services
            { s with tcb := { s.tcb with last_sent_at := s.tcb.now, timing := o2 }, sent := sr3 }
            (partE e i3 bud i4)
        rules.TcpConnection.emit W.asRef W.asMut W.clone W.services self1 segment) = ok s' ∧
      Mid W s' a (resentTcb t out' p) [] (fx ++ [.segment (TcpSpec.render (resentTcb t out' p) p)]) := by
  have r := mid.body.tcb
  have rt := r.timing
  have hst : (e.start.val : Int) = p.start := prel.start
  have hpe : (sentEnd (partE e i3 bud i4) : Int) = p.start + p.length := sentEnd_rel prel
  obtain ⟨pend, hpend, hpendv⟩ := sent_end_spec (partE e i3 bud i4) (le_u64_max _ pfits)
  -- The relation and the rendered, staged part, for the timing `o2` kept.
  have fin : ∀ o2 : Option control.Timed,
      o2.map timed = (resentTcb t out' p).timing →
      ∃ s', (do
          let (segment, self1) ←
            rules.TcpConnection.render W.asRef W.asMut W.clone W.services
              { s with tcb := { s.tcb with last_sent_at := s.tcb.now, timing := o2 }, sent := q }
              (partE e i3 bud i4)
          rules.TcpConnection.emit W.asRef W.asMut W.clone W.services self1 segment) = ok s' ∧
        Mid W s' a (resentTcb t out' p) [] (fx ++ [.segment (TcpSpec.render (resentTcb t out' p) p)]) := by
    intro o2 htm
    have m1 := mid_resent W mid rv hu hu2 htext shape out' q view flat packed o2 _ htm
    obtain ⟨seg, s2, hrend, hsegv, hex, hraw, m2⟩ :=
      render _ a n (resentTcb t out' p) fx base text (partE e i3 bud i4) p m1 ins rv prel pfits
    obtain ⟨s3, hemit, -, m3⟩ := emit_mid W m2 seg room ⟨hex, hraw⟩
    refine ⟨s3, ?_, by rw [← hsegv]; exact m3⟩
    simp only [hrend, bind_ok]
    simp only [uncurry_apply_pair, hemit]
  -- The part's positions, against the timed segment's.
  have pend_at : (pend.val : Int) = p.start + p.length := by rw [hpendv]; exact hpe
  cases htm : s.tcb.timing with
  | none =>
    rw [htm] at rt
    obtain ⟨s', heq, m'⟩ := fin none (by
      show none = t.timing.filter _
      rw [← rt]; rfl)
    refine ⟨s', ?_, m'⟩
    simp only [hpend, bind_ok]
    exact heq
  | some m =>
    rw [htm] at rt
    by_cases hc : pend.val ≤ m.start.val ∨ m.stop.val ≤ e.start.val
    · have hcB : ((pend <= m.start) || (m.stop <= e.start)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact hc
      have hd : decide (p.start + (p.length : Int) ≤ (timed m).start ∨
          (timed m).stop ≤ p.start) = true := by
        rw [decide_eq_true_eq]
        show p.start + (p.length : Int) ≤ (m.start.val : Int) ∨ (m.stop.val : Int) ≤ p.start
        omega
      obtain ⟨s', heq, m'⟩ := fin (some m) (by
        show some (timed m) = t.timing.filter _
        rw [← rt]
        show some (timed m) = if decide (p.start + (p.length : Int) ≤ (timed m).start ∨
          (timed m).stop ≤ p.start) = true then some (timed m) else none
        rw [ite_eq_left hd])
      refine ⟨s', ?_, m'⟩
      simp only [hpend, bind_ok, hcB, ↓reduceIte]
      exact heq
    · have hcB : ((pend <= m.start) || (m.stop <= e.start)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
      have hd : decide (p.start + (p.length : Int) ≤ (timed m).start ∨
          (timed m).stop ≤ p.start) = false := by
        rw [decide_eq_false_iff_not]
        show ¬ (p.start + (p.length : Int) ≤ (m.start.val : Int) ∨ (m.stop.val : Int) ≤ p.start)
        omega
      obtain ⟨s', heq, m'⟩ := fin none (by
        show none = t.timing.filter _
        rw [← rt]
        show none = if decide (p.start + (p.length : Int) ≤ (timed m).start ∨
          (timed m).stop ≤ p.start) = true then some (timed m) else none
        rw [ite_eq_right (by rw [hd]; exact Bool.false_ne_true)])
      refine ⟨s', ?_, m'⟩
      simp only [hpend, bind_ok, hcB, Bool.false_eq_true, ↓reduceIte]
      exact heq

/-- RFC 9293 section 3.8.6 and RFC 7323 section 2.4: `retransmit_head` is
`TcpSpec.retransmitHead`, in the middle of an event, over T5's
`RenderContract`.

Two premises beyond `RetransmitHeadContract`, posted on the ledger as gaps
in it: the send scale is below 64 (the engine shifts `1u64` by it) and the
head entry's transmission count has room for one more in 64 bits (the
engine counts in `u64`). -/
theorem retransmit_head_mid (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect}
    (mid : Mid W s a t [] fx) (ins : Inside a.choice n t)
    (room : fx.length + (TcpSpec.retransmitHead t).2.length ≤ 24)
    (scale : t.sendScale < 64)
    (count : ∀ x, t.outstanding.head? = some x → x.transmissions + 1 < 2 ^ 64) :
    ∃ s', rules.TcpConnection.retransmit_head W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.retransmitHead t).1 [] (fx ++ (TcpSpec.retransmitHead t).2) := by
  obtain ⟨inner, SS, YY, DD, side⟩ := ins
  have b := mid.body
  have r := b.tcb
  have pos := inner.positions
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  have hfront := front_spec s.sent sv.head
  cases hout : t.outstanding with
  | nil =>
    have hre : ringEntries s.sent = [] := by
      have h := sv.entries
      rw [hout] at h
      exact List.forall₂_nil_right_iff.mp h
    refine ⟨s, ?_, ?_⟩
    · unfold rules.TcpConnection.retransmit_head
      simp only [hfront, hre, List.head?_nil, bind_ok]
    · rw [retransmitHead_nil t hout, List.append_nil]
      exact mid
  | cons sp rest =>
    have holds : TcpSpec.holdsSequence t.state = true :=
      side.nonempty_holds (by rw [hout]; exact List.cons_ne_nil _ _)
    have chain := side.chain holds
    have nd := ends_nodup sv chain
    rw [hout] at chain
    have sv1 : SentView s.sent base text (sp :: rest) (liveStamps t) := by rw [← hout]; exact sv
    obtain ⟨e, es, erel, esrel, hre⟩ := List.forall₂_cons_right_iff.mp sv1.entries
    have hspec := retransmitHead_cons t sp rest hout
    have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
    have wnd : s.tcb.snd_window.val = t.sndWindow := r.sndWindow
    have hst : (e.start.val : Int) = sp.start := erel.start
    have hend : (sentEnd e : Int) = sp.start + sp.length := sentEnd_rel erel
    have hendE : sentEnd e = e.start.val + sentLength e := rfl
    have hlenE : sentLength e = sp.length := by
      have h1 := hend
      rw [hendE] at h1
      push_cast at h1
      omega
    obtain ⟨-, below⟩ := chain_ends_le _ _ _ chain
    have spEnd := below sp List.mem_cons_self
    have sendEnd := pos.sendEnd
    have sendWin := pos.sendWindow
    have endLt : sentEnd e < 2 ^ 64 := by omega
    have endFits : sentEnd e ≤ U64.max := le_u64_max _ endLt
    have lenFits : sentLength e ≤ U64.max := le_u64_max _ (by omega)
    have rightFits : s.tcb.snd_una.val + s.tcb.snd_window.val ≤ U64.max :=
      le_u64_max _ (by omega)
    obtain ⟨right, hright, hrightv⟩ := TableProofs.ok_of_spec (U64.add_spec rightFits)
    obtain ⟨roomv, hroom, hroomv⟩ := TableProofs.ok_of_spec (sub0_spec right e.start)
    obtain ⟨i, hi, hiv⟩ := sent_end_spec e endFits
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (sub0_spec i right)
    have sc8 : s.tcb.send_scale.val < 64 := by rw [r.sendScale]; exact scale
    obtain ⟨i2, hi2, hi2v, -⟩ :=
      TableProofs.ok_of_spec (U64.ShiftLeft_spec 1#u64 s.tcb.send_scale sc8)
    have hi2v' : i2.val = scaleUnit t := by
      show i2.val = 2 ^ t.sendScale
      have hone : (1#u64 : U64).val = 1 := rfl
      have hsz : U64.size = 18446744073709551616 := by scalar_tac
      have hlt : 2 ^ t.sendScale < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) scale
      rw [hi2v, Nat.shiftLeft_eq, hone, Nat.one_mul, r.sendScale, hsz]
      exact Nat.mod_eq_of_lt (by omega)
    -- The budget (RFC 9293 section 3.8.6, RFC 7323 section 2.4).
    have above : ∀ x ∈ t.held, t.rcvNext < x.1 := fun x hx =>
      (inner.wf.2.2.1.heldNear x hx).1
    obtain ⟨pl, hpl, hplv⟩ := payload_limit_spec W b mid.frame.serves above
    have hc2 : e.transmissions = 1#u64 ↔ sp.transmissions = 1 := by
      rw [← erel.transmissions]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    have hc3 : i1 < i2 ↔ sp.start + (sp.length : Int) - (t.sndUna + (t.sndWindow : Int)) <
        (scaleUnit t : Int) := by
      show i1.val < i2.val ↔ _
      have hu0 : 0 < scaleUnit t := Nat.two_pow_pos _
      rw [hi1v, hiv, hrightv, hi2v']
      omega
    have hcond : (((¬ s.tcb.scaling) || (e.transmissions = 1#u64)) || (i1 < i2) : Bool) =
        ordinaryB t sp := by
      unfold ordinaryB
      rw [Bool.eq_iff_iff]
      simp [r.scaling, hc2, hc3]
    obtain ⟨i4, hi4, hi4v⟩ := sent_length_spec e lenFits
    have hbud : ∃ bud : U64, (if e.syn then ok i4
        else if s.tcb.snd_window = 0#u64 then ok 1#u64
        else if ((¬ s.tcb.scaling) || (e.transmissions = 1#u64)) || (i1 < i2)
          then rules.TcpConnection.payload_limit W.asRef W.asMut W.clone W.services s
          else do
            let i3 ← rules.TcpConnection.payload_limit W.asRef W.asMut W.clone W.services s
            control.min64 roomv i3) = ok bud ∧ bud.val = headBudget t sp := by
      by_cases hsyn : e.syn = true
      · have hs' : sp.syn = true := by rw [← erel.syn]; exact hsyn
        refine ⟨i4, by simp only [hsyn, ↓reduceIte], ?_⟩
        rw [hi4v, hlenE, headBudget_syn t sp hs']
      · have hs' : sp.syn = false := by
          rw [← erel.syn]; exact Bool.eq_false_iff.mpr hsyn
        have hsyn' : e.syn = false := Bool.eq_false_iff.mpr hsyn
        by_cases hw : t.sndWindow = 0
        · have hw' : (s.tcb.snd_window = 0#u64) = True :=
            eq_true (UScalar.eq_of_val_eq (by rw [wnd, hw]; rfl))
          refine ⟨1#u64, by simp only [hsyn', hw', Bool.false_eq_true, ↓reduceIte], ?_⟩
          rw [headBudget_zero t sp hs' hw]
          rfl
        · have hw' : (s.tcb.snd_window = 0#u64) = False :=
            eq_false (fun h => hw (by rw [← wnd, h]; rfl))
          by_cases ho : ordinaryB t sp = true
          · refine ⟨pl, by simp only [hsyn', hw', Bool.false_eq_true, ↓reduceIte, hcond, ho, hpl],
              ?_⟩
            rw [hplv, headBudget_ord t sp hs' hw ho]
          · have ho' : ordinaryB t sp = false := Bool.eq_false_iff.mpr ho
            obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec roomv pl)
            refine ⟨m, by simp only [hsyn', hw', Bool.false_eq_true, ↓reduceIte, hcond, ho', hpl,
              bind_ok, hm], ?_⟩
            rw [hmv, hroomv, hplv, hrightv, headBudget_retracted t sp hs' hw ho']
            omega
    obtain ⟨bud, hbud, hbudv⟩ := hbud
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (min64_spec bud e.len)
    have i3le : i3.val ≤ e.len.val := by rw [hi3v]; exact Nat.min_le_right _ _
    have plen_le : sentLength (partE e i3 bud i4) ≤ sentLength e := by
      unfold sentLength
      show i3.val + (if e.syn then 1 else 0) + (if (e.fin && (i4 <= bud)) then 1 else 0) ≤ _
      rcases Bool.eq_false_or_eq_true e.fin with hf | hf <;>
        simp only [hf, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> omega
    obtain ⟨i5, hi5, hi5v⟩ := sent_length_spec (partE e i3 bud i4) (le_trans plen_le lenFits)
    -- The part, against the spec's.
    have prel : SentRel base text (partE e i3 bud i4) (headPart sp (headBudget t sp)) :=
      { start := erel.start
        syn := erel.syn
        fin := by
          show (e.fin && decide (i4 ≤ bud)) = (sp.fin && decide (sp.length ≤ headBudget t sp))
          rw [erel.fin]
          congr 1
          exact decide_eq_decide.mpr (by
            show i4.val ≤ bud.val ↔ _
            rw [hi4v, hbudv, hlenE])
        psh := by
          show (e.psh && decide (e.len ≤ bud)) =
            (sp.psh && decide (sp.data.length ≤ headBudget t sp))
          rw [erel.psh]
          congr 1
          exact decide_eq_decide.mpr (by
            show e.len.val ≤ bud.val ↔ _
            rw [erel.len, hbudv])
        len := by
          show i3.val = (sp.data.take (headBudget t sp)).length
          rw [hi3v, List.length_take, erel.len, hbudv, Nat.min_comm]
        data := by
          show sp.data.take (headBudget t sp) =
            (text.drop ((textStart e : Int) - base).toNat).take i3.val
          rw [erel.data, List.take_take, hi3v, hbudv]
        retained := erel.retained
        firstSentAt := erel.firstSentAt
        sentAt := erel.sentAt
        transmissions := erel.transmissions
        timeoutSent := erel.timeoutSent
        probe := erel.probe
        probeMtu := rfl }
    have hlenP : sentLength (partE e i3 bud i4) = (headPart sp (headBudget t sp)).length := by
      have h1 := sentEnd_rel prel
      have h2 : sentEnd (partE e i3 bud i4) = e.start.val + sentLength (partE e i3 bud i4) := rfl
      rw [h2] at h1
      push_cast at h1
      have h3 : (headPart sp (headBudget t sp)).start = sp.start := rfl
      rw [h3] at h1
      omega
    by_cases hz : (headPart sp (headBudget t sp)).length = 0
    · have hi5z : (i5 = 0#u64) = True :=
        eq_true (UScalar.eq_of_val_eq (by rw [hi5v, hlenP, hz]; rfl))
      have hres : TcpSpec.retransmitHead t = (t, []) := by
        rw [hspec]; unfold rhRes; rw [ite_eq_left hz]
      refine ⟨s, ?_, ?_⟩
      · unfold rules.TcpConnection.retransmit_head
        simp only [hfront, hre, List.head?_cons, bind_ok, hright, hroom, hi, hi1, hi2, hbud,
          hi3, hi4, hi5, hi5z, ↓reduceIte]
      · rw [hres, List.append_nil]
        exact mid
    · have hi5z : (i5 = 0#u64) = False :=
        eq_false (fun h => hz (by rw [← hlenP, ← hi5v, h]; rfl))
      have pos0 : 0 < (headPart sp (headBudget t sp)).length := Nat.pos_of_ne_zero hz
      have hU : (TcpSpec.retransmitHead t).1 = rhTcb t sp rest := by
        rw [hspec]; unfold rhRes; rw [ite_eq_right hz]
      have hres : TcpSpec.retransmitHead t =
          (resentTcb t (splitHead sp (headBudget t sp)
              (decide (t.outstanding.length < t.sentCapacity)) t.now rest)
            (headPart sp (headBudget t sp)),
           [.segment (TcpSpec.render (resentTcb t (splitHead sp (headBudget t sp)
              (decide (t.outstanding.length < t.sentCapacity)) t.now rest)
            (headPart sp (headBudget t sp))) (headPart sp (headBudget t sp)))]) := by
        rw [hspec]; unfold rhRes; rw [ite_eq_right hz]; rfl
      have room1 : fx.length < 24 := by
        rw [hres] at room
        simp only [List.length_cons, List.length_nil] at room
        omega
      have insU : Inside a.choice n (resentTcb t (splitHead sp (headBudget t sp)
          (decide (t.outstanding.length < t.sentCapacity)) t.now rest)
          (headPart sp (headBudget t sp))) := by
        have h1 : Inside a.choice n (TcpSpec.retransmitHead t).1 :=
          ⟨TcpSpec.retransmitHead_inner inner, SS, YY, DD,
            (TcpSpec.SendReach.retransmitHead_side t side).1⟩
        rw [hU] at h1
        exact h1
      have hspare := sent_spare_spec W s t b
      -- The head leaves the ring with its record.
      obtain ⟨e', q1, hpop, e'rel, q1v, -⟩ :=
        sent_pop_front_spec s.sent base text sp rest (liveStamps t) sv1 nd
      have hend' : sentEnd e' = sentEnd e := by
        have h1 := sentEnd_rel e'rel
        have h2 : ((sentEnd e' : Nat) : Int) = (sentEnd e : Int) := by rw [h1, hend]
        exact_mod_cast h2
      rw [hend'] at q1v
      have q1len : q1.len.val = rest.length := by
        rw [← ringEntries_length q1 q1v.len]; exact q1v.entries.length_eq
      have slen : s.sent.len.val = rest.length + 1 := by
        rw [← ringEntries_length s.sent sv1.len, hre, List.length_cons, esrel.length_eq]
      have q1lt : q1.len.val < SENT.val := by have := sv1.len; omega
      have hlive := live_head sv1 hre nd
      -- RFC 6298 section 5.4: one more transmission of the head.
      have tfits : e.transmissions.val + (1#u64 : U64).val ≤ U64.max := by
        have h1 : (1#u64 : U64).val = 1 := rfl
        rw [h1, erel.transmissions]
        exact le_u64_max _ (count sp (by rw [hout]; rfl))
      obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec (U64.add_spec tfits)
      have hi7' : i7.val = sp.transmissions + 1 := by rw [hi7v, erel.transmissions]; rfl
      have hshort : i5 < i4 ↔ (headPart sp (headBudget t sp)).length < sp.length := by
        show i5.val < i4.val ↔ _
        rw [hi5v, hi4v, hlenP, hlenE]
      have pfitsE : sentEnd (partE e i3 bud i4) < 2 ^ 64 := by
        have h1 : sentEnd (partE e i3 bud i4) = e.start.val + sentLength (partE e i3 bud i4) := rfl
        omega
      have flatU := splitHead_flat sp (headBudget t sp)
        (decide (t.outstanding.length < t.sentCapacity)) t.now rest
      have flatU' : (splitHead sp (headBudget t sp)
          (decide (t.outstanding.length < t.sentCapacity)) t.now rest).flatMap (·.data) =
          t.outstanding.flatMap (·.data) := by rw [flatU, hout]
      have packU := packed_splitHead base sp (headBudget t sp)
        (decide (t.outstanding.length < t.sentCapacity)) t.now rest
        (by have h := shape.packed; rw [hout] at h; exact h) pos0
      by_cases hsh : (headPart sp (headBudget t sp)).length < sp.length
      · have hd5 : decide (i5 < i4) = true := decide_eq_true (hshort.mpr hsh)
        by_cases hsp : t.outstanding.length < t.sentCapacity
        · -- A short part and a free place: the entry splits (RFC 9293 section 3.8.6).
          have hsp1 : rules.TcpConnection.sent_spare W.asRef W.asMut W.clone W.services s = ok true := by
            rw [hspare, decide_eq_true hsp]
          have plA : (headPart sp (headBudget t sp)).length = sentLength (partE e i3 bud i4) :=
            hlenP.symm
          have aFits : e.start.val + i5.val ≤ U64.max := by
            have h1 : sentEnd (partE e i3 bud i4) = e.start.val + sentLength (partE e i3 bud i4) := rfl
            rw [hi5v]
            exact le_u64_max _ (by omega)
          obtain ⟨iA, hiA, hiAv⟩ := TableProofs.ok_of_spec (U64.add_spec aFits)
          have hiA' : (iA.val : Int) = sp.start + (headPart sp (headBudget t sp)).length := by
            rw [hiAv, hi5v, hlenP]; push_cast; rw [hst]
          obtain ⟨tl, haft, tlrel, tlts, tlend⟩ := after_rel erel iA endFits
          rw [hiA'] at tlrel
          have tlEnd : sentEnd tl = sentEnd e := tlend (by
            have h1 : ((iA.val : Nat) : Int) < (sentEnd e : Int) := by rw [hiA', hend]; omega
            exact_mod_cast h1)
          obtain ⟨bT, qT, hpushT, hbT, hvT, -⟩ := sent_push_front_spec q1 base text rest
            ((liveStamps t).filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) q1v tl _ tlrel
            (fun _ h hh => by
              have h1 := (List.mem_filter.mp hh).2
              rw [tlEnd]
              simpa using h1)
          have vT := hvT (hbT.mpr q1lt)
          have qTlen : qT.len.val < SENT.val := by
            rw [← ringEntries_length qT vT.len, vT.entries.length_eq, List.length_cons,
              ← b.sentCapacity]
            rw [hout] at hsp
            simpa using hsp
          let rB : send.Sent :=
            { e with
              len := i3, fin := (e.fin && (i4 <= bud)), psh := (e.psh && (e.len <= bud)),
              sent_at := s.tcb.now, transmissions := i7, probe_mtu := none, ts := none }
          have rrel : SentRel base text rB
              (resend (headPart sp (headBudget t sp)) (sp.transmissions + 1) t.now) :=
            { prel with sentAt := r.now, transmissions := hi7' }
          obtain ⟨bR, qR, hpushR, hbR, hvR, -⟩ := sent_push_front_spec qT base text _ _ vT rB _ rrel
            (fun hs => by simp [rB] at hs)
          have vR := hvR (hbR.mpr qTlen)
          have stR : stampOf rB = [] := rfl
          have stT : stampOf tl = stampOf e := stampOf_congr tlts tlEnd
          have vU : SentView qR base text (splitHead sp (headBudget t sp)
              (decide (t.outstanding.length < t.sentCapacity)) t.now rest) (liveStamps t) := by
            rw [decide_eq_true hsp, splitHead_split _ _ _ _ hsh]
            refine SentView.relive vR (fun h => ?_) sv1.keyed
            rw [hlive h, stR, stT, List.nil_append]
          obtain ⟨s', heq, m'⟩ := retransmit_finish W render mid rv hu hu2 htext shape e i3 bud i4
            (headPart sp (headBudget t sp)) prel pfitsE _ qR vU flatU' packU insU room1
          refine ⟨s', ?_, by rw [hres]; exact m'⟩
          simp only [rB] at hpushR
          unfold rules.TcpConnection.retransmit_head
          simp (config := { decide := true }) only [hfront, hre, List.head?_cons, bind_ok, hright,
            hroom, hi, hi1, hi2, hbud, hi3, hi4, hi5, hi5z, ↓reduceIte, hsp1, hd5,
            uncurry_apply_pair, hpop, hiA, haft, hpushT, hi7, hpushR]
          exact heq
        · -- A short part and no free place: the entry stays whole.
          have hsp1 : rules.TcpConnection.sent_spare W.asRef W.asMut W.clone W.services s = ok false := by
            rw [hspare, decide_eq_false hsp]
          let rA : send.Sent :=
            { e with
              len := e.len, fin := e.fin, psh := e.psh, sent_at := s.tcb.now,
              transmissions := i7, probe_mtu := none, ts := e.ts }
          have rrel : SentRel base text rA
              (resend { sp with probeMtu := none } (sp.transmissions + 1) t.now) :=
            { erel with sentAt := r.now, transmissions := hi7', probeMtu := rfl }
          have endA : sentEnd rA = sentEnd e := rfl
          obtain ⟨bR, qR, hpushR, hbR, hvR, -⟩ := sent_push_front_spec q1 base text rest
            ((liveStamps t).filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) q1v rA _ rrel
            (fun _ h hh => by
              have h1 := (List.mem_filter.mp hh).2
              rw [endA]
              simpa using h1)
          have vR := hvR (hbR.mpr q1lt)
          have stA : stampOf rA = stampOf e := stampOf_congr rfl endA
          have vU : SentView qR base text (splitHead sp (headBudget t sp)
              (decide (t.outstanding.length < t.sentCapacity)) t.now rest) (liveStamps t) := by
            rw [decide_eq_false hsp, splitHead_kept _ _ _ _ hsh]
            refine SentView.relive vR (fun h => ?_) sv1.keyed
            rw [hlive h, stA]
          obtain ⟨s', heq, m'⟩ := retransmit_finish W render mid rv hu hu2 htext shape e i3 bud i4
            (headPart sp (headBudget t sp)) prel pfitsE _ qR vU flatU' packU insU room1
          refine ⟨s', ?_, by rw [hres]; exact m'⟩
          simp only [rA] at hpushR
          unfold rules.TcpConnection.retransmit_head
          simp (config := { decide := true }) only [hfront, hre, List.head?_cons, bind_ok, hright,
            hroom, hi, hi1, hi2, hbud, hi3, hi4, hi5, hi5z, ↓reduceIte, hsp1, hd5,
            uncurry_apply_pair, hpop, hi7, hpushR]
          exact heq
      · -- The whole entry fits: it is sent again as it is.
        have hd5 : decide (i5 < i4) = false := decide_eq_false (fun h => hsh (hshort.mp h))
        have hpl_eq : (headPart sp (headBudget t sp)).length = sp.length := by
          have := headPart_length sp (headBudget t sp)
          omega
        let rC : send.Sent :=
          { e with
            len := i3, fin := (e.fin && (i4 <= bud)), psh := (e.psh && (e.len <= bud)),
            sent_at := s.tcb.now, transmissions := i7, probe_mtu := none, ts := e.ts }
        have rrel : SentRel base text rC
            (resend (headPart sp (headBudget t sp)) (sp.transmissions + 1) t.now) :=
          { prel with sentAt := r.now, transmissions := hi7' }
        have endC : sentEnd rC = sentEnd e := by
          show e.start.val + sentLength (partE e i3 bud i4) = e.start.val + sentLength e
          rw [hlenP, hlenE, hpl_eq]
        obtain ⟨bR, qR, hpushR, hbR, hvR, -⟩ := sent_push_front_spec q1 base text rest
          ((liveStamps t).filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) q1v rC _ rrel
          (fun _ h hh => by
            have h1 := (List.mem_filter.mp hh).2
            rw [endC]
            simpa using h1)
        have vR := hvR (hbR.mpr q1lt)
        have stC : stampOf rC = stampOf e := stampOf_congr rfl endC
        have vU : SentView qR base text (splitHead sp (headBudget t sp)
            (decide (t.outstanding.length < t.sentCapacity)) t.now rest) (liveStamps t) := by
          rw [splitHead_whole _ _ _ _ _ hsh]
          refine SentView.relive vR (fun h => ?_) sv1.keyed
          rw [hlive h, stC]
        obtain ⟨s', heq, m'⟩ := retransmit_finish W render mid rv hu hu2 htext shape e i3 bud i4
          (headPart sp (headBudget t sp)) prel pfitsE _ qR vU flatU' packU insU room1
        refine ⟨s', ?_, by rw [hres]; exact m'⟩
        simp only [rC] at hpushR
        unfold rules.TcpConnection.retransmit_head
        simp only [hfront, hre, List.head?_cons, bind_ok, hright, hroom, hi, hi1, hi2, hbud, hi3,
          hi4, hi5, hi5z, ↓reduceIte, hspare, hd5, Bool.false_and, Bool.false_eq_true,
          uncurry_apply_pair, hpop, hi7, hpushR]
        exact heq

/-! ## The retransmission timeout (RFC 6298 rules 5.4 to 5.7, RFC 5681 section 3.1) -/

/-- The TCB `TcpSpec.poll`'s retransmission arm hands `retransmitHead`,
when the choice does not clear the estimate (the engine's): the RTO backed
off (rule 5.5) and the timer restarted (rule 5.6), the lost-SYN flag, the
loss window (RFC 5681 section 3.1, equation 4 on a first timeout of the
entry) and the scoreboard cleared (RFC 2018 section 5.1). -/
def backTcb (t : TcpSpec.Tcb) (c : TcpSpec.Choice) : TcpSpec.Tcb :=
  { t with
    rtt := { t.rtt with rto := TcpSpec.boundRto t.rtt (2 * t.rtt.rto) },
    retransmitAt := some (t.now + TcpSpec.boundRto t.rtt (2 * t.rtt.rto)),
    synRetransmitted := t.synRetransmitted || t.outstanding.head?.any (fun s : TcpSpec.Sent => s.syn),
    congestion := { TcpSpec.congestionTimeout t.congestion c (t.sndNext - t.sndUna).toNat with
      ssthresh := if t.outstanding.head?.any (fun s => s.timeoutSent) then t.congestion.ssthresh
        else TcpSpec.chosenThreshold c (t.sndNext - t.sndUna).toNat t.congestion.mss },
    peerSacks := [] }

/-- The head entry marked as sent by the timeout. -/
def markOut : List TcpSpec.Sent → List TcpSpec.Sent
  | [] => []
  | s :: rest => { s with timeoutSent := true } :: rest

/-- The TCB with its head entry marked. -/
def markTcb (u : TcpSpec.Tcb) : TcpSpec.Tcb := { u with outstanding := markOut u.outstanding }

/-- `TcpSpec.poll`'s retransmission arm, under the conditions that select it. -/
theorem poll_timeout (t : TcpSpec.Tcb) (c : TcpSpec.Choice)
    (h0 : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (h1 : TcpSpec.due t.now t.applicationDeadline = false)
    (h2 : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (h3 : ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true))
    (h4 : TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext)
    (hc : c.clearRtt = false) :
    TcpSpec.poll t c = (markTcb (TcpSpec.retransmitHead (backTcb t c)).1,
      (TcpSpec.retransmitHead (backTcb t c)).2) := by
  unfold TcpSpec.poll
  rw [ite_eq_right h0, ite_eq_right (by rw [h1]; exact Bool.false_ne_true), ite_eq_right h2,
    ite_eq_right h3, ite_eq_left h4]
  simp only [hc, Bool.false_eq_true, false_and, ↓reduceIte]
  try rfl

/-- The timeout keeps `Tcb.Carried`: the congestion timeout keeps the MSS
and leaves the limited-transmit allowance within its bound, and an empty
scoreboard is separated. -/
theorem backTcb_carried {t : TcpSpec.Tcb} (c' : TcpSpec.Choice) (h : t.Carried) :
    (backTcb t c').Carried := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    ⟨⟨mss, peer⟩, text, high⟩, -, ⟨-, -, apeer⟩, order⟩ := h
  have aw := TcpSpec.congestionTimeout_allowanceWord t.congestion c' (t.sndNext - t.sndUna).toNat mss
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    ⟨⟨aw.2, peer⟩, text, high⟩, TcpSpec.Scoreboard.sep_nil, ⟨aw.1, aw.2, apeer⟩, order⟩

/-- The timeout keeps `Inside`: it moves no position and keeps every field
`Inner` reads; the scoreboard it clears is the send side's only change. -/
theorem backTcb_inside {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (c' : TcpSpec.Choice) : Inside c n (backTcb t c') := by
  obtain ⟨i, SS, YY, DD, side⟩ := h
  exact ⟨i.keep i.wf ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ (backTcb_carried c' i.carried), SS, YY, DD,
    TcpSpec.SendReach.clearSacks_side t _ side rfl⟩

/-- RFC 6298 sections 2.2 to 2.5: the RTO `Tcb::rto` schedules with, from
the estimator alone. -/
theorem rto_of_rel {tc : control.Tcb} {a : TcpSpec.Rtt} {syn : Bool} {st : TcpSpec.State}
    (h : RttRel tc.rtt tc.rtt_config tc.ceiling a syn st) :
    ∃ x, tc.rto = ok x ∧ x.val = min a.rto far := by
  have hr := h.rto
  obtain ⟨f, hf, hfv⟩ := TableProofs.ok_of_spec far_spec
  have hget : fictionet_core.rtt.Tcp.impl.rto tc.rtt = ok tc.rtt.rto := rfl
  have f63 : far = 2 ^ 63 := rfl
  have lim : RttSpec.clockLimit = 2 ^ 64 := rfl
  rw [lim] at hr
  have hcast : (UScalar.cast .U128 f).val = f.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  unfold control.Tcb.rto
  rw [hget, hf]
  simp only [bind_ok, lift]
  by_cases hgt : tc.rtt.rto > UScalar.cast .U128 f
  · have h' : f.val < tc.rtt.rto.val := by
      have : (UScalar.cast .U128 f).val < tc.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]
    exact ⟨f, rfl, by omega⟩
  · have h' : tc.rtt.rto.val ≤ f.val := by
      have : ¬ (UScalar.cast .U128 f).val < tc.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    omega

/-- The relation after the timeout's TCB edit and the cleared scoreboard. -/
theorem mid_backoff (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx) (c : TcpSpec.Choice)
    (tc : control.Tcb) (r' : TcbRel tc (backTcb t c)) (p : send.Scoreboard SACK_WORDS)
    (bv : BoardView p (backTcb t c)) :
    Mid W { s with tcb := tc, peer := p } a (backTcb t c) [] fx := by
  have b := mid.body
  have w0 := b.window
  have ob := mid.outlets
  have f := mid.frame
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  exact
    { body :=
        { tcb := r'
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, sv, hu, hu2, htext,
            ⟨shape.cursor, shape.packed, shape.fin, shape.quiet⟩⟩
          gather := b.gather
          board := bv
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- The relation after a change of the queue alone: the ring `q` holds the
new queue `out'`, which carries the same text, packed from the same base. -/
theorem mid_queue (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {u : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a u [] fx)
    {base : Int} {text : List UInt8} (rv : RangesView W s.ranges base text)
    (hu : s.unsent.val = u.unsent.length)
    (hu2 : u.unsent = text.drop (text.length - s.unsent.val))
    (htext : text = u.outstanding.flatMap (·.data) ++ u.unsent)
    (shape : SendShape base text u)
    (out' : List TcpSpec.Sent) (q : send.SentRing SENT)
    (view : SentView q base text out' (liveStamps u))
    (flat : out'.flatMap (·.data) = u.outstanding.flatMap (·.data))
    (packed : Packed base out') :
    Mid W { s with sent := q } a { u with outstanding := out' } [] fx := by
  have b := mid.body
  have r := b.tcb
  have w0 := b.window
  have bv := b.board
  have ob := mid.outlets
  have f := mid.frame
  exact
    { body :=
        { tcb := { r with lastSentAt := r.lastSentAt }
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, view, hu, hu2, by rw [flat]; exact htext,
            ⟨shape.cursor, packed, shape.fin, shape.quiet⟩⟩
          gather := b.gather
          board := ⟨bv.words, bv.span, bv.una, bv.marked, bv.clear, bv.count⟩
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

theorem with_outstanding_self (u : TcpSpec.Tcb) {l : List TcpSpec.Sent} (h : u.outstanding = l) :
    { u with outstanding := l } = u := by
  rw [← h]

/-- The timeout after its head entry's flags are read: the backed-off TCB,
the retransmission, and the head marked. -/
theorem timeout_rest (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect}
    (mid : Mid W s a t [] fx) (ins : Inside a.choice n t)
    (room : fx.length + (TcpSpec.retransmitHead (backTcb t a.choice)).2.length ≤ 24)
    (scale : t.sendScale < 64)
    (count : ∀ x, t.outstanding.head? = some x → x.transmissions + 1 < 2 ^ 64)
    (mss : t.congestion.mss ≤ 65535)
    (repeated syn : Bool)
    (hrep : repeated = t.outstanding.head?.any (fun x => x.timeoutSent))
    (hsyn : syn = t.outstanding.head?.any (fun x => x.syn)) :
    ∃ s', (do
      let flight ← control.sub0 s.tcb.snd_next s.tcb.snd_una
      let tn ← fictionet_core.rtt.Tcp.new s.tcb.rtt_config
      let (rtt, _) := core.mem.replace s.tcb.rtt tn
      let t1 ← fictionet_core.rtt.Tcp.expire s.tcb.rtt_config rtt syn
      let i ← control.Tcb.rto { s.tcb with rtt := t1 }
      let «at» ← control.later s.tcb.now i
      let t2 ←
        control.Tcb.set_deadline { s.tcb with rtt := t1 } control.RETRANSMIT (some «at»)
      let c ← control.congestion_timeout s.tcb.congestion s.choice flight
      let i1 ←
        if repeated
        then ok s.tcb.congestion.ssthresh
        else control.chosen_threshold s.choice flight s.tcb.congestion.mss
      let sb ← send.Scoreboard.clear s.peer
      let self1 ←
        rules.TcpConnection.retransmit_head W.asRef W.asMut W.clone W.services
          {
            s
              with
              tcb :=
                {
                  t2
                    with
                    congestion := { c with ssthresh := i1 },
                    syn_retransmitted := (t2.syn_retransmitted || syn)
                },
              peer := sb
          }
      let o ← send.SentRing.front self1.sent
      match o with
      | none => ok self1
      | some first =>
        let sr ←
          send.SentRing.set self1.sent 0#usize { first with timeout_sent := true }
        ok { self1 with sent := sr }) = ok s' ∧
      Mid W s' a (markTcb (TcpSpec.retransmitHead (backTcb t a.choice)).1) []
        (fx ++ (TcpSpec.retransmitHead (backTcb t a.choice)).2) := by
  have b := mid.body
  have r := b.tcb
  have f := mid.frame
  have pos := ins.1.positions
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hmss : s.tcb.congestion.mss.val = t.congestion.mss := by
    rw [← r.congestion]; rfl
  -- The flight, the estimator backed off, the restarted timer.
  obtain ⟨flight, hflight, hflightv⟩ := TableProofs.ok_of_spec
    (sub0_spec s.tcb.snd_next s.tcb.snd_una)
  have hflight' : flight.val = (t.sndNext - t.sndUna).toNat := by rw [hflightv]; omega
  obtain ⟨tn, hnew, -⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_new_spec s.tcb.rtt_config r.rtt.valid)
  obtain ⟨t1, hexp, relt1⟩ := backoff_rel r.rtt syn
  obtain ⟨x, hrto, hxv⟩ := rto_of_rel (tc := { s.tcb with rtt := t1 }) relt1
  obtain ⟨at', hlater, hatv⟩ := later_spec s.tcb.now x
  obtain ⟨tt, hset, inv, rows⟩ := set_deadline_spec { s.tcb with rtt := t1 } r.table
    control.RETRANSMIT (by rw [retransmit_val]; omega) (some at')
  -- RFC 5681 section 3.1: the loss window and the threshold.
  obtain ⟨c, hct, hcv⟩ := TableProofs.ok_of_spec
    (congestion_timeout_spec s.tcb.congestion s.choice flight (by rw [hmss]; omega))
  obtain ⟨i1, hthr, hi1v⟩ : ∃ i1 : U64,
      (if repeated then ok s.tcb.congestion.ssthresh
        else control.chosen_threshold s.choice flight s.tcb.congestion.mss) = ok i1 ∧
      i1.val = if repeated then t.congestion.ssthresh
        else TcpSpec.chosenThreshold a.choice (t.sndNext - t.sndUna).toNat t.congestion.mss := by
    cases repeated
    · obtain ⟨y, hy, hyv, -⟩ := TableProofs.ok_of_spec
        (chosen_threshold_spec s.choice flight s.tcb.congestion.mss (by rw [hmss]; omega))
      refine ⟨y, by simp only [Bool.false_eq_true, ↓reduceIte, hy], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hyv, hflight', hmss, f.choice]
    · refine ⟨s.tcb.congestion.ssthresh, by simp only [↓reduceIte], ?_⟩
      simp only [↓reduceIte]
      rw [← r.congestion]
      rfl
  -- RFC 2018 section 5.1: the scoreboard is cleared.
  have bv := b.board
  obtain ⟨sb, hclear, hsw, hsc, hsz⟩ := board_clear_spec s.peer bv.words bv.count
  -- The engine's TCB against the backed-off spec TCB.
  have f63 : far = 2 ^ 63 := rfl
  have r' : TcbRel { s.tcb with
      rtt := t1, timers := tt, congestion := { c with ssthresh := i1 },
      syn_retransmitted := s.tcb.syn_retransmitted || syn } (backTcb t a.choice) :=
    { r with
      congestion := by
        show { cong c with ssthresh := i1.val } = _
        rw [hcv, r.congestion, hflight', hi1v, f.choice, hrep]
        rfl
      synRetransmitted := by
        show (s.tcb.syn_retransmitted || syn) = (t.synRetransmitted || _)
        rw [r.synRetransmitted, hsyn]
      table := inv
      pending := row_other rows (by rw [pending_val, retransmit_val]; decide) r.pending
      application := row_other rows (by rw [application_val, retransmit_val]; decide) r.application
      timeWait := row_other rows (by rw [time_wait_val, retransmit_val]; decide) r.timeWait
      retransmit := row_same rows (by
        show some at'.val = some (min (t.now + TcpSpec.boundRto t.rtt (2 * t.rtt.rto)) far)
        have hxv' : x.val = min (TcpSpec.boundRto t.rtt (2 * t.rtt.rto)) far := hxv
        rw [hatv, hxv', r.now]
        congr 1
        omega)
      ackDue := row_other rows (by rw [ack_due_val, retransmit_val]; decide) r.ackDue
      probe := row_other rows (by rw [probe_val, retransmit_val]; decide) r.probe
      override := row_other rows (by rw [override_val, retransmit_val]; decide) r.override
      keep := row_other rows (by rw [keep_val, retransmit_val]; decide) r.keep
      rtt := by have h := relt1; rw [hsyn] at h; exact h }
  have bv' : BoardView sb (backTcb t a.choice) :=
    board_clear_view hsw hsc hsz bv.span bv.una rfl
  have m1 := mid_backoff W mid a.choice _ r' sb bv'
  -- The retransmission of the head (RFC 6298 rule 5.4).
  obtain ⟨s2, hrh, m2⟩ := retransmit_head_mid W render m1 (backTcb_inside ins a.choice) room
    scale count
  -- The head is marked as sent by the timeout.
  have b2 := m2.body
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b2.send
  have hfront := front_spec s2.sent sv.head
  obtain ⟨-, SS, YY, DD, sideB⟩ := backTcb_inside ins a.choice
  have side2 := (TcpSpec.SendReach.retransmitHead_side _ sideB).1
  cases hu0 : (TcpSpec.retransmitHead (backTcb t a.choice)).1.outstanding with
  | nil =>
    have hre : ringEntries s2.sent = [] := by
      have h := sv.entries
      rw [hu0] at h
      exact List.forall₂_nil_right_iff.mp h
    refine ⟨s2, ?_, ?_⟩
    · simp only [hflight, bind_ok, hnew, core.mem.replace, uncurry_apply_pair, hexp, hrto, hlater, hset, hct,
        hthr, hclear, hrh, hfront, hre, List.head?_nil]
    · have hm : markTcb (TcpSpec.retransmitHead (backTcb t a.choice)).1 =
          (TcpSpec.retransmitHead (backTcb t a.choice)).1 := by
        unfold markTcb
        rw [hu0]
        exact with_outstanding_self _ hu0
      rw [hm]
      exact m2
  | cons x rest =>
    have sv1 : SentView s2.sent base text (x :: rest)
        (liveStamps (TcpSpec.retransmitHead (backTcb t a.choice)).1) := by rw [← hu0]; exact sv
    obtain ⟨ex, exs, exrel, -, hre⟩ := List.forall₂_cons_right_iff.mp sv1.entries
    have holds := side2.nonempty_holds (by rw [hu0]; exact List.cons_ne_nil _ _)
    have nd := ends_nodup sv (side2.chain holds)
    have hold : (ringEntries s2.sent)[(0#usize : Usize).val]? = some ex := by rw [hre]; rfl
    have xrel : SentRel base text { ex with timeout_sent := true } { x with timeoutSent := true } :=
      { exrel with timeoutSent := rfl }
    obtain ⟨q', hset2, -, -, hv⟩ := sent_set_spec s2.sent base text _ _ sv nd 0#usize ex hold
      { ex with timeout_sent := true } { x with timeoutSent := true } xrel rfl
    have hlive := live_head sv1 hre nd
    have v' : SentView q' base text ({ x with timeoutSent := true } :: rest)
        (liveStamps (TcpSpec.retransmitHead (backTcb t a.choice)).1) := by
      have h0 : (TcpSpec.retransmitHead (backTcb t a.choice)).1.outstanding.set
          (0#usize : Usize).val { x with timeoutSent := true } =
          { x with timeoutSent := true } :: rest := by
        rw [hu0]; rfl
      rw [h0] at hv
      refine SentView.relive hv (fun h => ?_) sv.keyed
      rw [hlive h, List.mem_append, List.mem_append, or_comm]
      exact Iff.rfl
    have m3 := mid_queue W m2 rv hu hu2 htext shape ({ x with timeoutSent := true } :: rest) q' v'
      (by rw [hu0]; rfl) (by have h := shape.packed; rw [hu0] at h; exact h)
    refine ⟨{ s2 with sent := q' }, ?_, ?_⟩
    · simp only [hflight, bind_ok, hnew, core.mem.replace, uncurry_apply_pair, hexp, hrto, hlater, hset, hct,
        hthr, hclear, hrh, hfront, hre, List.head?_cons, hset2]
    · have hm : markTcb (TcpSpec.retransmitHead (backTcb t a.choice)).1 =
          { (TcpSpec.retransmitHead (backTcb t a.choice)).1 with
            outstanding := { x with timeoutSent := true } :: rest } := by
        unfold markTcb
        rw [hu0]
        rfl
      rw [hm]
      exact m3

/-- RFC 6298 rules 5.4 to 5.7 and RFC 5681 section 3.1: `timeout` is the
retransmission arm of `TcpSpec.poll`, in the middle of an event, under the
conditions that select the arm, over T5's `RenderContract`.

Three premises beyond `TimeoutContract`, the named bounds T0 ruled on at
03:40: the send scale below 64 and the head's transmission count (both for
`retransmit_head_mid`), and the segment size at most 65535 (TS, Carried),
which the loss window's arithmetic reads. -/
theorem timeout_mid (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect}
    (mid : Mid W s a t [] fx) (ins : Inside a.choice n t)
    (h0 : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (h1 : TcpSpec.due t.now t.applicationDeadline = false)
    (h2 : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (h3 : ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true))
    (h4 : TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext)
    (room : fx.length + (TcpSpec.poll t a.choice).2.length ≤ 24)
    (scale : t.sendScale < 64)
    (count : ∀ x, t.outstanding.head? = some x → x.transmissions + 1 < 2 ^ 64)
    (mss : t.congestion.mss ≤ 65535) :
    ∃ s', rules.TcpConnection.timeout W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t a.choice).1 [] (fx ++ (TcpSpec.poll t a.choice).2) := by
  have hc : a.choice.clearRtt = false := by rw [← mid.frame.choice]; rfl
  rw [poll_timeout t a.choice h0 h1 h2 h3 h4 hc] at room ⊢
  obtain ⟨base0, text0, -, sv, -⟩ := mid.body.send
  have hfront := front_spec s.sent sv.head
  cases hout : t.outstanding with
  | nil =>
    have hre : ringEntries s.sent = [] := by
      have h := sv.entries
      rw [hout] at h
      exact List.forall₂_nil_right_iff.mp h
    obtain ⟨s', heq, m'⟩ := timeout_rest W render mid ins room scale count mss false false
      (by rw [hout]; rfl) (by rw [hout]; rfl)
    refine ⟨s', ?_, m'⟩
    unfold rules.TcpConnection.timeout
    simp only [hfront, hre, List.head?_nil, bind_ok, uncurry_apply_pair]
    exact heq
  | cons sp rest =>
    have h := sv.entries
    rw [hout] at h
    obtain ⟨e, es, erel, -, hre⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨s', heq, m'⟩ := timeout_rest W render mid ins room scale count mss e.timeout_sent e.syn
      (by rw [hout, erel.timeoutSent]; rfl) (by rw [hout, erel.syn]; rfl)
    refine ⟨s', ?_, m'⟩
    unfold rules.TcpConnection.timeout
    simp only [hfront, hre, List.head?_cons, bind_ok, uncurry_apply_pair]
    exact heq

/-! ## The contracts, over `render_of` -/

/-- The head's count of transmissions plus one fits the u64 word when the
words fit (`Tcb.WordsFit`). -/
theorem head_count_of_fit {t : TcpSpec.Tcb} (words : t.WordsFit) :
    ∀ x, t.outstanding.head? = some x → x.transmissions + 1 < 2 ^ 64 := by
  intro x hx
  have := words.2.2.2.2.2.2.2 x hx
  omega

/-- `RetransmitHeadContract`, word for word, with `render_of` (unit T5) as
the render. SND.WND.SCALE at most 14 (RFC 7323 section 2.3) is
`Tcb.ScaleWord` in `Tcb.Carried`; the head's count of transmissions fits
its word (`Tcb.WordsFit`). -/
theorem retransmit_head_of (W : World B S) :
    RetransmitHeadContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid ins words room
  have sc : t.sendScale ≤ 14 := ins.1.scaleWord
  exact retransmit_head_mid W (render_of W) mid ins room (by omega) (head_count_of_fit words)

/-- `TimeoutContract`, word for word, with `render_of` (unit T5) as the
render. The send scale and the congestion MSS a 16-bit value come from
`Tcb.Carried` (`Tcb.ScaleWord`, `Tcb.SendOut`); the head's count of
transmissions from `Tcb.WordsNear`. -/
theorem timeout_of (W : World B S) :
    TimeoutContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid ins words h0 h1 h2 h3 h4 room
  have sc : t.sendScale ≤ 14 := ins.1.scaleWord
  exact timeout_mid W (render_of W) mid ins h0 h1 h2 h3 h4 room (by omega)
    (head_count_of_fit words.fit) ins.1.sendFacts.1.1.1

#print axioms retransmitHead_cons
#print axioms splitHead_flat
#print axioms packed_splitHead
#print axioms live_head
#print axioms mid_resent
#print axioms retransmit_finish
#print axioms retransmit_head_mid
#print axioms poll_timeout
#print axioms backTcb_inside
#print axioms mid_backoff
#print axioms mid_queue
#print axioms timeout_rest
#print axioms timeout_mid
#print axioms retransmit_head_of
#print axioms timeout_of

end TcpEngineRefines
