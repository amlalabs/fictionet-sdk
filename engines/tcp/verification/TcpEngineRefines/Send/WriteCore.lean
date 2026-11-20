import TcpEngineRefines.Send.Write
import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.Clip

/-! # The SEND call (`.write`), both sides

RFC 9293 section 3.10.2 (SEND) against `TcpSpec.stepCore`'s `.write`:
LISTEN and PENDING answer "unspecified"; a state that does not accept
text, or a connection whose close is queued, answers "connection does not
exist" in CLOSED and "connection closing" otherwise; an empty write
answers "ok", or "invalid" when urgent; a write past the send buffer
(RFC 9293 section 3.9.1.2) answers "insufficient resources"; otherwise
the text is queued after the unsent text, and an urgent write moves the
urgent pointer to its end (RFC 9293 section 3.8.5, RFC 6093).

`write_core` is in the shape of every event core: from `Mid W s a t [] []`
the translated `command_core` returns the spec's refresh flag and an
engine in `Mid` with the spec's TCB and effects. Every branch is covered:
the four answers through `answer_core`, the taken write through
`push_spec`, `write_fits` and `write_mid` (the view of the pushed ranges,
`sentView_append` for the queue's text, and the urgent pointer).

Premises beyond `Mid`, each a fact about reachable states that the
relation does not carry yet (posted for fork A's position field):
- `side`: `SendReach.Side` (the spec's send-side invariant; it bounds the
  queue's text by the octets in flight);
- `cap`: `t.sendCapacity < 2^40` (`valid`'s bound);
- `pos`: `t.sndNext + t.sendCapacity < 2^64` (the urgent pointer's sum);
- `formed`: the write's `Octets` value lies inside its buffer (review
  finding 5: the Lean type admits values core's API never builds).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `control::writable` is the spec's. -/
theorem writable_spec (x : types.State) :
    control.writable x = ok (TcpSpec.writable (state x)) := by
  cases x <;> rfl

/-- Text appended after the retained text leaves every entry's text. -/
theorem sentView_append {SENT : Usize} {q : send.SentRing SENT} {base : Int}
    {text : List UInt8} {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (view : SentView q base text out live) (extra : List UInt8) :
    SentView q base (text ++ extra) out live := by
  refine { view with entries := ?_ }
  apply List.Forall₂.imp _ view.entries
  intro e s h
  refine { h with data := ?_ }
  have hd := h.data
  have hl := h.len
  set k := ((textStart e : Int) - base).toNat
  have hle : e.len.val ≤ (text.drop k).length := by
    have : (List.take e.len.val (List.drop k text)).length = e.len.val := by
      rw [← hd, ← hl]
    rw [List.length_take] at this
    omega
  rw [hd, List.drop_append, List.take_append_of_le_length hle]

/-- The spec TCB after a taken SEND (RFC 9293 section 3.10.2): the text after
the unsent text; an urgent write moves the urgent pointer to its end. -/
def writeTcb (t : TcpSpec.Tcb) (bytes : List UInt8) (urgent : Bool) : TcpSpec.Tcb :=
  { t with unsent := t.unsent ++ bytes,
           sndUp := if urgent then some (t.sndNext + t.unsent.length + bytes.length) else t.sndUp }

/-- An answer that changes nothing but the staged effects. -/
theorem answer_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (n : types.Notice B) :
    ∃ s', rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s n = ok s' ∧
      Mid W s' a t [] [notice W.view n] := by
  obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice n) (by simp) (by simp)
  exact ⟨s', by simp only [rules.TcpConnection.tell, hp], m⟩

/-- A taken write: the engine with the pushed ranges, the larger unsent
count and the urgent pointer `o` is `Mid` at the spec TCB with the text
appended to `unsent` and urgent pointer `up`. -/
theorem write_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (base : Int) (text : List UInt8)
    (sv : SentView s.sent base text t.outstanding (liveStamps t))
    (hu : s.unsent.val = t.unsent.length)
    (htext : text = t.outstanding.flatMap (·.data) ++ t.unsent)
    (cur : SendShape base text t) (opened : ¬ t.closeQueued = true)
    (r1 : send.Ranges B SLOTS) (bytes : List UInt8) (rv1 : RangesView W r1 base (text ++ bytes))
    (hglen : r1.gather.val.length = s.ranges.gather.val.length)
    (u : U64) (hu1 : u.val = s.unsent.val + bytes.length)
    (o : Option U64) (up : Option Int) (hup : ∀ p, up = some p ↔ ∃ x, o = some x ∧ spos x p) :
    Mid W { s with tcb := { s.tcb with snd_up := o }, unsent := u, ranges := r1 } a
      { t with unsent := t.unsent ++ bytes, sndUp := up } [] [] := by
  have b := mid.body
  have w0 := b.window
  have q := b.board
  have ob := mid.outlets
  have f := mid.frame
  have hflat : (t.outstanding.flatMap (·.data)).length + (t.unsent.length + bytes.length) -
      (t.unsent.length + bytes.length) = (t.outstanding.flatMap (·.data)).length := by omega
  exact
    { body :=
        { tcb := { b.tcb with sndUp := hup }
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text ++ bytes, rv1, sentView_append sv bytes,
            by show u.val = (t.unsent ++ bytes).length; rw [hu1, hu, List.length_append],
            by
              show t.unsent ++ bytes = (text ++ bytes).drop ((text ++ bytes).length - u.val)
              rw [htext, hu1, hu]
              simp only [List.length_append, List.append_assoc]
              rw [hflat, List.drop_left],
            by show text ++ bytes = t.outstanding.flatMap (·.data) ++ (t.unsent ++ bytes)
               rw [htext, List.append_assoc],
            { cursor := fun holds => by
                have c := cur.cursor holds
                simp only [List.length_append, Nat.cast_add] at c ⊢
                omega
              packed := cur.packed
              -- A SEND is taken only before a CLOSE, so no FIN has been sent.
              fin := fun h => absurd (cur.fin h).1 opened
              quiet := cur.quiet }⟩
          gather := by rw [hglen]; exact b.gather
          board := ⟨q.words, q.span, q.una, q.marked, q.clear, q.count⟩
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          recvFits := b.recvFits
          sackFits := b.sackFits
          clock := b.clock }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- RFC 9293 section 3.10.2, SEND, both sides. -/
theorem write_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (data : byte_stream.octets.Octets B) (urgent : Bool) (formed : Formed W.view data)
    {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t)
    (cap : t.sendCapacity < 2 ^ 40) (pos : t.sndNext + t.sendCapacity < 2 ^ 64) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.Write data urgent) =
        ok ((TcpSpec.stepCore t c (.write (range W.view data) urgent)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.write (range W.view data) urgent)).1
        (TcpSpec.releasedBy t c (.write (range W.view data) urgent))
        (TcpSpec.stepCore t c (.write (range W.view data) urgent)).2.1 := by
  have r := mid.body.tcb
  have hn := octets_normalize_formed W data formed
  have hL : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Listen =
      ok (decide (t.state = .listen)) := state_is r.state
  have hP : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Pending =
      ok (decide (t.state = .pending)) := state_is r.state
  have hC : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Closed =
      ok (decide (t.state = .closed)) := state_is r.state
  have hw : control.writable s.tcb.state = ok (TcpSpec.writable t.state) := by
    rw [writable_spec, r.state]
  have hcq : s.tcb.close_queued = t.closeQueued := r.closeQueued
  have hbytes : (range W.view data).bytes = octets W.view data := rfl
  by_cases h1 : t.state = .listen ∨ t.state = .pending
  · obtain ⟨s', hp, m⟩ := answer_core W mid (.Error .Unspecified)
    have hb : (decide (t.state = .listen) || decide (t.state = .pending)) = true := by
      simpa using h1
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, hn, rules.TcpConnection.write, hL, hP, bind_ok, hb, ↓reduceIte,
        rules.TcpConnection.fail, hp, TcpSpec.stepCore, h1]
    · simp only [TcpSpec.stepCore, h1, ↓reduceIte, TcpSpec.releasedBy]
      exact m
  have hb : (decide (t.state = .listen) || decide (t.state = .pending)) = false := by
    simpa using h1
  have refuse : ∀ e : types.Error, (TcpSpec.writable t.state = false ∨ t.closeQueued = true) →
      e = (if t.state = .closed then .Nonexistent else .Closing) →
      ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.Write data urgent) =
        ok ((TcpSpec.stepCore t c (.write (range W.view data) urgent)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.write (range W.view data) urgent)).1
        (TcpSpec.releasedBy t c (.write (range W.view data) urgent))
        (TcpSpec.stepCore t c (.write (range W.view data) urgent)).2.1 := by
    intro e hno he
    obtain ⟨s', hp, m⟩ := answer_core W mid (.Error e)
    have hspec : ¬ (TcpSpec.writable t.state = true ∧ ¬ t.closeQueued = true) := by
      rcases hno with h | h <;> simp [h]
    refine ⟨s', ?_, ?_⟩
    · rcases hno with h | h
      · by_cases hc : t.state = .closed
        · simp only [hc, ↓reduceIte] at he
          subst he
          simp_all [rules.TcpConnection.command_core, rules.TcpConnection.write, rules.TcpConnection.fail, TcpSpec.stepCore]
        · simp only [hc, ↓reduceIte] at he
          subst he
          simp_all [rules.TcpConnection.command_core, rules.TcpConnection.write, rules.TcpConnection.fail, TcpSpec.stepCore]
      · by_cases hc : t.state = .closed
        · simp only [hc, ↓reduceIte] at he
          subst he
          simp_all [rules.TcpConnection.command_core, rules.TcpConnection.write, rules.TcpConnection.fail, TcpSpec.stepCore]
        · simp only [hc, ↓reduceIte] at he
          subst he
          simp_all [rules.TcpConnection.command_core, rules.TcpConnection.write, rules.TcpConnection.fail, TcpSpec.stepCore]
    · have hst : TcpSpec.stepCore t c (.write (range W.view data) urgent) =
          (t, [.error (if t.state = .closed then .nonexistent else .closing)], false) := by
        simp only [TcpSpec.stepCore, h1, ↓reduceIte, hspec]
      rw [hst]
      subst he
      by_cases hc : t.state = .closed
      · simp only [hc, ↓reduceIte] at m ⊢; exact m
      · simp only [hc, ↓reduceIte] at m ⊢; exact m
  rcases Bool.eq_false_or_eq_true (TcpSpec.writable t.state) with hwr | hwr
  swap
  · exact refuse _ (Or.inl hwr) rfl
  rcases Bool.eq_false_or_eq_true t.closeQueued with hq | hq
  · exact refuse _ (Or.inr hq) rfl
  -- The state takes text.
  have hlenv : (OctetsProofs.length data).val = (octets W.view data).length :=
    formed_length W.view data formed
  have hcast := wide (OctetsProofs.length data)
  have hspecw : (TcpSpec.writable t.state = true ∧ ¬ t.closeQueued = true) := by
    simp [hwr, hq]
  have hspecw' : (TcpSpec.writable t.state = true ∧ ¬ t.closeQueued = true) ↔ True :=
    iff_true_intro hspecw
  by_cases hz : octets W.view data = []
  · have h0 : UScalar.cast .U64 (OctetsProofs.length data) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [hcast, hlenv, hz]; rfl)
    cases urgent
    · obtain ⟨s', hp, m⟩ := answer_core W mid .Ok
      have hst : TcpSpec.stepCore t c (.write (range W.view data) false) = (t, [.ok], false) := by
        simp only [TcpSpec.stepCore, h1, hspecw', hbytes, hz, Bool.false_eq_true,
          and_false, ↓reduceIte]
      refine ⟨s', ?_, ?_⟩
      · rw [hst]
        simp [rules.TcpConnection.command_core, hn, rules.TcpConnection.write, hL, hP, hw, hcq, hwr, hq, h1,
          OctetsProofs.len_spec, h0, hp, lift]
      · rw [hst]; exact m
    · obtain ⟨s', hp, m⟩ := answer_core W mid (.Error .Invalid)
      have hst : TcpSpec.stepCore t c (.write (range W.view data) true) =
          (t, [.error .invalid], false) := by
        simp [TcpSpec.stepCore, h1, hwr, hq, hbytes, hz]
      refine ⟨s', ?_, ?_⟩
      · rw [hst]
        simp [rules.TcpConnection.command_core, hn, rules.TcpConnection.write, hL, hP, hw, hcq, hwr, hq, h1,
          OctetsProofs.len_spec, h0, hp, lift, rules.TcpConnection.fail]
      · rw [hst]; exact m
  -- A nonempty write: the guard, then the push.
  have hL0 : 0 < (octets W.view data).length := List.length_pos_iff.mpr hz
  have hne : ¬ (UScalar.cast .U64 (OctetsProofs.length data) = 0#u64) := by
    intro h
    have h' : (UScalar.cast .U64 (OctetsProofs.length data)).val = 0 := by rw [h]; rfl
    rw [hcast, hlenv] at h'; omega
  have b := mid.body
  obtain ⟨base, text, rv, sv, hu, hu2, htext, cur⟩ := b.send
  have hsc : s.tcb.send_capacity.val = t.sendCapacity := r.sendCapacity
  have hroom := side.room
  have hcapS := side.capacity
  have hfl := side.flight
  have hdl := TcpSpec.SendReach.dataCells_le_seqCells t.outstanding
  have hna : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hua : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  obtain ⟨fl, hfl1, hflv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.snd_next s.tcb.snd_una)
  have hflv' : fl.val = (t.sndNext - t.sndUna).toNat := by rw [hflv]; omega
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := s.unsent) (y := fl) (by
      rw [hu, hflv', U64.max_eq]; omega))
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.send_capacity i1)
  have hguard : (UScalar.cast .U64 (OctetsProofs.length data) > i2) ↔
      ¬ (t.unsent.length + (t.sndNext - t.sndUna).toNat + (octets W.view data).length ≤
        t.sendCapacity) := by
    show i2.val < (UScalar.cast .U64 (OctetsProofs.length data)).val ↔ _
    rw [hi2v, hcast, hlenv, hsc, hi1v, hu, hflv']
    omega
  have hcore : ∀ (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
      rules.TcpConnection.write W.asRef W.asMut W.clone W.services s data urgent = ok s1 →
      rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.Write data urgent) =
        ok (false, s1) := by
    intro s1 h
    simp only [rules.TcpConnection.command_core, hn, h, bind_ok]
  have hcond : (TcpSpec.writable t.state && decide ¬ (s.tcb.close_queued = true)) = true := by
    simp [hwr, hcq, hq]
  by_cases hbig : UScalar.cast .U64 (OctetsProofs.length data) > i2
  · obtain ⟨s', hp, m⟩ := answer_core W mid (.Error .Resources)
    have hst : TcpSpec.stepCore t c (.write (range W.view data) urgent) =
        (t, [.error .resources], false) := by
      simp only [TcpSpec.stepCore, h1, hspecw', hbytes, hz, ↓reduceIte, false_and,
        hguard.mp hbig]
    refine ⟨s', ?_, ?_⟩
    · rw [hst]; apply hcore
      simp only [rules.TcpConnection.write, hL, hP, bind_ok, hb, hw, hcond, Bool.false_eq_true,
        ↓reduceIte, OctetsProofs.len_spec, lift, hne, hfl1, hi1, hi2, hbig, rules.TcpConnection.fail, hp]
    · rw [hst]; exact m
  -- Taken: the push succeeds (Astra 14:41 TCP-H1) and the text is queued.
  have hfits : t.unsent.length + (t.sndNext - t.sndUna).toNat + (octets W.view data).length ≤
      t.sendCapacity := by
    by_contra h; exact hbig (hguard.mpr h)
  have holds : TcpSpec.holdsSequence t.state = true := by
    revert hwr; cases t.state <;> simp [TcpSpec.writable, TcpSpec.holdsSequence]
  obtain ⟨takes, hbnd⟩ := write_fits W s t b (side.chain holds) _ hfits
  obtain ⟨res, r1, hpush, hglen, hiff, hok, -⟩ := push_spec W s.ranges base text rv data formed hbnd
  have hres : res = .Ok () := hiff.mpr takes
  subst hres
  have rv1 := hok rfl
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := s.unsent) (y := UScalar.cast .U64 (OctetsProofs.length data)) (by
      rw [hu, hcast, hlenv, U64.max_eq]; omega))
  have hi3' : i3.val = s.unsent.val + (octets W.view data).length := by rw [hi3v, hcast, hlenv]
  have hstep : TcpSpec.stepCore t c (.write (range W.view data) urgent) =
      (writeTcb t (octets W.view data) urgent, [], false) := by
    simp only [TcpSpec.stepCore, h1, hspecw', hbytes, hz, ↓reduceIte, false_and, hfits]
    rfl
  rw [hstep]
  unfold writeTcb
  cases urgent
  · have m := write_mid W mid base text sv hu htext cur hspecw.2 r1 _ rv1 hglen i3 hi3' s.tcb.snd_up t.sndUp
      r.sndUp
    refine ⟨_, ?_, m⟩
    apply hcore
    simp only [rules.TcpConnection.write, hL, hP, bind_ok, hb, hw, hcond, Bool.false_eq_true,
      ↓reduceIte, OctetsProofs.len_spec, lift, hne, hfl1, hi1, hi2, hbig, hpush, hi3]
    rfl
  · obtain ⟨x3, hx3, hx3v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := s.tcb.snd_next) (y := s.unsent) (by
        rw [hu, U64.max_eq]; omega))
    obtain ⟨x4, hx4, hx4v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := x3) (y := UScalar.cast .U64 (OctetsProofs.length data)) (by
        rw [hx3v, hu, hcast, hlenv, U64.max_eq]; omega))
    have hup : ∀ p, (some (t.sndNext + t.unsent.length + (octets W.view data).length) : Option Int)
        = some p ↔ ∃ x, some x4 = some x ∧ spos x p := by
      intro p
      simp only [Option.some.injEq, exists_eq_left', spos]
      rw [hx4v, hx3v, hcast, hlenv, hu]
      push_cast
      constructor <;> intro h <;> omega
    have m := write_mid W mid base text sv hu htext cur hspecw.2 r1 _ rv1 hglen i3 hi3' (some x4) _ hup
    refine ⟨_, ?_, m⟩
    apply hcore
    simp only [rules.TcpConnection.write, hL, hP, bind_ok, hb, hw, hcond, Bool.false_eq_true,
      ↓reduceIte, OctetsProofs.len_spec, lift, hne, hfl1, hi1, hi2, hbig, hpush, hi3, hx3, hx4]
    rfl

#print axioms writable_spec
#print axioms sentView_append
#print axioms write_mid
#print axioms write_core

end TcpEngineRefines
