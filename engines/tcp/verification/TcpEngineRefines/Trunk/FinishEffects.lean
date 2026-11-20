import TcpEngineRefines.FinishScan
import TcpEngineRefines.QueueSegment
import TcpEngineRefines.Send.Record
import TcpEngineRefines.Trunk.FinishSegment
import TcpEngineSpec.SackHistory
import TcpEngineSpec.Decorate

/-! # `finish_effects`: the release and staged loops

RFC 9293 sections 3.8.6.3 and 3.10.7.4, RFC 7323, RFC 2018 and RFC 3168
section 6.1 (`TcpSpec.finishEffects`), then `TcpSpec.enqueue`. The
translated `finish_effects` scans the staged effects for a segment that
carries an ACK with text, SYN or FIN (FinishScan.lean), then runs two loops:

- the release loop (`finish_effects_loop1`): each deferred segment the batch
  end released is decorated and recorded (`finish_segment`, one step of the
  spec's fold, `TcpSpec.finishStep`) and handed to IP (`queue_segment`, one
  step of `enqueue`);
- the staged loop (`finish_effects_loop2`): each staged effect in order; a
  segment as in the release loop unless it is a bare ACK the piggyback scan
  made redundant, every other effect to its queue.

Each loop is proved against the spec's fold over the same effects, both
sides: the engine after it is related (`Body`) to the TCB the fold reaches,
IP's queue holds `enqueue`'s send requests for the decorated segments, the
application's queue the notices, and the `acked` the Rust returns is
`finalize`'s `acked` (`TcpSpec.carriesAck`) of the effects the fold emitted.

One segment's step is T1's `finish_segment_spec`, taken here as the
hypothesis `FinishSegmentSpec` (its statement, word for word) until the
contracts file names it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The spec side -/

/-- The fields of the TCB that `finishEffects`'s fold leaves as they were and
that the loops read: the receive side `decorate` reads, the send side
`record_segment` and `enqueue` read, and the IP settings `enqueue` copies. -/
structure FoldKeeps (t u : TcpSpec.Tcb) : Prop where
  held : u.held = t.held
  rcvNext : u.rcvNext = t.rcvNext
  rcvWindow : u.rcvWindow = t.rcvWindow
  receiveScale : u.receiveScale = t.receiveScale
  outstanding : u.outstanding = t.outstanding
  sndUna : u.sndUna = t.sndUna
  sndNext : u.sndNext = t.sndNext
  sndWindow : u.sndWindow = t.sndWindow
  sendCapacity : u.sendCapacity = t.sendCapacity
  diffserv : u.diffserv = t.diffserv
  ttl : u.ttl = t.ttl
  sourceRoute : u.sourceRoute = t.sourceRoute
  ecnActive : u.ecnActive = t.ecnActive
  pathMtu : u.pathMtu = t.pathMtu

theorem FoldKeeps.refl (t : TcpSpec.Tcb) : FoldKeeps t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording a segment keeps the fields. -/
theorem FoldKeeps.record {t u : TcpSpec.Tcb} (k : FoldKeeps t u) (p : TcpSpec.Segment) :
    FoldKeeps t (TcpSpec.recordSegment u p) :=
  ⟨k.held, k.rcvNext, k.rcvWindow, k.receiveScale, k.outstanding, k.sndUna, k.sndNext,
    k.sndWindow, k.sendCapacity, k.diffserv, k.ttl, k.sourceRoute, k.ecnActive, k.pathMtu⟩

/-- `enqueue`'s send request reads only kept fields of the TCB after the step. -/
theorem packetOf_keeps {t u : TcpSpec.Tcb} (k : FoldKeeps t u) (pair : TcpSpec.SocketPair)
    (before : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    packetOf pair before u p = packetOf pair before t p := by
  unfold packetOf TcpSpec.newData
  rw [k.diffserv, k.ttl, k.sourceRoute, k.ecnActive, k.outstanding, k.pathMtu]

/-- What `enqueue` gives IP for one effect, with `t` the TCB after the step and
`before` the one before it. -/
def ipOf (pair : TcpSpec.SocketPair) (before t : TcpSpec.Tcb) :
    TcpSpec.Effect → List TcpSpec.IpOutput
  | .segment p => [packetOf pair before t p]
  | e => TcpSpec.plainIp pair e

/-- The timestamp state one step of the fold decorates a raw segment with
(RFC 7323 section 5.2): the state before the event for a reset outside the
synchronized states, else the current one. -/
def wireOf (before u : TcpSpec.Tcb) (raw : TcpSpec.Segment) : TcpSpec.Tcb :=
  if raw.rst && !TcpSpec.holdsSequence u.state then
    { u with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
  else u

theorem wireOf_rcvNext (before u : TcpSpec.Tcb) (raw : TcpSpec.Segment) :
    (wireOf before u raw).rcvNext = u.rcvNext := by
  unfold wireOf; split <;> rfl

theorem wireOf_rcvWindow (before u : TcpSpec.Tcb) (raw : TcpSpec.Segment) :
    (wireOf before u raw).rcvWindow = u.rcvWindow := by
  unfold wireOf; split <;> rfl

theorem wireOf_receiveScale (before u : TcpSpec.Tcb) (raw : TcpSpec.Segment) :
    (wireOf before u raw).receiveScale = u.receiveScale := by
  unfold wireOf; split <;> rfl

/-- One step of the fold over a segment: `decorate` with `wireOf`, then
`recordSegment`. -/
theorem finishStep_segment (before u : TcpSpec.Tcb) (acc : List TcpSpec.Effect)
    (raw : TcpSpec.Segment) :
    TcpSpec.finishStep before (u, acc) (.segment raw) =
      (TcpSpec.recordSegment u (TcpSpec.decorate before (wireOf before u raw) raw),
        acc ++ [.segment (TcpSpec.decorate before (wireOf before u raw) raw)]) := rfl

/-- `decorate` writes the ACK and window of its first step and keeps the
ACK, RST and SYN flags. -/
theorem decorate_head (before w : TcpSpec.Tcb) (raw : TcpSpec.Segment) :
    (TcpSpec.decorate before w raw).header.ack = (TcpSpec.decorateHeader w raw).header.ack ∧
      (TcpSpec.decorate before w raw).header.window =
        (TcpSpec.decorateHeader w raw).header.window ∧
      (TcpSpec.decorate before w raw).header.flags.ack = raw.header.flags.ack ∧
      (TcpSpec.decorate before w raw).header.flags.rst = raw.header.flags.rst ∧
      (TcpSpec.decorate before w raw).header.flags.syn = raw.header.flags.syn := by
  rw [TcpSpec.decorate_split]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · show (TcpSpec.decorateHeader w raw).header.flags.ack = _
    unfold TcpSpec.decorateHeader; split <;> rfl
  · show (TcpSpec.decorateHeader w raw).header.flags.rst = _
    unfold TcpSpec.decorateHeader; split <;> rfl
  · show (TcpSpec.decorateHeader w raw).header.flags.syn = _
    unfold TcpSpec.decorateHeader; split <;> rfl

theorem ack_isSome (p : TcpSpec.Segment) : p.ack.isSome = p.header.flags.ack := by
  unfold TcpSpec.Segment.ack; cases p.header.flags.ack <;> rfl

/-- RFC 9293 section 3.8.6.3 (`finalize`'s `acked`): a decorated segment
carries the current acknowledgment exactly when it has ACK and not RST. -/
theorem carriesAck_decorate (before w : TcpSpec.Tcb) (raw : TcpSpec.Segment) :
    TcpSpec.carriesAck w.rcvNext (.segment (TcpSpec.decorate before w raw)) =
      ((TcpSpec.decorate before w raw).header.flags.ack &&
        !(TcpSpec.decorate before w raw).header.flags.rst) := by
  obtain ⟨ha, -, hfa, hfr, -⟩ := decorate_head before w raw
  have ka := ack_isSome raw
  simp only [TcpSpec.carriesAck, TcpSpec.Segment.rst, TcpSpec.Segment.ack, hfa, hfr, ha]
  unfold TcpSpec.decorateHeader
  simp only [TcpSpec.Segment.rst, ka]
  cases raw.header.flags.ack <;> cases raw.header.flags.rst <;> simp

theorem advertised_scaled (t : TcpSpec.Tcb) :
    TcpSpec.advertised t * 2 ^ t.receiveScale ≤ t.rcvWindow := by
  unfold TcpSpec.advertised
  calc min 65535 (t.rcvWindow / 2 ^ t.receiveScale) * 2 ^ t.receiveScale
      ≤ (t.rcvWindow / 2 ^ t.receiveScale) * 2 ^ t.receiveScale :=
        Nat.mul_le_mul_right _ (min_le_right _ _)
    _ ≤ t.rcvWindow := Nat.div_mul_le_self _ _

/-- RFC 7323 section 2.4: the right edge a decorated segment announces is
at most RCV.NXT plus the receive window. -/
theorem record_right (before w u : TcpSpec.Tcb) (raw : TcpSpec.Segment)
    (rn : w.rcvNext = u.rcvNext) (rwn : w.rcvWindow = u.rcvWindow)
    (rs : w.receiveScale = u.receiveScale) :
    (TcpSpec.recordSegment u (TcpSpec.decorate before w raw)).maxRcvRight ≤
      max u.maxRcvRight (u.rcvNext + u.rcvWindow) := by
  obtain ⟨ha, hw, hfa, hfr, hfs⟩ := decorate_head before w raw
  generalize hp : TcpSpec.decorate before w raw = p at ha hw hfa hfr hfs
  simp only [TcpSpec.recordSegment, TcpSpec.Segment.rst]
  by_cases hr : p.header.flags.rst = true
  · simp only [hr, ↓reduceIte]; exact le_max_left _ _
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    unfold TcpSpec.Segment.ack
    by_cases hk : p.header.flags.ack = true
    · simp only [hk, ↓reduceIte, Option.map_some, Option.getD_some]
      have cond : (raw.ack.isSome && !raw.rst) = true := by
        rw [ack_isSome, TcpSpec.Segment.rst, ← hfa, ← hfr, hk]
        simpa using hr
      unfold TcpSpec.decorateHeader at ha hw
      simp only [cond, ↓reduceIte] at ha hw
      rw [ha, rn, TcpSpec.Stamps.lift_wire _ _ (by omega) (by omega)]
      have hsyn : p.syn = raw.syn := hfs
      have win : ((p.window * 2 ^ (if p.syn then 0 else u.receiveScale) : Nat) : Int) ≤ u.rcvWindow := by
        have hwv : p.window = (if raw.syn then min 65535 w.rcvWindow else TcpSpec.advertised w) := by
          unfold TcpSpec.Segment.window
          rw [hw, UInt16.toNat_ofNat']
          apply Nat.mod_eq_of_lt
          split
          · have := min_le_left 65535 w.rcvWindow; omega
          · have := min_le_left 65535 (w.rcvWindow / 2 ^ w.receiveScale)
            unfold TcpSpec.advertised; omega
        rw [hwv, hsyn]
        split
        · simp only [pow_zero, Nat.mul_one]
          have := min_le_right 65535 w.rcvWindow
          omega
        · have := advertised_scaled w
          rw [rs, rwn] at this
          exact_mod_cast this
      exact max_le_max le_rfl (by omega)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none,
        max_self]
      exact le_max_left _ _

/-- Recording a decorated segment never widens the honored window. -/
theorem honored_record (before w u : TcpSpec.Tcb) (raw : TcpSpec.Segment)
    (rn : w.rcvNext = u.rcvNext) (rwn : w.rcvWindow = u.rcvWindow)
    (rs : w.receiveScale = u.receiveScale) :
    TcpSpec.honoredWindow (TcpSpec.recordSegment u (TcpSpec.decorate before w raw)) ≤
      TcpSpec.honoredWindow u := by
  have h := record_right before w u raw rn rwn rs
  unfold TcpSpec.honoredWindow
  show max u.rcvWindow ((TcpSpec.recordSegment u (TcpSpec.decorate before w raw)).maxRcvRight -
    u.rcvNext).toNat ≤ max u.rcvWindow (u.maxRcvRight - u.rcvNext).toNat
  omega

/-! ## The engine side -/

/-- T1's `finish_segment_spec` (Trunk/FinishSegment.lean), its statement word
for word: on a raw segment the translated `finish_segment` is one step of
the fold, both sides. -/
def FinishSegmentSpec (W : World B S)
    (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) : Prop :=
  ∀ (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t before : TcpSpec.Tcb),
    Body W s t → W.Serves s.services → Positions t →
    (∀ e ∈ t.held, t.rcvNext < e.1) → (∀ h ∈ t.sackHistory, h.1 < h.2) →
    ∀ (lo hi : Int), TcpSpec.SendReach.Chain lo hi t.outstanding → t.sndUna ≤ lo →
    hi < 2 ^ 64 → t.sndNext < 2 ^ 63 →
    ∀ (base0 : Int) (text0 : List UInt8) (b : rules.Before), BeforeRel base0 text0 b before →
    ∀ (p : types.Segment B), Raw p → PayloadExact W.view p.payload →
    (segment W.view p).data.length < 2 ^ 33 →
    ((segment W.view p).rst = false → 0 < TcpSpec.segmentLength (segment W.view p) →
      2 ^ 32 ≤ t.sndNext) →
    ∃ tc sr p', rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services s b p =
        ok ({ s with tcb := tc, sent := sr }, p') ∧
      p'.payload = p.payload ∧
      (∀ fx, TcpSpec.finishStep before (t, fx) (.segment (segment W.view p)) =
        (TcpSpec.recordSegment t (segment W.view p'), fx ++ [.segment (segment W.view p')])) ∧
      Body W { s with tcb := tc, sent := sr } (TcpSpec.recordSegment t (segment W.view p'))

/-- T1's `finish_segment_spec` proves it. -/
theorem finishSegmentSpec_holds (W : World B S) :
    FinishSegmentSpec W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun _ _ _ body serves pos above hist _ _ chain hlo hhi high _ _ _ br p raw exact short sent =>
    finish_segment_spec W body serves pos above hist chain hlo hhi high br p raw exact short sent

/-- What a staged or released segment brings to `finish_segment` and
`queue_segment`: no SACK option yet, its text exact and below `2^33` octets,
and SND.NXT at least `2^32` if it has sequence space and is not a reset. -/
structure SegOk (W : World B S) (st : TcpSpec.Tcb) (p : types.Segment B) : Prop where
  raw : Raw p
  exact : PayloadExact W.view p.payload
  short : (segment W.view p).data.length < 2 ^ 33
  sent : (segment W.view p).rst = false → 0 < TcpSpec.segmentLength (segment W.view p) →
    2 ^ 32 ≤ st.sndNext

/-- A raw segment's view has no SACK option. -/
theorem raw_noSack (view : B → Slice U8) (p : types.Segment B) (raw : Raw p) :
    (segment view p).NoSack := by
  intro bs hm
  simp only [segment, options, raw.1, raw.2, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hm
  rcases hm with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> cases h

/-- The facts the loops read of the TCB the fold starts from. -/
structure Start (st : TcpSpec.Tcb) : Prop where
  pos : Positions st
  near : st.HeldNear
  chain : ∃ lo hi, TcpSpec.SendReach.Chain lo hi st.outstanding ∧ st.sndUna ≤ lo ∧ hi < 2 ^ 64
  high : st.sndNext < 2 ^ 63
  rise : st.outstanding.Pairwise (fun a b => a.start < b.start)
  mtu : st.pathMtu < 2 ^ 32
  probes : ∀ e ∈ st.outstanding, ∀ m, e.probeMtu = some m → m < 2 ^ 32

/-- The engine in the middle of the loops: related to the TCB `u` the fold
has reached from `st`. -/
structure Going (W : World B S) (st : TcpSpec.Tcb)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (u : TcpSpec.Tcb) : Prop where
  body : Body W s u
  serves : W.Serves s.services
  keeps : FoldKeeps st u
  honored : TcpSpec.honoredWindow u ≤ TcpSpec.honoredWindow st
  hist : u.HistOk

theorem Going.positions {W : World B S} {st u : TcpSpec.Tcb}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} (g : Going W st s u)
    (p : Positions st) : Positions u := by
  have k := g.keeps
  have hw := p.window
  have hg := g.honored
  exact ⟨by rw [k.rcvNext]; exact p.base, by rw [k.rcvNext]; exact p.rcvHigh, by omega,
    by rw [k.receiveScale]; exact p.scale, by rw [k.sendCapacity]; exact p.sendCapacity,
    by rw [k.sndNext, k.sendCapacity]; exact p.sendEnd, by rw [k.sndUna, k.sndWindow]; exact p.sendWindow,
    by rw [k.sndWindow]; exact p.peerWindow⟩

/-- `Body` reads neither output queue nor the staged effects. -/
theorem Body.outputs {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (b : Body W s t) (q : queue.Queue (types.IpOutput B) IPQ)
    (q1 : queue.Queue (types.Notice B) USERQ) (a : Array (Option (rules.Fx B)) 24#usize)
    (l : Usize) :
    Body W { s with ip := q, user := q1, fx := a, fx_len := l } t where
  tcb := b.tcb
  window := b.window
  send := b.send
  gather := b.gather
  board := b.board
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
  sackFits := b.sackFits

theorem Body.outlets {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (b : Body W s t) (q : queue.Queue (types.IpOutput B) IPQ)
    (q1 : queue.Queue (types.Notice B) USERQ) (a : Array (Option (rules.Fx B)) 24#usize) :
    Body W { s with ip := q, user := q1, fx := a } t :=
  b.outputs q q1 a s.fx_len

theorem Going.fxLen {W : World B S} {st u : TcpSpec.Tcb}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} (g : Going W st s u)
    (l : Usize) : Going W st { s with fx_len := l } u :=
  ⟨g.body.outputs s.ip s.user s.fx l, g.serves, g.keeps, g.honored, g.hist⟩

theorem Going.outlets {W : World B S} {st u : TcpSpec.Tcb}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} (g : Going W st s u)
    (q : queue.Queue (types.IpOutput B) IPQ) (q1 : queue.Queue (types.Notice B) USERQ)
    (a : Array (Option (rules.Fx B)) 24#usize) :
    Going W st { s with ip := q, user := q1, fx := a } u :=
  ⟨g.body.outlets q q1 a, g.serves, g.keeps, g.honored, g.hist⟩

/-- What the loops have handed the queues so far, against the effects the
fold has emitted (`acc`): IP's queue holds `ip0` then `enqueue`'s requests
for them, the application's `user0` then their notices, and `acked` is
`finalize`'s test over them. -/
structure Out (W : World B S) (t0 st : TcpSpec.Tcb) (ip0 : List TcpSpec.IpOutput)
    (user0 : List TcpSpec.Effect) (xs : List (types.IpOutput B)) (ys : List (types.Notice B))
    (acc : List TcpSpec.Effect) (acked : Bool) : Prop where
  ip : xs.map (ipOutput W.view W.pair) = ip0 ++ acc.flatMap (ipOf W.pair t0 st)
  user : ys.map (notice W.view) = user0 ++ acc.flatMap TcpSpec.plainUser
  acked : acked = acc.any (TcpSpec.carriesAck st.rcvNext)

theorem Out.segment {W : World B S} {t0 st : TcpSpec.Tcb} {ip0 : List TcpSpec.IpOutput}
    {user0 : List TcpSpec.Effect} {xs : List (types.IpOutput B)} {ys : List (types.Notice B)}
    {acc : List TcpSpec.Effect} {acked : Bool} (out : Out W t0 st ip0 user0 xs ys acc acked)
    (o : types.IpOutput B) (sp : TcpSpec.Segment)
    (ho : ipOutput W.view W.pair o = packetOf W.pair t0 st sp) :
    Out W t0 st ip0 user0 (xs ++ [o]) ys (acc ++ [.segment sp])
      (acked || TcpSpec.carriesAck st.rcvNext (.segment sp)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, out.ip]; simp [ipOf, ho]
  · rw [out.user]; simp [TcpSpec.plainUser]
  · rw [out.acked]; simp [List.any_append]

/-- One segment, in either loop: `finish_segment`, then `queue_segment`. The
fold steps, the engine stays related, IP's queue gets the spec's send
request, and the ACK test is `carriesAck` of the decorated segment. -/
theorem segment_step (W : World B S)
    {st t0 : TcpSpec.Tcb} (start : Start st) {base0 : Int} {text0 : List UInt8} {b : rules.Before}
    (br : BeforeRel base0 text0 b t0)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {u : TcpSpec.Tcb}
    (g : Going W st s u) {xs : List (types.IpOutput B)} (hip : QueueProofs.Holds s.ip xs)
    (room : xs.length < IPQ.val) (acc : List TcpSpec.Effect)
    (p : types.Segment B) (ok' : SegOk W st p) :
    ∃ tc sr p' q o,
      rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services s b p =
        ok ({ s with tcb := tc, sent := sr }, p') ∧
      rules.TcpConnection.queue_segment W.asRef W.asMut W.clone W.services { s with tcb := tc, sent := sr }
        b p' = ok { { s with tcb := tc, sent := sr } with ip := q } ∧
      (p'.flags.val.testBit 4 && !p'.flags.val.testBit 2) =
        TcpSpec.carriesAck st.rcvNext (.segment (segment W.view p')) ∧
      TcpSpec.finishStep t0 (u, acc) (.segment (segment W.view p)) =
        (TcpSpec.recordSegment u (segment W.view p'), acc ++ [.segment (segment W.view p')]) ∧
      Going W st { { s with tcb := tc, sent := sr } with ip := q }
        (TcpSpec.recordSegment u (segment W.view p')) ∧
      QueueProofs.Holds q (xs ++ [o]) ∧
      ipOutput W.view W.pair o = packetOf W.pair t0 st (segment W.view p') := by
  have k := g.keeps
  have pos := g.positions start.pos
  have above : ∀ e ∈ u.held, u.rcvNext < e.1 := by
    intro e he
    rw [k.held] at he
    rw [k.rcvNext]
    exact (start.near e he).1
  obtain ⟨lo, hi, chain, hlo, hhi⟩ := start.chain
  obtain ⟨tc, sr, p', hfin, hpl, hstep, body'⟩ := finishSegmentSpec_holds W s u t0 g.body g.serves pos above g.hist lo hi
    (by rw [k.outstanding]; exact chain) (by rw [k.sndUna]; exact hlo) hhi
    (by rw [k.sndNext]; exact start.high) base0 text0 b br p ok'.raw ok'.exact ok'.short
    (by rw [k.sndNext]; exact ok'.sent)
  -- The decorated segment is `decorate` with `wireOf`.
  have hdec : segment W.view p' =
      TcpSpec.decorate t0 (wireOf t0 u (segment W.view p)) (segment W.view p) := by
    have h1 := congrArg Prod.snd (hstep acc)
    rw [finishStep_segment] at h1
    simp only [List.append_cancel_left_eq, List.cons.injEq, and_true, TcpSpec.Effect.segment.injEq]
      at h1
    exact h1.symm
  have k' : FoldKeeps st (TcpSpec.recordSegment u (segment W.view p')) := k.record _
  have exact' : PayloadExact W.view p'.payload := by rw [hpl]; exact ok'.exact
  obtain ⟨base, text, -, sv, -⟩ := body'.send
  obtain ⟨q, o, hq, hq', ho⟩ := queue_segment_spec W { s with tcb := tc, sent := sr } body'.tcb br sv
    (by rw [k'.outstanding]; exact start.rise) hip room p' exact'
    (by rw [k'.pathMtu]; exact start.mtu) (by rw [k'.outstanding]; exact start.probes)
  refine ⟨tc, sr, p', q, o, hfin, hq, ?_, hstep acc, ?_, hq', ?_⟩
  · have hn : (wireOf t0 u (segment W.view p)).rcvNext = st.rcvNext := by
      rw [wireOf_rcvNext, k.rcvNext]
    rw [← hn, hdec, carriesAck_decorate, ← hdec]
    rfl
  · refine ⟨body'.outlets q s.user s.fx, g.serves, k', ?_, ?_⟩
    · rw [hdec]
      exact (honored_record _ _ _ _ (wireOf_rcvNext _ _ _) (wireOf_rcvWindow _ _ _)
        (wireOf_receiveScale _ _ _)).trans g.honored
    · have hf := (TcpSpec.finishFold_hist t0 st start.near (u, acc) (.segment (segment W.view p))
        (raw_noSack W.view p ok'.raw) k.held k.rcvNext g.hist).1
      have e : TcpSpec.Work.finishFold t0 (u, acc) (.segment (segment W.view p)) =
          TcpSpec.finishStep t0 (u, acc) (.segment (segment W.view p)) := rfl
      rw [e, hstep acc] at hf
      exact hf
  · rw [ho, packetOf_keeps k']


/-! ## The staged loop -/

/-- The staged loop's filter (`TcpSpec.finishEffects`'s `piggyback`): a bare
ACK is dropped once the scan found a segment that carries the ACK. -/
def keepFx (pg : Bool) (e : TcpSpec.Effect) : Bool := !(pg && TcpSpec.bareAck e)

/-- An effect that is not a segment is kept. -/
theorem keepFx_plain (view : B → Slice U8) (pg : Bool) (f : rules.Fx B) (pf : FxPlain f) :
    keepFx pg (effect view f) = true := by
  cases f with
  | Segment p => exact absurd rfl (pf p)
  | Notice n => cases n <;> simp [keepFx, effect, notice, TcpSpec.bareAck]
  | _ => simp [keepFx, effect, TcpSpec.bareAck]

/-- The fold passes an effect that is not a segment through. -/
theorem finishStep_plain (view : B → Slice U8) (before u : TcpSpec.Tcb) (acc : List TcpSpec.Effect)
    (f : rules.Fx B) (pf : FxPlain f) :
    TcpSpec.finishStep before (u, acc) (effect view f) = (u, acc ++ [effect view f]) := by
  cases f with
  | Segment p => exact absurd rfl (pf p)
  | Notice n => cases n <;> rfl
  | _ => rfl

theorem ipOf_plain (view : B → Slice U8) (pair : TcpSpec.SocketPair) (before t : TcpSpec.Tcb)
    (f : rules.Fx B) (pf : FxPlain f) :
    ipOf pair before t (effect view f) = (fxIp f).map (ipOutput view pair) := by
  rw [fxIp_view]
  cases f with
  | Segment p => exact absurd rfl (pf p)
  | Notice n => cases n <;> rfl
  | _ => rfl

theorem Out.plain {W : World B S} {t0 st : TcpSpec.Tcb} {ip0 : List TcpSpec.IpOutput}
    {user0 : List TcpSpec.Effect} {xs : List (types.IpOutput B)} {ys : List (types.Notice B)}
    {acc : List TcpSpec.Effect} {acked : Bool} (out : Out W t0 st ip0 user0 xs ys acc acked)
    (f : rules.Fx B) (pf : FxPlain f) :
    Out W t0 st ip0 user0 (xs ++ fxIp f) (ys ++ fxUser f) (acc ++ [effect W.view f]) acked := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, out.ip, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ipOf_plain W.view W.pair t0 st f pf, List.append_assoc]
  · rw [List.map_append, out.user, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, fxUser_view W.view f pf, List.append_assoc]
  · rw [out.acked, List.any_append]
    cases f with
    | Segment p => exact absurd rfl (pf p)
    | Notice n => cases n <;> simp [effect, notice, TcpSpec.carriesAck]
    | _ => simp [effect, TcpSpec.carriesAck]

/-- The staged items, as the spec's effects, that the staged loop folds. -/
def kept (view : B → Slice U8) (pg : Bool) (rest : List (rules.Fx B)) : List TcpSpec.Effect :=
  (rest.map (effect view)).filter (keepFx pg)

theorem kept_cons_plain (view : B → Slice U8) (pg : Bool) (f : rules.Fx B) (rest : List (rules.Fx B))
    (pf : FxPlain f) : kept view pg (f :: rest) = effect view f :: kept view pg rest := by
  simp [kept, keepFx_plain view pg f pf]

/-- RFC 9293 sections 3.8.6.3 and 3.10.7.4, both sides: the staged loop from
place `j` folds the staged items it has not reached (`rest`), less the bare
ACKs when the scan found a piggyback (`kept`), with `finishStep` from the
TCB `u` and the effects `acc` emitted so far. The engine after it is related
to the TCB the fold reaches, the queues hold `enqueue`'s items for what it
emitted, and the `acked` it returns is `finalize`'s. The room premises count
`enqueue`'s items for the kept effects. -/
theorem finish_effects_loop2_spec (W : World B S)
    {st t0 : TcpSpec.Tcb} (start : Start st) {base0 : Int} {text0 : List UInt8} {b : rules.Before}
    (br : BeforeRel base0 text0 b t0) (pg : Bool) (ip0 : List TcpSpec.IpOutput)
    (user0 : List TcpSpec.Effect) :
    ∀ (d : Nat) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (j : Usize)
      (rest : List (rules.Fx B)) (u : TcpSpec.Tcb) (xs : List (types.IpOutput B))
      (ys : List (types.Notice B)) (acc : List TcpSpec.Effect) (acked : Bool),
      s.fx_len.val - j.val = d → j.val ≤ s.fx_len.val → s.fx_len.val ≤ 24 →
      (s.fx.val.drop j.val).take (s.fx_len.val - j.val) = rest.map some →
      (∀ p, rules.Fx.Segment p ∈ rest → SegOk W st p) →
      Going W st s u → QueueProofs.Holds s.ip xs → QueueProofs.Holds s.user ys →
      Out W t0 st ip0 user0 xs ys acc acked →
      xs.length + ((kept W.view pg rest).flatMap (ipOf W.pair t0 st)).length ≤ IPQ.val →
      ys.length + ((kept W.view pg rest).flatMap TcpSpec.plainUser).length ≤ USERQ.val →
      ∃ tc sr ip' user' fx' xs' ys',
        rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services s b pg acked j =
          ok (tc, s.unsent, sr, s.ranges, s.window, s.peer, ip', user', fx', s.deferred,
            s.deferred_len, s.releasing, s.retained_syn, s.services, s.choice, s.batch_reserve,
            s.owed, s.spent_cached, ((kept W.view pg rest).foldl (TcpSpec.finishStep t0) (u, acc)).2.any
              (TcpSpec.carriesAck st.rcvNext)) ∧
        Going W st { s with tcb := tc, sent := sr, ip := ip', user := user', fx := fx' }
          ((kept W.view pg rest).foldl (TcpSpec.finishStep t0) (u, acc)).1 ∧
        QueueProofs.Holds ip' xs' ∧ QueueProofs.Holds user' ys' ∧
        Out W t0 st ip0 user0 xs' ys' ((kept W.view pg rest).foldl (TcpSpec.finishStep t0) (u, acc)).2
          (((kept W.view pg rest).foldl (TcpSpec.finishStep t0) (u, acc)).2.any
            (TcpSpec.carriesAck st.rcvNext)) := by
  intro d
  induction d with
  | zero =>
    intro s j rest u xs ys acc acked hd hj hl items segs g hip huser out _ _
    rw [hd, List.take_zero] at items
    have : rest = [] := List.map_eq_nil_iff.mp items.symm
    subst this
    have ha := out.acked
    refine ⟨s.tcb, s.sent, s.ip, s.user, s.fx, xs, ys, ?_, g, hip, huser, ?_⟩
    · unfold rules.TcpConnection.finish_effects_loop2
      have : ¬ j < s.fx_len := by intro h; have : j.val < s.fx_len.val := h; omega
      simp only [this, ↓reduceIte, kept, List.map_nil, List.filter_nil, List.foldl_nil, ha]
    · simp only [kept, List.map_nil, List.filter_nil, List.foldl_nil]
      rw [← ha]
      exact out
  | succ d ih =>
    intro s j rest u xs ys acc acked hd hj hl items segs g hip huser out rip ruser
    have hlt : j < s.fx_len := by show j.val < s.fx_len.val; omega
    have len : s.fx.val.length = 24 := by simp [s.fx.property]
    rw [show s.fx_len.val - j.val = d + 1 by omega] at items
    obtain ⟨f, rest', hrest⟩ : ∃ f rest', rest = f :: rest' := by
      cases rest with
      | nil => exfalso; simp at items; omega
      | cons f rest' => exact ⟨f, rest', rfl⟩
    subst hrest
    obtain ⟨hget, items'⟩ := drop_succ_take s.fx.val j.val d (some f) (rest'.map some) items
    have segs' : ∀ p, rules.Fx.Segment p ∈ rest' → SegOk W st p :=
      fun p hp => segs p (List.mem_cons_of_mem _ hp)
    obtain ⟨⟨o, back⟩, hm, ho, hb⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec s.fx j (by show j.val < s.fx.val.length; rw [len]; omega))
    have hof : o = some f := by
      rw [ho]
      have h' := hget
      rw [List.getElem?_eq_getElem (show j.val < s.fx.val.length by rw [len]; omega)] at h'
      exact Option.some.inj h'
    obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
      (by scalar_tac))
    have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
    have keep : ∀ (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
        s1.fx = back none → s1.fx_len = s.fx_len →
        (s1.fx.val.drop j1.val).take (s1.fx_len.val - j1.val) = rest'.map some := by
      intro s1 h1 h2
      rw [h1, h2, hb, Array.set_val_eq, j1v, List.drop_set_of_lt (show j.val < j.val + 1 by omega)]
      rw [show s.fx_len.val - (j.val + 1) = d by omega]
      exact items'
    have hd' : ∀ (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
        s1.fx_len = s.fx_len → s1.fx_len.val - j1.val = d ∧ j1.val ≤ s1.fx_len.val ∧
          s1.fx_len.val ≤ 24 := by
      intro s1 h; rw [h, j1v]; exact ⟨by omega, by omega, hl⟩
    cases f with
    | Segment p =>
      have sok := segs p List.mem_cons_self
      have hbare := bare_ack_spec W p sok.exact
      by_cases skip : (pg && TcpSpec.bareAck (.segment (segment W.view p))) = true
      · -- A bare ACK the piggyback made redundant: dropped.
        have hk : kept W.view pg (rules.Fx.Segment p :: rest') = kept W.view pg rest' := by
          simp [kept, keepFx, effect, skip]
        rw [hk] at rip ruser ⊢
        let s1 := { s with fx := back none }
        obtain ⟨h1, h2, h3⟩ := hd' s1 rfl
        obtain ⟨tc, sr, ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s1 j1 rest' u xs ys acc acked h1 h2 h3 (keep s1 rfl rfl) segs'
            (g.outlets s.ip s.user (back none)) hip huser out rip ruser
        refine ⟨tc, sr, ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let b_1 ← rules.bare_ack W.asRef p
              if (pg && b_1) = true then ok ({ s with fx := back none }, acked)
              else do
                let (self2, p1) ← rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services
                  { s with fx := back none } b p
                let b1 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.ACK
                let b2 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.RST
                let acked2 ← (if b1 && (¬ b2) then ok true else ok acked)
                let self3 ← rules.TcpConnection.queue_segment W.asRef W.asMut W.clone W.services self2 b p1
                ok (self3, acked2))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hbare, skip, ↓reduceIte, bind_tc_ok, hj1]
        exact hl'
      · -- Decorated, recorded and handed to IP.
        have keepT : keepFx pg (.segment (segment W.view p)) = true := by
          simp [keepFx, Bool.eq_false_iff.mpr skip]
        have hk : kept W.view pg (rules.Fx.Segment p :: rest') =
            .segment (segment W.view p) :: kept W.view pg rest' := by
          simp [kept, effect, keepT]
        rw [hk] at rip ruser ⊢
        simp only [List.flatMap_cons, List.length_append, ipOf, List.length_singleton,
          TcpSpec.plainUser, List.length_nil, Nat.zero_add] at rip ruser
        let s1 := { s with fx := back none }
        obtain ⟨tc, sr, p', q, o, hfin, hqs, hack, hstep, g2, hq', hout⟩ :=
          segment_step W start br (s := s1) (g.outlets s.ip s.user (back none)) hip
            (by omega) acc p sok
        have out2 := out.segment o (segment W.view p') hout
        let s3 := { { s1 with tcb := tc, sent := sr } with ip := q }
        obtain ⟨h1, h2, h3⟩ := hd' s3 rfl
        obtain ⟨tc', sr', ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s3 j1 rest' (TcpSpec.recordSegment u (segment W.view p')) (xs ++ [o]) ys
            (acc ++ [.segment (segment W.view p')])
            (acked || TcpSpec.carriesAck st.rcvNext (.segment (segment W.view p')))
            h1 h2 h3 (keep s3 rfl rfl) segs' g2 hq' huser out2
            (by simp only [List.length_append, List.length_singleton]; omega) ruser
        rw [List.foldl_cons, hstep]
        refine ⟨tc', sr', ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        have skip' : (pg && TcpSpec.bareAck (.segment (segment W.view p))) = false := by
          exact Bool.eq_false_iff.mpr skip
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let b_1 ← rules.bare_ack W.asRef p
              if (pg && b_1) = true then ok ({ s with fx := back none }, acked)
              else do
                let (self2, p1) ← rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services
                  { s with fx := back none } b p
                let b1 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.ACK
                let b2 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.RST
                let acked2 ← (if b1 && (¬ b2) then ok true else ok acked)
                let self3 ← rules.TcpConnection.queue_segment W.asRef W.asMut W.clone W.services self2 b p1
                ok (self3, acked2))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hbare, skip', Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        rw [hfin]
        simp only [bind_tc_ok, has_ack, has_rst]
        have hac : (if (p'.flags.val.testBit 4 && decide ¬ (p'.flags.val.testBit 2 = true)) = true
            then (ok true : Result Bool) else ok acked) =
            ok (acked || TcpSpec.carriesAck st.rcvNext (.segment (segment W.view p'))) := by
          rw [← hack]
          cases p'.flags.val.testBit 4 <;> cases p'.flags.val.testBit 2 <;> cases acked <;> rfl
        rw [hac]
        simp only [bind_tc_ok, hqs, hj1]
        exact hl'
    | Notice n =>
      have pf : FxPlain (rules.Fx.Notice n : rules.Fx B) := by intro p h; cases h
      rw [kept_cons_plain W.view pg _ rest' pf] at rip ruser ⊢
      rw [List.foldl_cons, finishStep_plain W.view t0 u acc _ pf]
      simp only [List.flatMap_cons, List.length_append, ipOf_plain W.view W.pair t0 st _ pf,
        List.length_map] at rip
      simp only [List.flatMap_cons, List.length_append, ← fxUser_view W.view _ pf,
        List.length_map] at ruser
      have room : ys.length < USERQ.val := by simp [fxUser] at ruser; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.user ys huser n
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · let s1 := { s with user := q', fx := back none }
        obtain ⟨h1, h2, h3⟩ := hd' s1 rfl
        obtain ⟨tc, sr, ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s1 j1 rest' u xs (ys ++ [n]) (acc ++ [effect W.view (.Notice n)]) acked h1 h2 h3
            (keep s1 rfl rfl) segs' (g.outlets s.ip q' (back none)) hip hq
            (by simpa [fxIp, fxUser] using out.plain (.Notice n) pf)
            (by simpa [fxIp] using rip) (by simp [fxUser] at ruser ⊢; omega)
        refine ⟨tc, sr, ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.user n
              ok ({ s with user := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl'
      · omega
    | NegativeAdvice =>
      have pf : FxPlain (rules.Fx.NegativeAdvice : rules.Fx B) := by intro p h; cases h
      rw [kept_cons_plain W.view pg _ rest' pf] at rip ruser ⊢
      rw [List.foldl_cons, finishStep_plain W.view t0 u acc _ pf]
      simp only [List.flatMap_cons, List.length_append, ipOf_plain W.view W.pair t0 st _ pf,
        List.length_map] at rip
      simp only [List.flatMap_cons, List.length_append, ← fxUser_view W.view _ pf,
        List.length_map] at ruser
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip types.IpOutput.NegativeAdvice
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · let s1 := { s with ip := q', fx := back none }
        obtain ⟨h1, h2, h3⟩ := hd' s1 rfl
        obtain ⟨tc, sr, ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s1 j1 rest' u (xs ++ [.NegativeAdvice]) ys (acc ++ [effect W.view .NegativeAdvice])
            acked h1 h2 h3 (keep s1 rfl rfl) segs' (g.outlets q' s.user (back none)) hq huser
            (by simpa [fxIp, fxUser] using out.plain .NegativeAdvice pf)
            (by simp [fxIp] at rip ⊢; omega) (by simpa [fxUser] using ruser)
        refine ⟨tc, sr, ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip types.IpOutput.NegativeAdvice
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl'
      · omega
    | PathDiscovery =>
      have pf : FxPlain (rules.Fx.PathDiscovery : rules.Fx B) := by intro p h; cases h
      rw [kept_cons_plain W.view pg _ rest' pf] at rip ruser ⊢
      rw [List.foldl_cons, finishStep_plain W.view t0 u acc _ pf]
      simp only [List.flatMap_cons, List.length_append, ipOf_plain W.view W.pair t0 st _ pf,
        List.length_map] at rip
      simp only [List.flatMap_cons, List.length_append, ← fxUser_view W.view _ pf,
        List.length_map] at ruser
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip types.IpOutput.DiscoverPath
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · let s1 := { s with ip := q', fx := back none }
        obtain ⟨h1, h2, h3⟩ := hd' s1 rfl
        obtain ⟨tc, sr, ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s1 j1 rest' u (xs ++ [.DiscoverPath]) ys (acc ++ [effect W.view .PathDiscovery])
            acked h1 h2 h3 (keep s1 rfl rfl) segs' (g.outlets q' s.user (back none)) hq huser
            (by simpa [fxIp, fxUser] using out.plain .PathDiscovery pf)
            (by simp [fxIp] at rip ⊢; omega) (by simpa [fxUser] using ruser)
        refine ⟨tc, sr, ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip types.IpOutput.DiscoverPath
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl'
      · omega
    | PathAck ack =>
      have pf : FxPlain (rules.Fx.PathAck ack : rules.Fx B) := by intro p h; cases h
      rw [kept_cons_plain W.view pg _ rest' pf] at rip ruser ⊢
      rw [List.foldl_cons, finishStep_plain W.view t0 u acc _ pf]
      simp only [List.flatMap_cons, List.length_append, ipOf_plain W.view W.pair t0 st _ pf,
        List.length_map] at rip
      simp only [List.flatMap_cons, List.length_append, ← fxUser_view W.view _ pf,
        List.length_map] at ruser
      have room : xs.length < IPQ.val := by simp [fxIp] at rip; omega
      obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip (types.IpOutput.PathAck ack)
      rcases hq with ⟨-, -, hq⟩ | ⟨full, -, -⟩
      · let s1 := { s with ip := q', fx := back none }
        obtain ⟨h1, h2, h3⟩ := hd' s1 rfl
        obtain ⟨tc, sr, ip', user', fx', xs', ys', hl', g', hip', huser', out'⟩ :=
          ih s1 j1 rest' u (xs ++ [.PathAck ack]) ys (acc ++ [effect W.view (.PathAck ack)])
            acked h1 h2 h3 (keep s1 rfl rfl) segs' (g.outlets q' s.user (back none)) hq huser
            (by simpa [fxIp, fxUser] using out.plain (.PathAck ack) pf)
            (by simp [fxIp] at rip ⊢; omega) (by simpa [fxUser] using ruser)
        refine ⟨tc, sr, ip', user', fx', xs', ys', ?_, g', hip', huser', out'⟩
        unfold rules.TcpConnection.finish_effects_loop2
        simp only [hlt, ↓reduceIte, hm, bind_ok, hof, core.option.Option.take]
        show (do
            let (self1, acked1) ← (do
              let (_, q) ← fictionet_core.queue.Queue.push s.ip (types.IpOutput.PathAck ack)
              ok ({ s with ip := q, fx := back none }, acked))
            let j1 ← j + 1#usize
            rules.TcpConnection.finish_effects_loop2 W.asRef W.asMut W.clone W.services self1 b pg acked1
              j1) = _
        simp only [hpush, bind_tc_ok, hj1]
        exact hl'
      · omega

#print axioms honored_record
#print axioms segment_step
#print axioms finish_effects_loop2_spec


/-! ## The release loop -/

/-- Emptying one place keeps every item that was not in it. -/
theorem filterMap_take_set_none {α : Type} (l : List (Option α)) (k n : Nat) (p : α)
    (h : p ∈ ((l.set k none).take n).filterMap id) : p ∈ (l.take n).filterMap id := by
  rw [List.mem_filterMap] at h ⊢
  obtain ⟨o, ho, hp⟩ := h
  refine ⟨o, ?_, hp⟩
  have e : o = some p := by simpa using hp
  subst e
  rw [List.mem_iff_getElem?] at ho ⊢
  obtain ⟨i, hi⟩ := ho
  refine ⟨i, ?_⟩
  rw [List.getElem?_take] at hi ⊢
  rw [List.getElem?_set] at hi
  split_ifs at hi ⊢ <;> simp_all

/-- While the batch end's release runs (`releasing > 0`), `Body` reads no
deferred slot it has emptied: the spec's deferred list is empty, and the
slots need be full only between steps. -/
theorem Body.release {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (b : Body W s t) (h : s.releasing.val ≠ 0) (k : Usize) :
    Body W { s with deferred := s.deferred.set k none } t where
  tcb := b.tcb
  window := b.window
  send := b.send
  gather := b.gather
  board := b.board
  deferredLen := b.deferredLen
  deferredFull := fun h0 => absurd h0 h
  deferred := by
    have d := b.deferred
    simp only [h, ↓reduceIte] at d ⊢
    exact d
  deferredExact := fun p hp => b.deferredExact p (by
    unfold taken at hp ⊢
    rw [Array.set_val_eq] at hp
    exact filterMap_take_set_none _ _ _ p hp)
  retained := b.retained
  retainedExact := b.retainedExact
  retainedFormed := b.retainedFormed
  options := b.options
  sentCapacity := b.sentCapacity
  clock := b.clock
  recvFits := b.recvFits
  sackFits := b.sackFits

/-- RFC 9293 section 3.10.7.4, both sides: the release loop from slot `k`
folds the released segments it has not reached (`ps`) with `finishStep`
from the TCB `u` and the effects `acc` emitted so far, each decorated,
recorded and handed to IP. -/
theorem finish_effects_loop1_spec (W : World B S)
    {st t0 : TcpSpec.Tcb} (start : Start st) {base0 : Int} {text0 : List UInt8} {b : rules.Before}
    (br : BeforeRel base0 text0 b t0) (ip0 : List TcpSpec.IpOutput) (user0 : List TcpSpec.Effect)
    (ys : List (types.Notice B)) :
    ∀ (d : Nat) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (k : Usize)
      (ps : List (types.Segment B)) (u : TcpSpec.Tcb) (xs : List (types.IpOutput B))
      (acc : List TcpSpec.Effect) (acked : Bool),
      s.releasing.val - k.val = d → k.val ≤ s.releasing.val → s.releasing.val ≤ DEFER.val →
      (s.deferred.val.drop k.val).take (s.releasing.val - k.val) = ps.map some →
      (∀ p ∈ ps, SegOk W st p) → s.releasing.val ≠ 0 →
      Going W st s u → QueueProofs.Holds s.ip xs →
      Out W t0 st ip0 user0 xs ys acc acked →
      xs.length + ps.length ≤ IPQ.val →
      ∃ tc sr ip' dfr xs',
        rules.TcpConnection.finish_effects_loop1 W.asRef W.asMut W.clone W.services s b acked k =
          ok (tc, s.unsent, sr, s.ranges, s.window, s.peer, ip', s.user, s.fx, s.fx_len, dfr,
            s.deferred_len, s.releasing, s.retained_syn, s.services, s.choice, s.batch_reserve,
            s.owed, s.spent_cached, ((ps.map (fun p => TcpSpec.Effect.segment (segment W.view p))).foldl
              (TcpSpec.finishStep t0) (u, acc)).2.any (TcpSpec.carriesAck st.rcvNext)) ∧
        Going W st { s with tcb := tc, sent := sr, ip := ip', deferred := dfr }
          ((ps.map (fun p => TcpSpec.Effect.segment (segment W.view p))).foldl
            (TcpSpec.finishStep t0) (u, acc)).1 ∧
        QueueProofs.Holds ip' xs' ∧
        Out W t0 st ip0 user0 xs' ys ((ps.map (fun p => TcpSpec.Effect.segment (segment W.view p))).foldl
            (TcpSpec.finishStep t0) (u, acc)).2
          (((ps.map (fun p => TcpSpec.Effect.segment (segment W.view p))).foldl
            (TcpSpec.finishStep t0) (u, acc)).2.any (TcpSpec.carriesAck st.rcvNext)) := by
  intro d
  induction d with
  | zero =>
    intro s k ps u xs acc acked hd hk hl items segs hr g hip out _
    rw [hd, List.take_zero] at items
    have : ps = [] := List.map_eq_nil_iff.mp items.symm
    subst this
    have ha := out.acked
    refine ⟨s.tcb, s.sent, s.ip, s.deferred, xs, ?_, g, hip, ?_⟩
    · unfold rules.TcpConnection.finish_effects_loop1
      have : ¬ k < s.releasing := by intro h; have : k.val < s.releasing.val := h; omega
      simp only [this, ↓reduceIte, List.map_nil, List.foldl_nil, ha]
    · simp only [List.map_nil, List.foldl_nil]
      rw [← ha]
      exact out
  | succ d ih =>
    intro s k ps u xs acc acked hd hk hl items segs hr g hip out room
    have hlt : k < s.releasing := by show k.val < s.releasing.val; omega
    have len : s.deferred.val.length = DEFER.val := by simp [s.deferred.property]
    rw [show s.releasing.val - k.val = d + 1 by omega] at items
    obtain ⟨p, ps', hps⟩ : ∃ p ps', ps = p :: ps' := by
      cases ps with
      | nil => exfalso; simp at items; omega
      | cons p ps' => exact ⟨p, ps', rfl⟩
    subst hps
    obtain ⟨hget, items'⟩ := drop_succ_take s.deferred.val k.val d (some p) (ps'.map some) items
    have sok := segs p List.mem_cons_self
    have segs' : ∀ q ∈ ps', SegOk W st q := fun q hq => segs q (List.mem_cons_of_mem _ hq)
    obtain ⟨⟨o, back⟩, hm, ho, hb⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec s.deferred k (by show k.val < s.deferred.val.length; omega))
    have hop : o = some p := by
      rw [ho]
      have h' := hget
      rw [List.getElem?_eq_getElem (show k.val < s.deferred.val.length by omega)] at h'
      exact Option.some.inj h'
    obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
      (by scalar_tac))
    have k1v : k1.val = k.val + 1 := by rw [hk1v]; rfl
    have hbn : back none = s.deferred.set k none := by rw [hb]
    -- The released slots from `k + 1` are unchanged.
    have keep : ∀ (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER),
        s1.deferred = back none → s1.releasing = s.releasing →
        (s1.deferred.val.drop k1.val).take (s1.releasing.val - k1.val) = ps'.map some := by
      intro s1 h1 h2
      rw [h1, h2, hbn, Array.set_val_eq, k1v,
        List.drop_set_of_lt (show k.val < k.val + 1 by omega)]
      rw [show s.releasing.val - (k.val + 1) = d by omega]
      exact items'
    let s1 := { s with deferred := back none }
    have g1 : Going W st s1 u :=
      ⟨by rw [show s1 = { s with deferred := s.deferred.set k none } by rw [← hbn]]
          exact g.body.release hr k,
        g.serves, g.keeps, g.honored, g.hist⟩
    simp only [List.length_cons] at room
    obtain ⟨tc, sr, p', q, o', hfin, hqs, hack, hstep, g2, hq', hout⟩ :=
      segment_step W start br (s := s1) g1 hip (by omega) acc p sok
    have out2 := out.segment o' (segment W.view p') hout
    let s3 := { { s1 with tcb := tc, sent := sr } with ip := q }
    obtain ⟨tc', sr', ip', dfr, xs', hl', g', hip', out'⟩ :=
      ih s3 k1 ps' (TcpSpec.recordSegment u (segment W.view p')) (xs ++ [o'])
        (acc ++ [.segment (segment W.view p')])
        (acked || TcpSpec.carriesAck st.rcvNext (.segment (segment W.view p')))
        (by show s.releasing.val - k1.val = d; rw [k1v]; omega)
        (by show k1.val ≤ s.releasing.val; rw [k1v]; omega) hl (keep s3 rfl rfl) segs' hr g2 hq'
        out2 (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.map_cons, List.foldl_cons, hstep]
    refine ⟨tc', sr', ip', dfr, xs', ?_, g', hip', out'⟩
    unfold rules.TcpConnection.finish_effects_loop1
    simp only [hlt, ↓reduceIte, hm, bind_ok, hop, core.option.Option.take]
    show (do
        let (self1, acked1) ← (do
          let (self2, p1) ← rules.TcpConnection.finish_segment W.asRef W.asMut W.clone W.services
            { s with deferred := back none } b p
          let b1 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.ACK
          let b2 ← rules.has p1.flags fictionet_proto_tcp.tcp.flags.RST
          let acked2 ← (if b1 && (¬ b2) then ok true else ok acked)
          let self3 ← rules.TcpConnection.queue_segment W.asRef W.asMut W.clone W.services self2 b p1
          ok (self3, acked2))
        let k1 ← k + 1#usize
        rules.TcpConnection.finish_effects_loop1 W.asRef W.asMut W.clone W.services self1 b acked1 k1) = _
    rw [hfin]
    simp only [bind_tc_ok, has_ack, has_rst]
    have hac : (if (p'.flags.val.testBit 4 && decide ¬ (p'.flags.val.testBit 2 = true)) = true
        then (ok true : Result Bool) else ok acked) =
        ok (acked || TcpSpec.carriesAck st.rcvNext (.segment (segment W.view p'))) := by
      rw [← hack]
      cases p'.flags.val.testBit 4 <;> cases p'.flags.val.testBit 2 <;> cases acked <;> rfl
    rw [hac]
    simp only [bind_tc_ok, hqs, hk1]
    exact hl'


/-! ## `finish_effects`, whole -/

/-- One step of the fold emits as many items for each queue as `enqueue`
gives for the effect it took. -/
theorem step_counts (pair : TcpSpec.SocketPair) (t0 st u : TcpSpec.Tcb) (acc : List TcpSpec.Effect)
    (e : TcpSpec.Effect) :
    ((TcpSpec.finishStep t0 (u, acc) e).2.flatMap (ipOf pair t0 st)).length =
        (acc.flatMap (ipOf pair t0 st)).length + (ipOf pair t0 st e).length ∧
      ((TcpSpec.finishStep t0 (u, acc) e).2.flatMap TcpSpec.plainUser).length =
        (acc.flatMap TcpSpec.plainUser).length + (TcpSpec.plainUser e).length := by
  cases e <;> simp [TcpSpec.finishStep, ipOf, TcpSpec.plainIp, TcpSpec.plainUser]

/-- The fold emits as many items for each queue as `enqueue` gives for the
effects it takes. -/
theorem fold_counts (pair : TcpSpec.SocketPair) (t0 st : TcpSpec.Tcb) :
    ∀ (es : List TcpSpec.Effect) (u : TcpSpec.Tcb) (acc : List TcpSpec.Effect),
      ((es.foldl (TcpSpec.finishStep t0) (u, acc)).2.flatMap (ipOf pair t0 st)).length =
          (acc.flatMap (ipOf pair t0 st)).length + (es.flatMap (ipOf pair t0 st)).length ∧
        ((es.foldl (TcpSpec.finishStep t0) (u, acc)).2.flatMap TcpSpec.plainUser).length =
          (acc.flatMap TcpSpec.plainUser).length + (es.flatMap TcpSpec.plainUser).length
  | [], _, _ => by simp
  | e :: es, u, acc => by
    rw [List.foldl_cons, show TcpSpec.finishStep t0 (u, acc) e =
      ((TcpSpec.finishStep t0 (u, acc) e).1, (TcpSpec.finishStep t0 (u, acc) e).2) from rfl]
    obtain ⟨h1, h2⟩ := fold_counts pair t0 st es _ _
    obtain ⟨c1, c2⟩ := step_counts pair t0 st u acc e
    rw [h1, h2, c1, c2]
    simp only [List.flatMap_cons, List.length_append]
    omega

/-- `carriesMore` is never a bare ACK. -/
theorem carriesMore_not_bare (e : TcpSpec.Effect) (h : carriesMore e = true) :
    TcpSpec.bareAck e = false := by
  cases e with
  | segment p => simp only [carriesMore, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  | _ => cases h

/-- With every released segment carrying an ACK with text, SYN or FIN, the
spec's piggyback filter keeps them and filters only the staged effects, as
the Rust does (its scan starts at `releasing > 0`). -/
theorem finishInput_split (relEs fxEs : List TcpSpec.Effect)
    (more : ∀ e ∈ relEs, carriesMore e = true) :
    TcpSpec.finishInput (relEs ++ fxEs) =
      relEs ++ fxEs.filter (keepFx (!relEs.isEmpty || fxEs.any carriesMore)) := by
  have e : TcpSpec.finishInput (relEs ++ fxEs) =
      if (relEs ++ fxEs).any carriesMore then (relEs ++ fxEs).filter (fun e => !TcpSpec.bareAck e)
      else relEs ++ fxEs := by
    unfold TcpSpec.finishInput; rfl
  rw [e, List.any_append]
  cases relEs with
  | nil =>
    simp only [List.nil_append, List.any_nil, Bool.false_or, List.isEmpty_nil, Bool.not_true]
    cases fxEs.any carriesMore
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      apply List.filter_eq_self.mpr
      intro e _
      simp [keepFx]
    · simp only [↓reduceIte]
      congr 1
  | cons r rs =>
    have hr : (r :: rs).any carriesMore = true :=
      List.any_eq_true.mpr ⟨r, List.mem_cons_self, more r List.mem_cons_self⟩
    simp only [hr, Bool.true_or, ↓reduceIte, List.filter_append, List.isEmpty_cons,
      Bool.not_false]
    rw [List.filter_eq_self.mpr (fun e he => by simp [carriesMore_not_bare e (more e he)])]
    have k : keepFx true = fun e => !TcpSpec.bareAck e := by funext e; simp [keepFx]
    rw [k]

/-- After the release loop the engine clears `deferred_len` and `releasing`;
the spec's deferred list is already empty. -/
theorem Body.clear_release {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (b : Body W s t) (h : s.releasing.val ≠ 0) :
    Body W { s with deferred_len := 0#usize, releasing := 0#usize } t where
  tcb := b.tcb
  window := b.window
  send := b.send
  gather := b.gather
  board := b.board
  deferredLen := by simp
  deferredFull := fun _ o ho => by simp at ho
  deferred := by
    have d := b.deferred
    simp only [h, ↓reduceIte] at d
    rw [d]
    simp [taken]
  deferredExact := fun p hp => by simp [taken] at hp
  retained := b.retained
  retainedExact := b.retainedExact
  retainedFormed := b.retainedFormed
  options := b.options
  sentCapacity := b.sentCapacity
  clock := b.clock
  recvFits := b.recvFits
  sackFits := b.sackFits

/-- The effects `finish_effects` folds: the released deferred segments, then
the staged effects. -/
def finishFx (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    List TcpSpec.Effect :=
  releasedFx W s ++ (taken s.fx s.fx_len).map (effect W.view)

/-- RFC 9293 sections 3.8.6.3 and 3.10.7.4, RFC 7323, RFC 2018, RFC 3168
section 6.1, both sides: the translated `finish_effects` is
`TcpSpec.finishEffects` of the released then the staged effects, from the
TCB `st`, and the queue steps of `enqueue` for what it emits. The engine
after it is related to the TCB `finishEffects` reaches, with nothing staged
or released; IP's and the application's queues hold what they held, then
`enqueue`'s items for the emitted effects; and the `acked` it returns is
`finalize`'s. -/
theorem finish_effects_spec (W : World B S)
    {st t0 : TcpSpec.Tcb} (start : Start st) {base0 : Int} {text0 : List UInt8} {b : rules.Before}
    (br : BeforeRel base0 text0 b t0)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (g : Going W st s st)
    (rlx : s.releasing.val = 0 ∨ (s.releasing.val = s.deferred_len.val ∧
      ∀ o ∈ s.deferred.val.take s.deferred_len.val, o.isSome))
    (dle : s.deferred_len.val ≤ DEFER.val)
    (le : s.fx_len.val ≤ 24) (full : ∀ o ∈ s.fx.val.take s.fx_len.val, o.isSome)
    (segs : ∀ p, rules.Fx.Segment p ∈ taken s.fx s.fx_len → SegOk W st p)
    (rsegs : ∀ p ∈ taken s.deferred s.releasing, SegOk W st p)
    (more : ∀ e ∈ releasedFx W s, carriesMore e = true)
    (xs : List (types.IpOutput B)) (ys : List (types.Notice B))
    (hip : QueueProofs.Holds s.ip xs) (huser : QueueProofs.Holds s.user ys)
    (rip : xs.length + ((TcpSpec.finishInput (finishFx W s)).flatMap (ipOf W.pair t0 st)).length ≤
      IPQ.val)
    (ruser : ys.length + ((TcpSpec.finishInput (finishFx W s)).flatMap TcpSpec.plainUser).length ≤
      USERQ.val) :
    ∃ tc sr ip' user' fx' dfr dlen xs' ys',
      rules.TcpConnection.finish_effects W.asRef W.asMut W.clone W.services s b =
        ok ((TcpSpec.finishEffects t0 st (finishFx W s)).2.any (TcpSpec.carriesAck st.rcvNext),
          { s with
            tcb := tc, sent := sr, ip := ip', user := user', fx := fx', fx_len := 0#usize,
            deferred := dfr, deferred_len := dlen, releasing := 0#usize }) ∧
      Going W st
        { s with
          tcb := tc, sent := sr, ip := ip', user := user', fx := fx', fx_len := 0#usize,
          deferred := dfr, deferred_len := dlen, releasing := 0#usize }
        (TcpSpec.finishEffects t0 st (finishFx W s)).1 ∧
      QueueProofs.Holds ip' xs' ∧ QueueProofs.Holds user' ys' ∧
      Out W t0 st (xs.map (ipOutput W.view W.pair)) (ys.map (notice W.view)) xs' ys'
        (TcpSpec.finishEffects t0 st (finishFx W s)).2
        ((TcpSpec.finishEffects t0 st (finishFx W s)).2.any (TcpSpec.carriesAck st.rcvNext)) := by
  -- The spec side: the released segments, then the kept staged effects.
  set relEs := releasedFx W s with hrel
  set fxEs := (taken s.fx s.fx_len).map (effect W.view) with hfx
  set pg := !relEs.isEmpty || fxEs.any carriesMore with hpg
  have input : TcpSpec.finishInput (finishFx W s) = relEs ++ kept W.view pg (taken s.fx s.fx_len) := by
    unfold finishFx kept
    rw [finishInput_split _ _ more]
  have hfe : TcpSpec.finishEffects t0 st (finishFx W s) =
      (kept W.view pg (taken s.fx s.fx_len)).foldl (TcpSpec.finishStep t0)
        (relEs.foldl (TcpSpec.finishStep t0) (st, [])) := by
    rw [TcpSpec.finishEffects_step, input, List.foldl_append]
  rw [input] at rip ruser
  simp only [List.flatMap_append, List.length_append] at rip ruser
  -- The piggyback scan.
  have exact : ∀ k p, k < s.fx_len.val → s.fx.val[k]? = some (some (.Segment p)) →
      PayloadExact W.view p.payload := by
    intro k p hk h
    have hk' : k < (s.fx.val.take s.fx_len.val).length := by
      simp [s.fx.property]; omega
    have hin : some (rules.Fx.Segment p) ∈ s.fx.val.take s.fx_len.val := by
      rw [List.mem_iff_getElem?]
      exact ⟨k, by rw [List.getElem?_take]; simp [hk, h]⟩
    exact (segs p (List.mem_filterMap.mpr ⟨_, hin, rfl⟩)).exact
  have h0 := finish_effects_loop0_spec W s.tcb s.unsent s.sent s.ranges s.window s.peer s.ip
    s.user s.fx s.fx_len s.deferred s.deferred_len s.releasing s.retained_syn s.services
    s.choice s.batch_reserve s.owed s.spent_cached le exact s.fx_len.val
  have scan : (decide (s.releasing > 0#usize) ||
      (((s.fx.val.take s.fx_len.val).drop (0#usize : Usize).val).filterMap id).any
        (fun f => carriesMore (effect W.view f))) = pg := by
    rw [hpg, hfx, List.any_map]
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, List.drop_zero]
    congr 1
    rw [hrel, releasedFx, List.isEmpty_map]
    rcases rlx with h | ⟨h, fl⟩
    · have : ¬ s.releasing > 0#usize := by
        intro hc; have : (0#usize : Usize).val < s.releasing.val := hc; simp at this; omega
      simp [this, taken, h]
    · have hl := taken_length s.deferred s.releasing (by omega) (by rw [h]; exact fl)
      by_cases hz : s.releasing.val = 0
      · have : ¬ s.releasing > 0#usize := by
          intro hc; have : (0#usize : Usize).val < s.releasing.val := hc; simp at this; omega
        simp [this, taken, hz]
      · have : s.releasing > 0#usize := by show (0#usize : Usize).val < s.releasing.val; simp; omega
        have ne : taken s.deferred s.releasing ≠ [] := by
          intro e; rw [e] at hl; simp at hl; omega
        simp [this, ne]
  have hscan := h0 (decide (s.releasing > 0#usize)) 0#usize (by simp) (by simp)
  rw [scan] at hscan
  -- The staged loop's start: the staged items from place 0.
  have items : (s.fx.val.drop (0#usize : Usize).val).take (s.fx_len.val - (0#usize : Usize).val) =
      (taken s.fx s.fx_len).map some := by
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z, List.drop_zero, Nat.sub_zero]
    unfold taken
    exact take_of_full _ full
  have out0 : Out W t0 st (xs.map (ipOutput W.view W.pair)) (ys.map (notice W.view)) xs ys []
      false := ⟨by simp, by simp, rfl⟩
  by_cases hz : s.releasing.val = 0
  · -- Nothing released: the release loop does not run.
    have rnil : relEs = [] := by rw [hrel, releasedFx, taken_zero_len _ hz]; rfl
    rw [rnil] at hfe rip ruser
    simp only [List.foldl_nil, List.flatMap_nil, List.length_nil, Nat.zero_add] at hfe rip ruser
    have hr0 : s.releasing = 0#usize := UScalar.eq_of_val_eq (by simp [hz])
    obtain ⟨tc, sr, ip', user', fx', xs', ys', hl2, g2, hip2, huser2, out2⟩ :=
      finish_effects_loop2_spec W start br pg _ _ s.fx_len.val { s with tcb := s.tcb } 0#usize
        (taken s.fx s.fx_len) st xs ys [] false (by simp) (by simp) le items segs g hip huser out0
        rip ruser
    rw [hfe]
    refine ⟨tc, sr, ip', user', fx', s.deferred, s.deferred_len, xs', ys', ?_, ?_, hip2,
      huser2, out2⟩
    · unfold rules.TcpConnection.finish_effects
      have q0 : ¬ s.releasing > 0#usize := by
        intro h; have : (0#usize : Usize).val < s.releasing.val := h; simp at this; omega
      rw [hscan, bind_ok, finish_effects_loop1_quiet W s b hz, bind_ok]
      simp only [uncurry, q0, ↓reduceIte, bind_ok, hl2]
      rw [hr0]
    · rw [hr0] at g2; exact g2.fxLen 0#usize
  · -- Released segments first: the release loop, then the staged loop.
    obtain ⟨hr, fl⟩ : s.releasing.val = s.deferred_len.val ∧
        ∀ o ∈ s.deferred.val.take s.deferred_len.val, o.isSome := by
      rcases rlx with h | h
      · exact absurd h hz
      · exact h
    have ritems : (s.deferred.val.drop (0#usize : Usize).val).take
        (s.releasing.val - (0#usize : Usize).val) = (taken s.deferred s.releasing).map some := by
      have z : (0#usize : Usize).val = 0 := rfl
      rw [z, List.drop_zero, Nat.sub_zero]
      unfold taken
      exact take_of_full _ (by rw [hr]; exact fl)
    have hlen := taken_length s.deferred s.releasing (by omega) (by rw [hr]; exact fl)
    have rcount : (relEs.flatMap (ipOf W.pair t0 st)).length = (taken s.deferred s.releasing).length := by
      rw [hrel, releasedFx]
      induction taken s.deferred s.releasing with
      | nil => rfl
      | cons p ps ih => simp [ipOf, ih]
    have ucount : (relEs.flatMap TcpSpec.plainUser).length = 0 := by
      rw [hrel, releasedFx]
      induction taken s.deferred s.releasing with
      | nil => rfl
      | cons p ps ih => simpa [TcpSpec.plainUser] using ih
    obtain ⟨tc1, sr1, ip1, dfr, xs1, hl1, g1, hip1, out1⟩ :=
      finish_effects_loop1_spec W start br _ _ ys s.releasing.val s 0#usize
        (taken s.deferred s.releasing) st xs [] false (by simp) (by simp) (by omega) ritems rsegs hz
        g hip out0 (by omega)
    set R1 := ((taken s.deferred s.releasing).map
      (fun p => TcpSpec.Effect.segment (segment W.view p))).foldl (TcpSpec.finishStep t0) (st, [])
      with hR1
    have hR1' : relEs.foldl (TcpSpec.finishStep t0) (st, []) = R1 := by rw [hrel, releasedFx]
    rw [hR1'] at hfe
    have g2 : Going W st
        { s with
          tcb := tc1, sent := sr1, ip := ip1, deferred := dfr, deferred_len := 0#usize,
          releasing := 0#usize } R1.1 :=
      ⟨g1.body.clear_release hz, g1.serves, g1.keeps, g1.honored, g1.hist⟩
    -- The rooms for the staged loop, after the release loop's items.
    have c1 := (fold_counts W.pair t0 st ((taken s.deferred s.releasing).map
      (fun p => TcpSpec.Effect.segment (segment W.view p))) st []).1
    rw [← hR1] at c1
    have lx : xs1.length = xs.length + (taken s.deferred s.releasing).length := by
      have e := congrArg List.length out1.ip
      simp only [List.length_map, List.length_append] at e
      rw [e, c1]
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add]
      rw [← rcount, hrel, releasedFx]
    obtain ⟨tc, sr, ip', user', fx', xs', ys', hl2, g3, hip2, huser2, out2⟩ :=
      finish_effects_loop2_spec W start br pg _ _ s.fx_len.val
        { s with
          tcb := tc1, sent := sr1, ip := ip1, deferred := dfr, deferred_len := 0#usize,
          releasing := 0#usize } 0#usize (taken s.fx s.fx_len) R1.1
        xs1 ys R1.2 (R1.2.any (TcpSpec.carriesAck st.rcvNext)) (by simp) (by simp) le
        items segs g2 hip1 huser out1 (by rw [lx]; omega) (by omega)
    rw [hfe]
    refine ⟨tc, sr, ip', user', fx', dfr, 0#usize, xs', ys', ?_, g3.fxLen 0#usize, hip2, huser2, out2⟩
    unfold rules.TcpConnection.finish_effects
    have q1 : s.releasing > 0#usize := by
      show (0#usize : Usize).val < s.releasing.val; simp; omega
    rw [hscan, bind_ok, hl1, bind_ok]
    simp only [uncurry, q1, ↓reduceIte, bind_ok, hl2]

#print axioms finish_effects_loop1_spec
#print axioms finish_effects_spec

end TcpEngineRefines
