import TcpEngineSpec.SendReach

/-!
# The send-side invariant through every handler

`Side S Y D t` collects what check 5 needs of a TCB beyond the receive
storage of `ReceiveReach`: the send-buffer and retransmission-queue facts of
`SendReach` (`room`, `chain`, `syns`, `fins`, `flight`), the timestamp send
history and the SACK scoreboard within the flight, the reported-block
history within one SACK option, the deferred segments of a reception batch
built by the engine (`PlainSeg`), and the peer's retained SYN within `Y`
(the size of a decoded arrival). `S` is the send buffer.

Every handler of `step` keeps `Side`, and every effect it emits is plain
(`Out`): a segment the engine builds has at most `S + 1` octets of text and
at most two options, none of them SACK or unknown. The output counts are
those of the handler (`Out`'s `k`).
-/

namespace TcpSpec.SendReach

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.Scoreboard (optionCells)

/-! ## Plain output -/

/-- Options the engine itself builds: never SACK (added by `decorate`) or
    unknown. -/
def plainOpt : TcpOption → Bool
  | .sack _ => false
  | .unknown _ _ => false
  | _ => true

/-- A segment the engine builds before `decorate`: at most `B` octets of
    text and at most two plain options. -/
def PlainSeg (B : Nat) (p : Segment) : Prop :=
  p.data.length ≤ B ∧ p.options.length ≤ 2 ∧ p.options.all plainOpt = true

/-- Plain effects: segments are plain; other effects carry no walked list. -/
def PlainEffect (B : Nat) : Effect → Prop
  | .segment p => PlainSeg B p
  | _ => True

/-- At most `k` effects, all plain. -/
def Out (B k : Nat) (es : List Effect) : Prop := es.length ≤ k ∧ ∀ e ∈ es, PlainEffect B e

theorem Out.nil (B k : Nat) : Out B k [] := ⟨Nat.zero_le _, by simp⟩

theorem Out.append {B m n : Nat} {a b : List Effect} (ha : Out B m a) (hb : Out B n b) :
    Out B (m + n) (a ++ b) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add ha.1 hb.1, ?_⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha.2 e h
  · exact hb.2 e h

theorem Out.mono {B m n : Nat} {a : List Effect} (h : Out B m a) (le : m ≤ n) : Out B n a :=
  ⟨h.1.trans le, h.2⟩

theorem Out.single {B : Nat} {e : Effect} (h : PlainEffect B e) : Out B 1 [e] :=
  ⟨by simp, by simp [h]⟩

theorem plain_other {B : Nat} {e : Effect} (h : ∀ p, e ≠ .segment p) : PlainEffect B e := by
  cases e with
  | segment p => exact absurd rfl (h p)
  | _ => trivial

/-! ## The invariant -/

/-- The fields of a TCB the send-side invariant reads. -/
structure SV where
  cap : Nat
  unsent : List UInt8
  out : List Sent
  holds : Bool
  synSent : Bool
  una : Int
  nxt : Int
  finSeq : Option Int
  ts : List (UInt32 × Tick × Int)
  sacks : List (Int × Int)
  sackHist : List (Int × Int)
  deferred : List Segment
  retained : Option Segment

def view (t : Tcb) : SV :=
  ⟨t.sendCapacity, t.unsent, t.outstanding, holdsSequence t.state, decide (t.state = .synSent),
    t.sndUna, t.sndNext, t.finSeq, t.tsHistory, t.peerSacks, t.sackHistory,
    t.deferredSegments, t.retainedSyn⟩

/-- The send-side invariant over a view, with send buffer `S` and largest
    retained arrival `Y`. -/
structure Ok (S Y D : Nat) (v : SV) : Prop where
  cap : v.cap = S
  room : v.unsent.length + dataCells v.out ≤ S
  chain : v.holds = true → Chain v.una v.nxt v.out
  idle : v.holds = false → v.out = []
  syns : synCount v.out ≤ 1
  fins : finCount v.out ≤ 1
  finNone : v.finSeq = none → finCount v.out = 0
  synSent : v.synSent = true → v.nxt = v.una + 1 ∧ v.sacks = []
  order : v.una ≤ v.nxt
  flight : (v.nxt - v.una).toNat ≤ S + 2
  tsNodup : (v.ts.map (fun h => h.2.2)).Nodup
  tsLen : v.ts.length ≤ S + 2
  tsUpper : ∀ h ∈ v.ts, h.2.2 ≤ v.nxt
  sackRange : ∀ b ∈ v.sacks, v.una < b.2 ∧ b.2 ≤ v.nxt
  sackHist : v.sackHist.length ≤ 4
  deferred : ∀ p ∈ v.deferred, PlainSeg (S + 1) p
  deferredLen : v.deferred.length ≤ D
  retained : ∀ p, v.retained = some p → p.data.length + optionCells p ≤ Y

/-- The send-side invariant of a TCB. -/
def Side (S Y D : Nat) (t : Tcb) : Prop := Ok S Y D (view t)

theorem Side.of_view {S Y D : Nat} {t u : Tcb} (h : Side S Y D t) (e : view u = view t) :
    Side S Y D u := by
  unfold Side at *
  rw [e]
  exact h


/-! ## The flight from the queue -/

theorem seqCells_eq (l : List Sent) : seqCells l = dataCells l + synCount l + finCount l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [seqCells, dataCells, synCount, finCount, List.filter_cons, Sent.length] at ih ⊢
    cases s.syn <;> cases s.fin <;> simp <;> omega

theorem dataCells_le_seqCells (l : List Sent) : dataCells l ≤ seqCells l := by
  rw [seqCells_eq]; omega

/-- In a holding state the octets in flight are those of the queue. -/
theorem flight_of {S : Nat} {una nxt : Int} {unsent : List UInt8} {out : List Sent}
    (chain : Chain una nxt out) (room : unsent.length + dataCells out ≤ S)
    (syns : synCount out ≤ 1) (fins : finCount out ≤ 1) :
    una ≤ nxt ∧ (nxt - una).toNat ≤ S + 2 := by
  have sum := chain_sum una nxt out chain
  have := seqCells_eq out
  constructor <;> omega

/-! ## State facts -/

theorem holds_of_synchronized {st : State} (h : synchronized st = true) : holdsSequence st = true := by
  cases st <;> simp_all [synchronized, holdsSequence]

theorem holds_of_sending {t : Tcb} (h : sending t = true) : holdsSequence t.state = true := by
  unfold sending at h
  cases hs : t.state <;> simp_all [holdsSequence]

theorem holds_of_finReady {t : Tcb} (h : finReady t = true) : holdsSequence t.state = true := by
  unfold finReady at h
  cases hs : t.state <;> simp_all [holdsSequence]

theorem holds_of_persisting {t : Tcb} (h : persisting t = true) : holdsSequence t.state = true := by
  unfold persisting at h
  simp only [Bool.and_eq_true] at h
  exact holds_of_sending h.1.1.1

/-! ## Reading and building the invariant -/

section
variable {S Y D : Nat} {t : Tcb}

theorem Side.capacity (h : Side S Y D t) : t.sendCapacity = S := Ok.cap h
theorem Side.room (h : Side S Y D t) : t.unsent.length + dataCells t.outstanding ≤ S := Ok.room h
theorem Side.chain (h : Side S Y D t) (holds : holdsSequence t.state = true) :
    Chain t.sndUna t.sndNext t.outstanding := Ok.chain h holds
theorem Side.idle (h : Side S Y D t) (idle : holdsSequence t.state = false) : t.outstanding = [] :=
  Ok.idle h idle
theorem Side.syns (h : Side S Y D t) : synCount t.outstanding ≤ 1 := Ok.syns h
theorem Side.fins (h : Side S Y D t) : finCount t.outstanding ≤ 1 := Ok.fins h
theorem Side.finNone (h : Side S Y D t) (none : t.finSeq = none) : finCount t.outstanding = 0 :=
  Ok.finNone h none
theorem Side.synSent (h : Side S Y D t) (sent : t.state = .synSent) :
    t.sndNext = t.sndUna + 1 ∧ t.peerSacks = [] := Ok.synSent h (decide_eq_true sent)
theorem Side.order (h : Side S Y D t) : t.sndUna ≤ t.sndNext := Ok.order h
theorem Side.flight (h : Side S Y D t) : (t.sndNext - t.sndUna).toNat ≤ S + 2 := Ok.flight h
theorem Side.tsNodup (h : Side S Y D t) : (t.tsHistory.map (fun h => h.2.2)).Nodup := Ok.tsNodup h
theorem Side.tsLen (h : Side S Y D t) : t.tsHistory.length ≤ S + 2 := Ok.tsLen h
theorem Side.tsUpper (h : Side S Y D t) : ∀ x ∈ t.tsHistory, x.2.2 ≤ t.sndNext := Ok.tsUpper h
theorem Side.sackRange (h : Side S Y D t) :
    ∀ b ∈ t.peerSacks, t.sndUna < b.2 ∧ b.2 ≤ t.sndNext := Ok.sackRange h
theorem Side.sackHist (h : Side S Y D t) : t.sackHistory.length ≤ 4 := Ok.sackHist h
theorem Side.deferred (h : Side S Y D t) : ∀ p ∈ t.deferredSegments, PlainSeg (S + 1) p :=
  Ok.deferred h
theorem Side.deferredLen (h : Side S Y D t) : t.deferredSegments.length ≤ D := Ok.deferredLen h
theorem Side.retained (h : Side S Y D t) :
    ∀ p, t.retainedSyn = some p → p.data.length + optionCells p ≤ Y := Ok.retained h

theorem Side.make {u : Tcb} (cap : u.sendCapacity = S)
    (room : u.unsent.length + dataCells u.outstanding ≤ S)
    (chain : holdsSequence u.state = true → Chain u.sndUna u.sndNext u.outstanding)
    (idle : holdsSequence u.state = false → u.outstanding = [])
    (syns : synCount u.outstanding ≤ 1) (fins : finCount u.outstanding ≤ 1)
    (finNone : u.finSeq = none → finCount u.outstanding = 0)
    (synSent : u.state = .synSent → u.sndNext = u.sndUna + 1 ∧ u.peerSacks = [])
    (order : u.sndUna ≤ u.sndNext) (flight : (u.sndNext - u.sndUna).toNat ≤ S + 2)
    (tsNodup : (u.tsHistory.map (fun h => h.2.2)).Nodup) (tsLen : u.tsHistory.length ≤ S + 2)
    (tsUpper : ∀ x ∈ u.tsHistory, x.2.2 ≤ u.sndNext)
    (sackRange : ∀ b ∈ u.peerSacks, u.sndUna < b.2 ∧ b.2 ≤ u.sndNext)
    (sackHist : u.sackHistory.length ≤ 4)
    (deferred : ∀ p ∈ u.deferredSegments, PlainSeg (S + 1) p)
    (deferredLen : u.deferredSegments.length ≤ D)
    (retained : ∀ p, u.retainedSyn = some p → p.data.length + optionCells p ≤ Y) :
    Side S Y D u :=
  ⟨cap, room, chain, idle, syns, fins, finNone, fun s => synSent (of_decide_eq_true s), order,
    flight, tsNodup, tsLen, tsUpper, sackRange, sackHist, deferred, deferredLen, retained⟩

end

/-! ## Terminations and states -/

theorem flush_side {S Y D : Nat} (t : Tcb) (st : State) (idle : holdsSequence st = false)
    (h : Side S Y D t) : Side S Y D (flush t st) := by
  refine Side.make h.capacity (by simp [flush, dataCells]) (fun e => by simp [flush, idle] at e)
    (fun _ => rfl) (by simp [flush, synCount]) (by simp [flush, finCount])
    (fun _ => by simp [flush, finCount]) (fun e => ?_) h.order h.flight (by simp [flush])
    (by simp [flush]) (by simp [flush]) (by simp [flush]) (by simp [flush]) (by simp [flush])
    (by simp [flush]) (by simp [flush])
  simp only [flush] at e
  subst e
  simp [holdsSequence] at idle

theorem returnToListen_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (returnToListen t) := by
  have room := h.room
  refine Side.make h.capacity (by simp only [returnToListen, dataCells]; omega)
    (fun e => by simp [returnToListen, holdsSequence] at e) (fun _ => rfl)
    (by simp [returnToListen, synCount]) (by simp [returnToListen, finCount])
    (fun _ => by simp [returnToListen, finCount]) (fun e => by simp [returnToListen] at e)
    h.order h.flight (by simp [returnToListen]) (by simp [returnToListen])
    (by simp [returnToListen]) (by simp [returnToListen]) (by simp [returnToListen])
    (by simp [returnToListen]) (by simp [returnToListen]) (by simp [returnToListen])

/-- A change of state, between holding states and not into SYN-SENT, with
    the invariant's other fields as they were. -/
theorem state_side {S Y D : Nat} (t u : Tcb) (h : Side S Y D t)
    (holds : holdsSequence t.state = true) (holds' : holdsSequence u.state = true)
    (notSent : u.state ≠ .synSent)
    (cap : u.sendCapacity = t.sendCapacity) (unsent : u.unsent = t.unsent)
    (out : u.outstanding = t.outstanding) (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext)
    (finSeq : u.finSeq = t.finSeq) (ts : u.tsHistory = t.tsHistory)
    (sacks : u.peerSacks = t.peerSacks) (hist : u.sackHistory = t.sackHistory)
    (deferred : u.deferredSegments = t.deferredSegments) (retained : u.retainedSyn = t.retainedSyn) :
    Side S Y D u := by
  refine Side.make (cap.trans h.capacity) (by rw [unsent, out]; exact h.room)
    (fun _ => by rw [out, una, nxt]; exact h.chain holds) (fun e => by rw [holds'] at e; cases e)
    (by rw [out]; exact h.syns) (by rw [out]; exact h.fins)
    (fun e => by rw [out]; exact h.finNone (finSeq ▸ e)) (fun e => absurd e notSent)
    (by rw [una, nxt]; exact h.order) (by rw [una, nxt]; exact h.flight)
    (by rw [ts]; exact h.tsNodup) (by rw [ts]; exact h.tsLen) (by rw [ts, nxt]; exact h.tsUpper)
    (by rw [sacks, una, nxt]; exact h.sackRange) (by rw [hist]; exact h.sackHist)
    (by rw [deferred]; exact h.deferred) (by rw [deferred]; exact h.deferredLen) (by rw [retained]; exact h.retained)

theorem enterTimeWait_side {S Y D : Nat} (t : Tcb) (holds : holdsSequence t.state = true)
    (h : Side S Y D t) : Side S Y D (enterTimeWait t) :=
  state_side t _ h holds rfl (by simp [enterTimeWait]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- A new state from a holding TCB that changes the queues, the send
    positions or the FIN position (not into SYN-SENT), rebuilding the flight. -/
theorem side_send {S Y D : Nat} (t u : Tcb) (h : Side S Y D t)
    (holds' : holdsSequence u.state = true) (notSent : u.state ≠ .synSent)
    (cap : u.sendCapacity = t.sendCapacity)
    (room : u.unsent.length + dataCells u.outstanding ≤ S)
    (chain : Chain u.sndUna u.sndNext u.outstanding)
    (syns : synCount u.outstanding ≤ 1) (fins : finCount u.outstanding ≤ 1)
    (finNone : u.finSeq = none → finCount u.outstanding = 0)
    (ts : u.tsHistory = t.tsHistory) (grow : t.sndNext ≤ u.sndNext)
    (sacks : ∀ b ∈ u.peerSacks, u.sndUna < b.2 ∧ b.2 ≤ u.sndNext)
    (hist : u.sackHistory = t.sackHistory)
    (deferred : u.deferredSegments = t.deferredSegments) (retained : u.retainedSyn = t.retainedSyn) :
    Side S Y D u := by
  have fl := flight_of chain room syns fins
  exact Side.make (cap.trans h.capacity) room (fun _ => chain)
    (fun e => by rw [holds'] at e; cases e) syns fins finNone (fun e => absurd e notSent)
    fl.1 fl.2 (by rw [ts]; exact h.tsNodup) (by rw [ts]; exact h.tsLen)
    (fun x hx => (h.tsUpper x (ts ▸ hx)).trans grow) sacks
    (by rw [hist]; exact h.sackHist) (by rw [deferred]; exact h.deferred) (by rw [deferred]; exact h.deferredLen)
    (by rw [retained]; exact h.retained)

/-! ## Plain segments the engine builds -/

theorem render_plain {B : Nat} (t : Tcb) (s : Sent) (h : s.data.length ≤ B) :
    PlainSeg B (render t s) := by
  unfold render message PlainSeg
  dsimp only
  refine ⟨h, ?_, ?_⟩ <;> split_ifs <;> simp [plainOpt]

theorem message_plain {B : Nat} (seq : Seq) (ack : Option Seq) (syn fin rst psh : Bool)
    (urgent : Option Nat) (window : Nat) :
    PlainSeg B (message seq ack syn fin rst psh urgent [] window []) := by
  simp [PlainSeg, message]

theorem acknowledgment_plain {B : Nat} (t : Tcb) : PlainEffect B (acknowledgment t) :=
  message_plain _ _ _ _ _ _ _ _

theorem resetReply_out {B : Nat} (p : Segment) : Out B 1 (resetReply p) := by
  unfold resetReply
  split
  · exact Out.nil B 1
  · split <;> refine Out.single ?_ <;>
      cases p.timestamps <;> simp [PlainEffect, PlainSeg, message, plainOpt]

/-! ## Queue lemmas -/

theorem dataCells_append (l m : List Sent) : dataCells (l ++ m) = dataCells l + dataCells m := by
  induction l with
  | nil => simp [dataCells]
  | cons s rest ih => simp only [List.cons_append, dataCells, ih]; omega

theorem synCount_append (l m : List Sent) : synCount (l ++ m) = synCount l + synCount m := by
  simp [synCount, List.filter_append]

theorem finCount_append (l m : List Sent) : finCount (l ++ m) = finCount l + finCount m := by
  simp [finCount, List.filter_append]

theorem dataCells_mem {l : List Sent} {s : Sent} (h : s ∈ l) : s.data.length ≤ dataCells l := by
  induction l with
  | nil => cases h
  | cons x rest ih =>
    simp only [dataCells]
    rcases List.mem_cons.mp h with e | e
    · rw [e]; omega
    · have := ih e; omega

theorem Side.nonempty_holds {S Y D : Nat} {t : Tcb} (h : Side S Y D t) (ne : t.outstanding ≠ []) :
    holdsSequence t.state = true := by
  cases hs : holdsSequence t.state
  · exact absurd (h.idle hs) ne
  · rfl


theorem synCount_cons (s : Sent) (l : List Sent) :
    synCount (s :: l) = (if s.syn then 1 else 0) + synCount l := by
  unfold synCount; cases h : s.syn <;> simp [h]; omega

theorem finCount_cons (s : Sent) (l : List Sent) :
    finCount (s :: l) = (if s.fin then 1 else 0) + finCount l := by
  unfold finCount; cases h : s.fin <;> simp [h]; omega

theorem synCount_nil : synCount [] = 0 := rfl
theorem finCount_nil : finCount [] = 0 := rfl

theorem segment_plain {B : Nat} {p : Segment} (h : PlainSeg B p) : PlainEffect B (.segment p) := h

/-- Appending an entry at the end of a chain, at the new end `hi'`. -/
theorem chain_snoc {lo hi hi' : Int} {l : List Sent} {s : Sent} (h : Chain lo hi l)
    (start : s.start = hi) (pos : 0 < s.length) (e : hi' = hi + s.length) :
    Chain lo hi' (l ++ [s]) := by
  rw [e]; exact chain_append lo hi l s h start pos

/-! ## The SYN -/

theorem startSyn_side {S Y D : Nat} (t : Tcb) (iss : Int) (passive : Bool) (h : Side S Y D t) :
    Side S Y D (startSyn t iss passive).1 ∧ Out (S + 1) 2 (startSyn t iss passive).2 := by
  have room := h.room
  refine ⟨Side.make h.capacity (by simp only [startSyn, dataCells, List.length_nil]; omega)
    (fun _ => by simp [startSyn, Chain, Sent.length])
    (fun e => ?_) (by simp [startSyn, synCount]) (by simp [startSyn, finCount])
    (fun _ => by simp [startSyn, finCount]) (fun _ => by simp [startSyn])
    (by simp [startSyn]) (by simp [startSyn]) (by simp [startSyn]) (by simp [startSyn])
    (by simp [startSyn]) (by simp [startSyn]) (by simp [startSyn])
    (by simp only [startSyn]; exact h.deferred) (by simp only [startSyn]; exact h.deferredLen)
    (by simp only [startSyn]; exact h.retained), ?_⟩
  · simp only [startSyn] at e
    cases passive <;> simp [holdsSequence] at e
  · unfold startSyn
    dsimp only
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with e1 | e1 <;> subst e1
    · trivial
    · exact render_plain _ _ (by simp)

/-! ## FIN -/

theorem sendFin_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (sendFin t).1 ∧ Out (S + 1) 1 (sendFin t).2 := by
  unfold sendFin
  split
  · rename_i ready
    have holds := holds_of_finReady ready
    have chain := h.chain holds
    have fn : t.finSeq = none := by
      unfold finReady at ready
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ready
      exact ready.1.1.1.2
    have f0 := h.finNone fn
    have room := h.room
    have syns := h.syns
    have sr := h.sackRange
    dsimp only
    refine ⟨?_, Out.single (segment_plain (render_plain _ _ (by simp)))⟩
    apply side_send t _ h
    · split_ifs <;> rfl
    · split_ifs <;> simp
    · rfl
    · rw [dataCells_append]; simp only [dataCells]; omega
    · exact chain_snoc chain rfl (by simp [Sent.length]) (by simp [Sent.length])
    · rw [synCount_append, synCount_cons, synCount_nil]; simp only [ite_false, Bool.false_eq_true]
      omega
    · rw [finCount_append, finCount_cons, finCount_nil, f0]; simp
    · intro e; simp at e
    · rfl
    · dsimp only; omega
    · intro b hb
      have := sr b hb
      dsimp only
      omega
    · rfl
    · rfl
    · rfl
  · exact ⟨h, Out.nil _ _⟩


/-! ## Dispatch and the zero-window probe -/

/-- Moving `k` octets of unsent text into a new entry at SND.NXT. -/
theorem append_side {S Y D : Nat} (t u : Tcb) (s : Sent) (k : Nat) (h : Side S Y D t)
    (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent)
    (sStart : s.start = t.sndNext) (sData : s.data.length = k) (sSyn : s.syn = false)
    (sFin : s.fin = false) (pos : 0 < k) (fits : k ≤ t.unsent.length)
    (st : u.state = t.state) (cap : u.sendCapacity = t.sendCapacity)
    (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext + k)
    (uns : u.unsent = t.unsent.drop k) (fs : u.finSeq = t.finSeq)
    (out : u.outstanding = t.outstanding ++ [s]) (ts : u.tsHistory = t.tsHistory)
    (ps : u.peerSacks = t.peerSacks) (hist : u.sackHistory = t.sackHistory)
    (df : u.deferredSegments = t.deferredSegments) (rt : u.retainedSyn = t.retainedSyn) :
    Side S Y D u := by
  have chain := h.chain holds
  have room := h.room
  have syns := h.syns
  have fins := h.fins
  have fnone := h.finNone
  have sr := h.sackRange
  have len : s.length = k := by simp [Sent.length, sData, sSyn, sFin]
  apply side_send t u h
  · rw [st]; exact holds
  · rw [st]; exact notSent
  · exact cap
  · rw [uns, out, dataCells_append, List.length_drop]
    simp only [dataCells, sData]
    omega
  · rw [una, nxt, out]
    exact chain_snoc chain sStart (by omega) (by rw [len])
  · rw [out, synCount_append, synCount_cons, synCount_nil, sSyn]
    simp only [ite_false, Bool.false_eq_true]; omega
  · rw [out, finCount_append, finCount_cons, finCount_nil, sFin]
    simp only [ite_false, Bool.false_eq_true]; omega
  · intro fn
    rw [out, finCount_append, finCount_cons, finCount_nil, sFin, fnone (fs ▸ fn)]
    simp
  · exact ts
  · rw [nxt]; omega
  · intro b hb
    rw [ps] at hb
    have := sr b hb
    rw [una, nxt]
    omega
  · exact hist
  · exact df
  · exact rt

theorem dispatch_side {S Y D : Nat} (t : Tcb) (c : Choice) (count : Nat) (h : Side S Y D t) :
    Side S Y D (dispatch t c count).1 ∧ Out (S + 1) 2 (dispatch t c count).2 := by
  have fin : ∀ u : Tcb, Side S Y D u → Side S Y D (sendFin u).1 ∧ Out (S + 1) 1 (sendFin u).2 :=
    fun u hu => sendFin_side u hu
  unfold dispatch
  dsimp only
  split
  · rename_i cond
    obtain ⟨send, may⟩ := cond
    have holds : holdsSequence t.state = true := holds_of_sending send
    have room := h.room
    obtain ⟨pos, fits, _⟩ := may
    dsimp only at pos fits
    have notSent : t.state ≠ .synSent := by
      intro e; unfold sending at send; simp [e] at send
    have take : (t.unsent.take count).length = count := by
      rw [List.length_take]; omega
    refine ⟨(fin _ ?side).1,
      Out.append (Out.single (segment_plain (render_plain _ _ ?_))) (fin _ ?side).2⟩
    case side =>
      exact append_side t _ _ count h holds notSent rfl take rfl rfl pos fits
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rw [take]; omega
  · exact ⟨(fin t h).1, (fin t h).2.mono (by omega)⟩

theorem zeroWindowProbe_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) (send : sending t = true) :
    Side S Y D (zeroWindowProbe t).1 ∧ Out (S + 1) 1 (zeroWindowProbe t).2 := by
  have holds : holdsSequence t.state = true := holds_of_sending send
  have notSent : t.state ≠ .synSent := by
    intro e; unfold sending at send; simp [e] at send
  unfold zeroWindowProbe
  split
  · exact ⟨h, Out.single (segment_plain (message_plain _ _ _ _ _ _ _ _))⟩
  · rename_i cond
    simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at cond
    have ne : 0 < t.unsent.length := List.length_pos_iff.mpr cond.1
    have take : (t.unsent.take 1).length = 1 := by rw [List.length_take]; omega
    dsimp only
    exact ⟨append_side t _ _ 1 h holds notSent rfl take rfl rfl (by omega) ne
      rfl rfl rfl (by dsimp only; rw [take]) rfl rfl rfl rfl rfl rfl rfl rfl,
      Out.single (segment_plain (render_plain _ _ (by rw [take]; omega)))⟩


/-- A new queue at the same send positions, state and send-side fields. -/
theorem side_out {S Y D : Nat} (t u : Tcb) (h : Side S Y D t)
    (st : u.state = t.state) (cap : u.sendCapacity = t.sendCapacity) (uns : u.unsent = t.unsent)
    (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext) (fs : u.finSeq = t.finSeq)
    (ts : u.tsHistory = t.tsHistory) (ps : u.peerSacks = t.peerSacks)
    (hist : u.sackHistory = t.sackHistory) (df : u.deferredSegments = t.deferredSegments)
    (rt : u.retainedSyn = t.retainedSyn)
    (room : t.unsent.length + dataCells u.outstanding ≤ S)
    (chain : holdsSequence t.state = true → Chain t.sndUna t.sndNext u.outstanding)
    (idle : holdsSequence t.state = false → u.outstanding = [])
    (syns : synCount u.outstanding ≤ 1) (fins : finCount u.outstanding ≤ 1)
    (finNone : t.finSeq = none → finCount u.outstanding = 0) : Side S Y D u :=
  Side.make (cap.trans h.capacity) (uns ▸ room) (fun e => una ▸ nxt ▸ chain (st ▸ e))
    (fun e => idle (st ▸ e)) syns fins (fun e => finNone (fs ▸ e))
    (fun e => by rw [una, nxt, ps]; exact h.synSent (st ▸ e)) (una ▸ nxt ▸ h.order)
    (una ▸ nxt ▸ h.flight) (ts ▸ h.tsNodup) (ts ▸ h.tsLen)
    (by rw [ts, nxt]; exact h.tsUpper) (ps ▸ una ▸ nxt ▸ h.sackRange)
    (hist ▸ h.sackHist) (df ▸ h.deferred) (df ▸ h.deferredLen) (rt ▸ h.retained)

/-- The part of the head entry `retransmitHead` sends within `budget`. -/
def headPart (s : Sent) (budget : Nat) : Sent :=
  { s with
    data := s.data.take budget,
    probeMtu := none,
    fin := s.fin && decide (s.length ≤ budget),
    psh := s.psh && decide (s.data.length ≤ budget) }

theorem headPart_len (s : Sent) (budget : Nat) :
    (headPart s budget).length = min budget s.data.length + (if s.syn then 1 else 0) +
      (if s.fin && decide (s.length ≤ budget) then 1 else 0) := by
  simp only [headPart, Sent.length, List.length_take]
  rfl

theorem headPart_length (s : Sent) (budget : Nat) : (headPart s budget).length ≤ s.length := by
  rw [headPart_len]
  simp only [Sent.length]
  have := Nat.min_le_right budget s.data.length
  rcases Bool.eq_false_or_eq_true s.fin with hf | hf <;>
    simp only [hf, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

theorem headPart_fin (s : Sent) (budget : Nat) (short : (headPart s budget).length < s.length) :
    (headPart s budget).fin = false := by
  rcases Bool.eq_false_or_eq_true s.fin with hf | hf
  · by_cases le : s.length ≤ budget
    · exfalso
      have dl : s.data.length ≤ s.length := by simp only [Sent.length]; omega
      have whole : min budget s.data.length = s.data.length := by omega
      rw [headPart_len, whole, hf, decide_eq_true le] at short
      simp only [Bool.true_and, ite_true, Sent.length, hf] at short
      omega
    · simp [headPart, hf, le]
  · simp [headPart, hf]


theorem tail_facts (s : Sent) (budget : Nat) (pos : 0 < (headPart s budget).length)
    (short : (headPart s budget).length < s.length) :
    (s.after (s.start + (headPart s budget).length)).start = s.start + (headPart s budget).length ∧
      (s.after (s.start + (headPart s budget).length)).length = s.length - (headPart s budget).length ∧
      (s.after (s.start + (headPart s budget).length)).data.length =
        s.data.length - min budget s.data.length ∧
      (s.after (s.start + (headPart s budget).length)).syn = false ∧
      (s.after (s.start + (headPart s budget).length)).fin = s.fin := by
  have fin0 := headPart_fin s budget short
  have below : s.start + ((headPart s budget).length : Int) < s.start + s.length := by omega
  have len := after_length s _ below
  rw [max_eq_right (by omega)] at len
  have used : (s.start + ((headPart s budget).length : Int) - s.start).toNat =
      (headPart s budget).length := by omega
  have pl : (headPart s budget).length = min budget s.data.length + (if s.syn then 1 else 0) := by
    rw [headPart_len]
    simp only [headPart, Bool.and_eq_false_iff] at fin0
    rcases fin0 with f | f <;> simp [f]
  refine ⟨by simp only [after_start]; omega, by omega, ?_, ?_, ?_⟩
  · simp only [Sent.after, List.length_drop, pl]
    rcases Bool.eq_false_or_eq_true s.syn with hs | hs <;> simp [hs] <;> omega
  · simp only [Sent.after, used, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega
  · simp only [Sent.after, decide_eq_true below, Bool.and_true]


/-- An entry sent again: its count and time of last transmission. -/
def resend (p : Sent) (n : Nat) (now : Tick) : Sent := { p with transmissions := n, sentAt := now }

/-- The entry `retransmitHead` keeps at the head: the part sent, or, when
    the part is short and the queue has no place to split the entry, the
    whole entry (`sentCapacity`). -/
def keptHead (s : Sent) (b : Nat) (spare : Bool) : Sent :=
  if decide ((headPart s b).length < s.length) && !spare then { s with probeMtu := none }
  else headPart s b

/-- The queue after `retransmitHead` sends part of its head entry. -/
def splitHead (s : Sent) (b : Nat) (spare : Bool) (now : Tick) (rest : List Sent) : List Sent :=
  resend (keptHead s b spare) (s.transmissions + 1) now ::
    (if decide ((headPart s b).length < s.length) && spare then
      [s.after (s.start + (headPart s b).length)] else []) ++ rest

theorem splitHead_facts (lo hi : Int) (s : Sent) (b : Nat) (spare : Bool) (now : Tick)
    (rest : List Sent) (chain : Chain lo hi (s :: rest)) (nz : (headPart s b).length ≠ 0) :
    Chain lo hi (splitHead s b spare now rest) ∧
      dataCells (splitHead s b spare now rest) ≤ dataCells (s :: rest) ∧
      synCount (splitHead s b spare now rest) ≤ synCount (s :: rest) ∧
      finCount (splitHead s b spare now rest) ≤ finCount (s :: rest) := by
  obtain ⟨cs, cpos, crest⟩ := chain
  have pos : 0 < (headPart s b).length := Nat.pos_of_ne_zero nz
  have plen := headPart_length s b
  have pdata : (headPart s b).data.length = min b s.data.length := by
    simp [headPart, List.length_take]
  have pfin : (headPart s b).fin = true → s.fin = true := by
    simp only [headPart, Bool.and_eq_true]; exact fun x => x.1
  have hmin := Nat.min_le_right b s.data.length
  unfold splitHead keptHead
  by_cases short : (headPart s b).length < s.length
  · cases spare
    · -- no place to split: the entry stays whole
      simp only [short, decide_true, Bool.not_false, Bool.and_true, ite_true, Bool.and_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
      refine ⟨⟨cs, cpos, crest⟩, le_refl _, ?_, ?_⟩
      · simp only [synCount_cons]; exact le_refl _
      · simp only [finCount_cons]; exact le_refl _
    · obtain ⟨ts, tl, td, tsyn, tfin⟩ := tail_facts s b pos short
      have f0 := headPart_fin s b short
      have rl : (resend (headPart s b) (s.transmissions + 1) now).length =
          (headPart s b).length := rfl
      have rd : (resend (headPart s b) (s.transmissions + 1) now).data = (headPart s b).data := rfl
      have rs : (resend (headPart s b) (s.transmissions + 1) now).syn = s.syn := rfl
      have rf : (resend (headPart s b) (s.transmissions + 1) now).fin = (headPart s b).fin := rfl
      have rst : (resend (headPart s b) (s.transmissions + 1) now).start = s.start := rfl
      simp only [short, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ite_false, Bool.and_self, ite_true, List.cons_append]
      refine ⟨⟨by rw [rst]; exact cs, by rw [rl]; exact pos, ?_⟩, ?_, ?_, ?_⟩
      · refine ⟨by rw [ts, cs, rl], by rw [tl]; omega, ?_⟩
        have e2 : lo + ((resend (headPart s b) (s.transmissions + 1) now).length : Int) +
            ((s.after (s.start + (headPart s b).length)).length : Int) = lo + s.length := by
          rw [tl, rl]
          push_cast [Nat.cast_sub plen]
          ring
        rw [e2]
        exact crest
      · simp only [dataCells, td, rd, pdata, List.nil_append]
        omega
      · simp only [synCount_cons, tsyn, rs]; simp
      · simp only [finCount_cons, tfin, rf, f0]; simp
  · have eq : (headPart s b).length = s.length := by omega
    have rl : (resend (headPart s b) (s.transmissions + 1) now).length =
        (headPart s b).length := rfl
    have rd : (resend (headPart s b) (s.transmissions + 1) now).data = (headPart s b).data := rfl
    have rs : (resend (headPart s b) (s.transmissions + 1) now).syn = s.syn := rfl
    have rf : (resend (headPart s b) (s.transmissions + 1) now).fin = (headPart s b).fin := rfl
    have rst : (resend (headPart s b) (s.transmissions + 1) now).start = s.start := rfl
    simp only [short, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
      List.cons_append, List.nil_append]
    refine ⟨⟨by rw [rst]; exact cs, by rw [rl]; exact pos, by rw [rl, eq]; exact crest⟩, ?_, ?_, ?_⟩
    · simp only [dataCells, rd, pdata]; omega
    · simp only [synCount_cons, rs]; exact le_refl _
    · simp only [finCount_cons, rf]
      rcases Bool.eq_false_or_eq_true (headPart s b).fin with f | f
      · rw [f, pfin f]
      · rw [f]; simp only [Bool.false_eq_true, ite_false]; omega

theorem retransmitHead_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (retransmitHead t).1 ∧ Out (S + 1) 1 (retransmitHead t).2 := by
  unfold retransmitHead
  split
  · exact ⟨h, Out.nil _ _⟩
  · rename_i s rest e
    have holds := h.nonempty_holds (by rw [e]; simp)
    have chain := h.chain holds
    rw [e] at chain
    have room := h.room
    have syns := h.syns
    have fins := h.fins
    have fnone := h.finNone
    rw [e] at room syns fins fnone
    extract_lets room' ordinary budget text part short spare kept tail u
    split
    · exact ⟨h, Out.nil _ _⟩
    · rename_i nz
      have nz' : (headPart s budget).length ≠ 0 := nz
      have hu : u.outstanding = splitHead s budget spare t.now rest := rfl
      have facts := splitHead_facts _ _ s budget spare t.now rest chain nz'
      rw [← hu] at facts
      have pd : part.data.length ≤ s.data.length := List.length_take_le' _ _
      refine ⟨side_out t u h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (fun _ => facts.1)
        (fun e2 => by rw [holds] at e2; cases e2) (facts.2.2.1.trans syns)
        (facts.2.2.2.trans fins) (fun fn => Nat.le_zero.mp ((facts.2.2.2).trans (fnone fn).le)),
        Out.single (segment_plain (render_plain _ _ ?_))⟩
      · exact (Nat.add_le_add_left facts.2.1 _).trans room
      · simp only [dataCells] at room
        omega

end TcpSpec.SendReach
