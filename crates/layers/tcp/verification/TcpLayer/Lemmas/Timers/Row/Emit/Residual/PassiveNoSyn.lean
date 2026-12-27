import TcpProtoSpec.Progress
import TcpProtoSpec.Replies
import TcpProtoSpec.HandshakeDebt
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.AckAllow

/-! # A passive open sends no SYN of its own

`passive_noRetry`: in a correct endpoint log, the peer's SYN is not answered
as a retry (`passiveSynRetry`) before a <SYN,ACK> went out. A retry needs a
passive open. Every initial <SYN> follows an active OPEN (`SynRequiresOpenOk`),
and no OPEN changes the side while the connection lives (`UserCallsStateOk`),
so a passive log before its first <SYN,ACK> sent no SYN at all, and there
`ActionOk` drops the peer's second SYN. -/

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc)
set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {M : Type}

/-- What the OPEN calls say about the SYNs of a live log. -/
private structure OpenSide (tr : List (Entry M)) : Prop where
  own : ∀ s ∈ ourSyns (proj tr), s.isInitialSyn = true → openedActively tr = true
  peer : ∀ y, peerSyn (proj tr) = some y → y.d.reopen = false →
    y.d.activeOpen = openedActively tr ∧ tr.any Entry.openCall = true
  before : peerSyn (proj tr) = none → ∀ s ∈ ourSyns (proj tr), s.isInitialSyn = true

private theorem openCall_of_lastCall {α : Type} {tr : List (Entry M)} {f : UserCall → Option α} {v : α}
    (opens : ∀ c v, f c = some v → Entry.openCall (.user 0 c : Entry M) = true)
    (h : lastCall tr f = some v) : tr.any Entry.openCall = true := by
  unfold lastCall at h
  obtain ⟨e, member, read⟩ := List.mem_filterMap.mp (List.mem_of_head? h)
  cases e with
  | user t c =>
    have opened := opens c v read
    refine List.any_eq_true.mpr ⟨_, List.mem_reverse.mp member, ?_⟩
    cases c <;> first | rfl | (simp [Entry.openCall] at opened)
  | _ => cases read

private theorem openCall_of_active {tr : List (Entry M)} (h : openedActively tr = true) :
    tr.any Entry.openCall = true := by
  unfold openedActively at h
  exact openCall_of_lastCall (fun c v read => by cases c <;> first | rfl | cases read) (beq_iff_eq.mp h)

private theorem openCall_of_listening {tr : List (Entry M)} (h : listening tr = true) :
    tr.any Entry.openCall = true := by
  unfold listening at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact openCall_of_lastCall (fun c v read => by cases c <;> first | rfl | cases read) h.1.1.1

private theorem ended_left {p : List Event} {e : Event} (h : ended (p ++ [e]) = false) :
    ended p = false := by
  unfold ended at h ⊢
  rw [withPrefix_snoc, List.any_append, Bool.or_eq_false_iff] at h
  exact h.1

private theorem openedActively_append (tr : List (Entry M)) (e : Entry M)
    (quiet : e.openCall = false) : openedActively (tr ++ [e]) = openedActively tr := by
  unfold openedActively
  rw [lastCall_append]
  cases e with
  | user _ c => cases c <;> first | rfl | cases quiet
  | _ => rfl

private theorem peerSyn_keeps {p : List Event} {y : Rx} (h : peerSyn p = some y) (l : List Event) :
    peerSyn (p ++ l) = some y := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append, h]
  rfl

/-- A <SYN,ACK> answers a processed SYN. -/
private theorem synAck_hasPeer {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Tx} (send : SendOk net cfg a p x) (syn : x.seg.header.flags.syn = true)
    (ack : x.seg.header.flags.ack = true) : (peerSyn p).isSome = true := by
  have rules := send.2.1
  unfold SendRules at rules
  repeat first
    | exact (rules.1 syn ack).1
    | replace rules := rules.2

private theorem openSide {net : Network} {cfg : LocalConfig} {a : Agreed} {reopened : Bool}
    (tr : List (Entry M)) (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (calls : UserCallsStateOk a tr reopened) (opens : SynRequiresOpenOk a tr reopened)
    (shape : ShapeOk tr) (live : ended (proj tr) = false) : OpenSide tr := by
  induction tr using List.reverseRecOn with
  | nil => exact ⟨by simp [proj, ourSyns, txs], by simp [proj, peerSyn, rxs], by simp [proj, ourSyns, txs]⟩
  | append_singleton tr e ih =>
    have call := calls (tr, e) (by rw [prefixes_append_singleton]; simp)
    have opened := opens (tr, e) (by rw [prefixes_append_singleton]; simp)
    have callsT : UserCallsStateOk a tr reopened := fun pe m =>
      calls pe (by rw [prefixes_append_singleton]; exact List.mem_append_left _ m)
    have opensT : SynRequiresOpenOk a tr reopened := fun pe m =>
      opens pe (by rw [prefixes_append_singleton]; exact List.mem_append_left _ m)
    have split : proj (tr ++ [e]) = proj tr ++ (e.event?).toList := by
      unfold proj
      rw [List.filterMap_append]
      cases h : e.event? <;> simp [h]
    have liveT : ended (proj tr) = false := by
      rw [split] at live
      cases h : e.event? with
      | none => simpa [h] using live
      | some ev => rw [h] at live; exact ended_left live
    have eventsT : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe := by
      intro pe m
      apply events
      rw [split]
      cases h : e.event? with
      | none => simpa [h] using m
      | some ev => rw [Option.toList_some, withPrefix_snoc]; exact List.mem_append_left _ m
    have old := ih eventsT callsT opensT (fun e m => shape e (List.mem_append_left _ m)) liveT
    have own := shape e (by simp)
    have anyOld : tr.any Entry.openCall = true → (tr ++ [e]).any Entry.openCall = true := by
      intro h; rw [List.any_append, h, Bool.true_or]
    -- Events that are neither sent nor received leave both SYN readings alone.
    have still (quietS : ∀ x, e.event? ≠ some (.sent x)) (quietR : ∀ x, e.event? ≠ some (.received x)) :
        ourSyns (proj (tr ++ [e])) = ourSyns (proj tr) ∧ peerSyn (proj (tr ++ [e])) = peerSyn (proj tr) := by
      rw [split]
      cases h : e.event? with
      | none => simp
      | some ev =>
        cases ev with
        | sent x => exact absurd h (quietS x)
        | received x => exact absurd h (quietR x)
        | _ => constructor <;> simp [ourSyns, txs, peerSyn, rxs, Event.tx?, Event.rx?]
    by_cases openCall : e.openCall = true
    · -- An OPEN of a live log comes before any SYN.
      obtain ⟨syns, peers⟩ := still
        (fun x h => by cases e with | user _ c => cases c <;> cases h | _ => cases openCall)
        (fun x h => by cases e with | user _ c => cases c <;> cases h | _ => cases openCall)
      have alive : tr.any Entry.openCall = true → connectionLive a tr reopened = true := by
        intro h; unfold connectionLive; rw [h, liveT]; rfl
      cases e with
      | user t c =>
        cases c with
        | openActive l b r =>
          have act : openedActively (tr ++ [.user t (.openActive l b r)]) = true := by
            unfold openedActively; rw [lastCall_append]; rfl
          refine ⟨fun _ _ _ => act, fun y peer fresh => ?_, fun none_ s m => ?_⟩
          · rw [peers] at peer
            have was := (old.peer y peer fresh).2
            rcases call with dead | listens
            · exact absurd (alive was) dead
            · unfold listening at listens
              rw [peer] at listens
              simp at listens
          · rw [peers] at none_; rw [syns] at m
            exact old.before none_ s m
        | openPassive l =>
          refine ⟨fun s m initial => ?_, fun y peer fresh => ?_, fun none_ s m => ?_⟩
          · rw [syns] at m
            exact absurd (alive (openCall_of_active (old.own s m initial))) call
          · rw [peers] at peer
            exact absurd (alive (old.peer y peer fresh).2) call
          · rw [peers] at none_; rw [syns] at m
            exact old.before none_ s m
        | _ => cases openCall
      | _ => cases openCall
    · have side := openedActively_append tr e (Bool.eq_false_iff.mpr openCall)
      cases e with
      | sent x m =>
        have whole : proj (tr ++ [.sent x m]) = proj tr ++ [.sent x] := split
        have peers : peerSyn (proj (tr ++ [.sent x m])) = peerSyn (proj tr) := by
          rw [whole]; simp [peerSyn, rxs, Event.rx?]
        have syns : ∀ s ∈ ourSyns (proj (tr ++ [.sent x m])),
            s ∈ ourSyns (proj tr) ∨ (s = x.seg ∧ x.seg.isSyn = true) := by
          intro s member
          rw [whole] at member
          simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append,
            List.mem_append] at member
          rcases member with h | h
          · exact .inl h
          · simp [Event.tx?] at h
            exact .inr ⟨h.1, h.1 ▸ h.2⟩
        refine ⟨fun s member initial => ?_, fun y peer fresh => ?_, fun none_ s member => ?_⟩
        · rw [side]
          rcases syns s member with h | ⟨rfl, _⟩
          · exact old.own s h initial
          · exact opened initial
        · rw [peers] at peer
          rw [side]
          exact ⟨(old.peer y peer fresh).1, anyOld (old.peer y peer fresh).2⟩
        · rw [peers] at none_
          rcases syns s member with h | ⟨rfl, syn⟩
          · exact old.before none_ s h
          · have sendOk : SendOk net cfg a (proj tr) x :=
              (events (proj tr, .sent x) (by rw [whole, withPrefix_snoc]; simp)).2.2.2.2.2.2
            cases ack : x.seg.header.flags.ack with
            | false => simp only [Segment.isSyn] at syn; simp [Segment.isInitialSyn, syn, ack]
            | true =>
              have := synAck_hasPeer sendOk syn ack
              rw [none_] at this; cases this
      | received x m =>
        have whole : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := split
        have syns : ourSyns (proj (tr ++ [.received x m])) = ourSyns (proj tr) := by
          rw [whole]; simp [ourSyns, txs, Event.tx?]
        refine ⟨fun s member initial => ?_, fun y peer fresh => ?_, fun none_ s member => ?_⟩
        · rw [side]; rw [syns] at member; exact old.own s member initial
        · rw [side]
          cases had : peerSyn (proj tr) with
          | some y0 =>
            rw [whole, peerSyn_keeps had] at peer
            obtain rfl := Option.some.inj peer
            exact ⟨(old.peer y0 had fresh).1, anyOld (old.peer y0 had fresh).2⟩
          | none =>
            have taken : y = x ∧ x.seg.isSyn = true ∧ x.d.action = .process := by
              rw [whole] at peer
              unfold peerSyn rxs at peer had
              rw [List.filterMap_append, List.find?_append, had] at peer
              simp only [List.filterMap_cons, Event.rx?, List.filterMap_nil, Option.none_or,
                List.find?_cons] at peer
              split at peer
              · rename_i found
                simp only [Bool.and_eq_true, beq_iff_eq] at found
                exact ⟨(Option.some.inj peer).symm, found.1, found.2⟩
              · cases peer
            obtain ⟨rfl, syn, processed⟩ := taken
            obtain ⟨first, second⟩ := opened
            obtain ⟨act, reopen⟩ := second (by rw [had]; rfl) syn processed
            refine ⟨act, anyOld ?_⟩
            by_cases none_ : ourSyns (proj tr) = []
            · have start : phase a (proj tr) = .start := by
                simp [phase, established, had, none_]
              rcases first start processed with listens | ⟨re, settings⟩ | opening
              · exact openCall_of_listening listens
              · rw [re, settings] at reopen; rw [reopen] at fresh; cases fresh
              · unfold activeOpening at opening
                simp only [Bool.and_eq_true] at opening
                exact openCall_of_active opening.1.1.1
            · obtain ⟨s, rest, shape⟩ := List.exists_cons_of_ne_nil none_
              have member : s ∈ ourSyns (proj tr) := by rw [shape]; simp
              exact openCall_of_active (old.own s member (old.before had s member))
        · rw [syns] at member
          refine old.before ?_ s member
          cases had : peerSyn (proj tr) with
          | none => rfl
          | some y0 => rw [whole, peerSyn_keeps had] at none_; cases none_
      | _ =>
        obtain ⟨syns, peers⟩ := still
          (fun x h => by first
            | (cases h; exact own.elim)
            | (rename_i c; cases c <;> cases h))
          (fun x h => by first
            | (cases h; exact own.elim)
            | (rename_i c; cases c <;> cases h))
        refine ⟨fun s member initial => ?_, fun y peer fresh => ?_, fun none_ s member => ?_⟩
        · rw [side]; rw [syns] at member; exact old.own s member initial
        · rw [peers] at peer; rw [side]
          exact ⟨(old.peer y peer fresh).1, anyOld (old.peer y peer fresh).2⟩
        · rw [peers] at none_; rw [syns] at member; exact old.before none_ s member

/-- A live log whose first processed SYN of the peer answered a passive open has sent no initial
<SYN> of its own. -/
theorem passive_noInitialSyn {net : Network} {cfg : LocalConfig} {a : Agreed} {reopened : Bool}
    {tr : List (Entry M)} (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (calls : UserCallsStateOk a tr reopened) (opens : SynRequiresOpenOk a tr reopened)
    (shape : ShapeOk tr) (live : ended (proj tr) = false)
    (known : (peerSyn (proj tr)).isSome = true) (fresh : reopenedLog (proj tr) = false)
    (passive : passiveOpen (proj tr) = true) :
    ∀ s ∈ ourSyns (proj tr), s.isInitialSyn = false := by
  obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp known
  have side := openSide tr events calls opens shape live
  have notActive : y.d.activeOpen = false := by simpa [passiveOpen, found] using passive
  have notReopened : y.d.reopen = false := by simpa [reopenedLog, found] using fresh
  intro s member
  cases initial : s.isInitialSyn
  · rfl
  · have active := (side.peer y found notReopened).1.trans (side.own s member initial)
    rw [notActive] at active; cases active

/-- Before a <SYN,ACK> went out, the peer's SYN is not answered as a retry. -/
theorem passive_noRetry {net : Network} {cfg : LocalConfig} {a : Agreed} {reopened : Bool}
    (tr : List (Entry M)) (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (calls : UserCallsStateOk a tr reopened) (opens : SynRequiresOpenOk a tr reopened)
    (shape : ShapeOk tr) (q : List Event) (x : Rx) (m : (q, .received x) ∈ withPrefix (proj tr))
    (unsent : NoSynAckSent q) (answer : x.d.action = .replyAck) : passiveSynRetry a q x = false := by
  induction tr using List.reverseRecOn with
  | nil => simp [proj, withPrefix, withPrefixAux] at m
  | append_singleton tr e ih =>
    have split : proj (tr ++ [e]) = proj tr ++ (e.event?).toList := by
      unfold proj
      rw [List.filterMap_append]
      cases h : e.event? <;> simp [h]
    have eventsT : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe := by
      intro pe member
      apply events
      rw [split]
      cases h : e.event? with
      | none => simpa [h] using member
      | some ev => rw [Option.toList_some, withPrefix_snoc]; exact List.mem_append_left _ member
    have callsT : UserCallsStateOk a tr reopened := fun pe member =>
      calls pe (by rw [prefixes_append_singleton]; exact List.mem_append_left _ member)
    have opensT : SynRequiresOpenOk a tr reopened := fun pe member =>
      opens pe (by rw [prefixes_append_singleton]; exact List.mem_append_left _ member)
    have shapeT : ShapeOk tr := fun e member => shape e (List.mem_append_left _ member)
    have older := ih eventsT callsT opensT shapeT
    have valid := events _ m
    rw [split] at m
    cases h : e.event? with
    | none => exact older (by simpa [h] using m)
    | some ev =>
      rw [h, Option.toList_some, withPrefix_snoc, List.mem_append, List.mem_singleton] at m
      rcases m with m | last
      · exact older m
      · obtain ⟨rfl, -⟩ := Prod.mk.inj last
        apply Bool.eq_false_iff.mpr
        intro retry
        have parts := retry
        simp only [passiveSynRetry, Bool.and_eq_true, Bool.not_eq_true'] at parts
        have relists := parts.1.1.1.1.1.1
        have fresh := parts.1.1.1.1.1.2
        unfold relistens at relists
        simp only [Bool.and_eq_true, beq_iff_eq] at relists
        obtain ⟨⟨received, passive⟩, -⟩ := relists
        have side := openSide tr eventsT callsT opensT shapeT valid.2.1
        have none_ : ourSyns (proj tr) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro s member
          have syn : s.isSyn = true := (List.mem_filter.mp member).2
          have plain : s.isInitialSyn = true := by
            have other := List.any_eq_false.mp unsent s member
            simp only [Segment.isSyn] at syn
            simpa [Segment.isSynAck, Segment.isInitialSyn, syn] using other
          have act := side.own s member plain
          cases had : peerSyn (proj tr) with
          | none => simp [phase, established, had] at received; split at received <;> cases received
          | some y =>
            have notReopened : y.d.reopen = false := by simpa [reopenedLog, had] using fresh
            have opened := (side.peer y had notReopened).1
            rw [act] at opened
            simp [passiveOpen, had, opened] at passive
        have noWait : timeWait a (proj tr) = false := by
          cases wait : timeWait a (proj tr) with
          | false => rfl
          | true =>
            have noFin : ourFinSeq (proj tr) = none := by
              cases fin : ourFinSeq (proj tr) with
              | none => rfl
              | some _ =>
                cases had : peerSyn (proj tr) with
                | none => simp [phase, established, had, none_] at received
                | some _ => simp [phase, had, fin] at received
            simp [timeWait, ourFinAcked, noFin] at wait
        exact Bool.false_ne_true
          ((TcpProtoSpec.Replies.nonretry_of_unsent_replyAck valid.recv_ok received noWait none_ answer).symm.trans retry)

#print axioms passive_noRetry

end TcpLayerTopTimersRowEmitResidual
