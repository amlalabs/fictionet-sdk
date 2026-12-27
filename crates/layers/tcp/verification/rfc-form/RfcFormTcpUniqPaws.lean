import RfcFormTcpUniqOwnSyns
import TcpProtoSpec.Core.PawsVerdict

/-! # Two readings of one log agree on what PAWS sees

A reading chooses each connection log's `Agreed`, and may say there that PAWS is off
(`Agreed.pawsEnabled := false`). The log holds the verdict of every arrival, so such a reading fits only
a log in which PAWS decides nothing. To show it, both readings must see the same TS.Recent:

* they cut the log at the same places (`recReads_proto_back`, `RfcFormTcpUniqPlaces`);
* both use timestamps, since the log holds the TSval an arrival was judged by (`agreed_tsOk`);
* the <SYN> that opens a connection again may carry two TSvals, and each reading may choose one; this
  side's <SYN,ACK> echoes the one that counts (`first_tsVal_eq`).

`old_tsval_refused` is the result: if one reading of a log uses PAWS, every reading of it has an old
segment refused. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## The timestamp state in the two readings -/

theorem tsState_snoc (a : Agreed) (p : List Event) (e : Event) :
    tsState a (p ++ [e]) = tsStep a (tsState a p) (p, e) := by
  unfold tsState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem tsOkNow_protoRel {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (rel : ProtoRel p₁ p₂)
    (used : a₁.tsOk = a₂.tsOk) : tsOkNow a₁ p₁ = tsOkNow a₂ p₂ := by
  unfold tsOkNow
  rw [handshakeSeen_protoRel rel, used, peerSyns_protoRel rel, ourSyns_protoRel rel]

theorem isHandshakeSyn_protoRel {p₁ p₂ : List Event} (rel : ProtoRel p₁ p₂) (x : Rx) :
    isHandshakeSyn p₁ x = isHandshakeSyn p₂ x := by
  unfold isHandshakeSyn
  rw [crossingSynAck_protoRel rel, peerSyns_protoRel rel]

private theorem tsStep_protoRel {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (rel : ProtoRel p₁ p₂)
    (used : a₁.tsOk = a₂.tsOk) (c : Option TsConn) (e : Event) :
    tsStep a₁ c (p₁, e) = tsStep a₂ c (p₂, e) := by
  cases e with
  | received x =>
    have syn : (peerSyn p₁).isNone = (peerSyn p₂).isNone := by
      have := peerSyn_isSome_protoRel rel
      cases one : peerSyn p₁ <;> cases two : peerSyn p₂ <;> simp_all
    show (rxEffect a₁ c p₁ x).2 = (rxEffect a₂ c p₂ x).2
    unfold rxEffect
    rw [syn, tsOkNow_protoRel rel used, tsOkNow_protoRel (rel.append [.received x]) used,
      isHandshakeSyn_protoRel rel, crossingSynAck_protoRel rel]
    cases (peerSyn p₂).isNone
    · cases c with
      | none => rfl
      | some c => cases tsOkNow a₂ p₂ <;> rfl
    · rfl
  | _ => rfl

/-- The timestamp state reads `Agreed` only through `tsOk`. -/
theorem tsState_same_log {a₁ a₂ : Agreed} (used : a₁.tsOk = a₂.tsOk) (p : List Event) :
    tsState a₁ p = tsState a₂ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih => rw [tsState_snoc, tsState_snoc, ih, tsStep_protoRel (.refl p) used]

/-- The start of a log that a <SYN> opens again, in two readings. -/
private structure SameStart (y₁ y₂ : Rx) : Prop where
  time : y₁.t = y₂.t
  bytes : y₁.bytes = y₂.bytes
  arrival : y₁.arrival = y₂.arrival
  taken₁ : y₁.d.action = .process
  taken₂ : y₂.d.action = .process
  queued : y₁.d.queued = []
  fin : y₁.seg.header.flags.fin = false
  syn : y₁.seg.isSyn = true

private theorem SameStart.rel {y₁ y₂ : Rx} (same : SameStart y₁ y₂) (q : List Event) :
    ProtoRel (.received y₁ :: q) (.received y₂ :: q) :=
  Or.inr ⟨y₁, y₂, q, rfl, rfl, same.time, same.bytes, same.arrival, same.taken₁, same.taken₂,
    same.queued, same.fin, same.syn⟩

private theorem SameStart.seg {y₁ y₂ : Rx} (same : SameStart y₁ y₂) : y₁.seg = y₂.seg := by
  unfold Rx.seg
  rw [same.arrival]

private theorem tsState_first (a : Agreed) {y : Rx} (syn : y.seg.isSyn = true)
    (taken : y.d.action = .process) : tsState a [.received y] = tsInitFrom y := by
  show (rxEffect a none [] y).2 = _
  simp [rxEffect, peerSyn, rxs, syn, taken]

private theorem tsState_same_start {a₁ a₂ : Agreed} (used : a₁.tsOk = a₂.tsOk) {y₁ y₂ : Rx}
    (same : SameStart y₁ y₂) (value : y₁.d.tsVal = y₂.d.tsVal) (q : List Event) :
    tsState a₁ (.received y₁ :: q) = tsState a₂ (.received y₂ :: q) := by
  induction q using List.reverseRecOn with
  | nil =>
    rw [tsState_first a₁ same.syn same.taken₁, tsState_first a₂ (same.seg ▸ same.syn) same.taken₂]
    unfold tsInitFrom
    rw [value, same.seg, same.time]
  | append_singleton q e ih =>
    rw [← List.cons_append, ← List.cons_append, tsState_snoc, tsState_snoc, ih,
      tsStep_protoRel (same.rel q) used]

/-- Until this side sends a <SYN> with a timestamp, TS.Recent is the TSval of the peer's <SYN>. -/
private theorem tsRecent_before_own_syn (a : Agreed) {y : Rx} {v : UInt32} (syn : y.seg.isSyn = true)
    (taken : y.d.action = .process) (value : y.d.tsVal = some v) (q : List Event)
    (none_ : (ourSyns q).any (fun s => !s.tsValues.isEmpty) = false) :
    ∃ c, tsState a (.received y :: q) = some c ∧ c.st.tsRecent = v := by
  induction q using List.reverseRecOn with
  | nil =>
    rw [tsState_first a syn taken, tsInitFrom, value]
    exact ⟨_, rfl, rfl⟩
  | append_singleton q e ih =>
    rw [ourSyns_append, List.any_append, Bool.or_eq_false_iff] at none_
    obtain ⟨c, state, recent⟩ := ih none_.1
    rw [← List.cons_append, tsState_snoc, state]
    cases e with
    | sent t =>
      refine ⟨_, rfl, ?_⟩
      unfold tsAfterSend
      dsimp only
      split <;> exact recent
    | received x =>
      have seen : (peerSyn (.received y :: q)).isNone = false := by
        simp [peerSyn, rxs, Event.rx?, syn, taken]
      have unused : tsOkNow a (.received y :: q) = false := by
        unfold tsOkNow
        rw [show ourSyns (.received y :: q) = ourSyns q from rfl, none_.1, Bool.and_false]
      refine ⟨{ c with lastSegmentMs := x.t }, ?_, recent⟩
      show (rxEffect a (some c) (.received y :: q) x).2 = _
      simp [rxEffect, seen, unused]
    | _ => exact ⟨c, rfl, recent⟩

/-! ## What the send rules say of this side's first <SYN> -/

section Rules

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}

private theorem sent_syn_no_rst {t : Tx} (rules : SendRules net cfg a p t)
    (syn : t.seg.header.flags.syn = true) : t.seg.header.flags.rst = false := by
  cases reset : t.seg.header.flags.rst with
  | false => rfl
  | true =>
    exfalso
    have answers := rules.2.2.1
    cases owed : owedReplies a p with
    | nil =>
      rw [owed] at answers
      have := (answers reset).2.2.2
      rw [syn] at this
      cases this
    | cons r rest =>
      rw [owed] at answers
      rcases answers with reply | ⟨_, some_⟩ | ⟨_, _, _, _, off⟩ | retry
      · cases r with
        | ack _ => exact absurd (reset.symm.trans reply.2.2.1) (by decide)
        | ackData => exact absurd (reset.symm.trans reply.2.2.1) (by decide)
        | synAck => exact absurd (reset.symm.trans reply.2.2.1) (by decide)
        | rst o => have off := reply.2.2.2.2.1; rw [syn] at off; cases off
      · obtain ⟨q, _, fits⟩ := List.any_eq_true.mp some_
        cases q with
        | rst o =>
          have off := (of_decide_eq_true fits).2.2.2.2.1
          rw [syn] at off
          cases off
        | _ => cases fits
      · rw [syn] at off
        cases off
      · unfold retryAckForm at retry
        split at retry
        · simp [bareAck, syn] at retry
        · cases retry

/-- This side's <SYN> after the peer's echoes TS.Recent. -/
private theorem sent_syn_echo {t : Tx} (rules : SendRules net cfg a p t)
    (syn : t.seg.header.flags.syn = true) (seen : (peerSyn p).isSome = true) {c : TsConn}
    (state : tsState a p = some c) {q : UInt32 × UInt32} (member : q ∈ t.seg.tsValues) :
    q.2 = c.st.tsRecent := by
  have reset := sent_syn_no_rst rules syn
  obtain ⟨-, -, -, -, initial, -, -, -, -, -, -, -, stamps, -⟩ := rules
  have ack : t.seg.header.flags.ack = true := by
    cases off : t.seg.header.flags.ack with
    | true => rfl
    | false =>
      have before := initial syn off
      unfold phase at before
      simp only [seen] at before
      rcases before with before | before <;> repeat' split at before
      all_goals contradiction
  rcases (stamps q member).2 ack with echo | ⟨on, _⟩
  · rw [state] at echo
    exact echo
  · rw [reset] at on
    cases on

/-- A log with a <SYN> of this side with Timestamps, split at the first one. -/
theorem split_at_own_stamped_syn : ∀ q : List Event,
    (ourSyns q).any (fun s => !s.tsValues.isEmpty) = true →
      ∃ pre t post, q = pre ++ .sent t :: post ∧
        (ourSyns pre).any (fun s => !s.tsValues.isEmpty) = false ∧
        t.seg.isSyn = true ∧ t.seg.tsValues.isEmpty = false
  | [], some_ => by cases some_
  | e :: q, some_ => by
    by_cases here : ∃ t, e = .sent t ∧ t.seg.isSyn = true ∧ t.seg.tsValues.isEmpty = false
    · obtain ⟨t, rfl, syn, stamped⟩ := here
      exact ⟨[], t, q, rfl, rfl, syn, stamped⟩
    · have head : (ourSyns [e]).any (fun s => !s.tsValues.isEmpty) = false := by
        cases e with
        | sent t =>
          cases syn : t.seg.isSyn with
          | false => simp [ourSyns, txs, Event.tx?, syn]
          | true =>
            cases stamped : t.seg.tsValues.isEmpty with
            | true => simp [ourSyns, txs, Event.tx?, syn, stamped]
            | false => exact absurd ⟨t, rfl, syn, stamped⟩ here
        | _ => rfl
      rw [← List.singleton_append, ourSyns_append, List.any_append, head, Bool.false_or] at some_
      obtain ⟨pre, t, post, rfl, none_, syn, stamped⟩ := split_at_own_stamped_syn q some_
      refine ⟨e :: pre, t, post, rfl, ?_, syn, stamped⟩
      rw [← List.singleton_append, ourSyns_append, List.any_append, head, none_]
      rfl

private theorem first_tsVal {y : Rx} {q : List Event}
    (meets : ∀ pe ∈ withPrefix (.received y :: q), EventOk net cfg a pe)
    (syn : y.seg.isSyn = true) (taken : y.d.action = .process) :
    if y.seg.header.flags.rst then y.d.tsVal = none
    else OptionChoice (y.seg.tsValues.map (·.1)) y.d.tsVal := by
  have recv : RecvOk net cfg a [] y :=
    (meets ([], .received y) (mem_withPrefix_of_getElem? _ (k := 0) rfl)).2.2.2.2.2.2
  have chosen := recv.2.2.1
  cases reset : y.seg.header.flags.rst with
  | true =>
    have other : isHandshakeSyn [] y = false := by simp [isHandshakeSyn, reset]
    rw [other] at chosen
    exact chosen
  | false =>
    have flag : y.seg.header.flags.syn = true := syn
    have hand : isHandshakeSyn [] y = true := by
      cases ack : y.seg.header.flags.ack <;>
        simp [isHandshakeSyn, taken, reset, Segment.isInitialSyn, Segment.isSynAck, flag, ack, peerSyns,
          rxs, withPrefix, withPrefixAux]
    rw [hand] at chosen
    exact chosen

/-- Two readings choose the same TSval of the <SYN> that opened the connection again, once this side
answered with a timestamp. -/
private theorem first_tsVal_eq {net₂ : Network} {a₂ : Agreed} {y₁ y₂ : Rx} (same : SameStart y₁ y₂)
    {q : List Event} (one : ∀ pe ∈ withPrefix (.received y₁ :: q), EventOk net cfg a pe)
    (two : ∀ pe ∈ withPrefix (.received y₂ :: q), EventOk net₂ cfg a₂ pe)
    (answered : (ourSyns q).any (fun s => !s.tsValues.isEmpty) = true) : y₁.d.tsVal = y₂.d.tsVal := by
  have syn₂ : y₂.seg.isSyn = true := same.seg ▸ same.syn
  have chosen₁ := first_tsVal one same.syn same.taken₁
  have chosen₂ := first_tsVal two syn₂ same.taken₂
  rw [← same.seg] at chosen₂
  cases reset : y₁.seg.header.flags.rst with
  | true =>
    rw [reset] at chosen₁ chosen₂
    exact Eq.trans chosen₁ (Eq.symm chosen₂)
  | false =>
    rw [reset] at chosen₁ chosen₂
    simp only [Bool.false_eq_true, ↓reduceIte] at chosen₁ chosen₂
    cases value₁ : y₁.d.tsVal with
    | none =>
      rw [value₁] at chosen₁
      cases value₂ : y₂.d.tsVal with
      | none => rfl
      | some v =>
        rw [value₂, show y₁.seg.tsValues.map (·.1) = [] from chosen₁] at chosen₂
        cases chosen₂
    | some v₁ =>
      rw [value₁] at chosen₁
      cases value₂ : y₂.d.tsVal with
      | none =>
        rw [value₂] at chosen₂
        rw [show y₁.seg.tsValues.map (·.1) = [] from chosen₂] at chosen₁
        cases chosen₁
      | some v₂ =>
        obtain ⟨pre, t, post, rfl, none_, syn, stamped⟩ := split_at_own_stamped_syn q answered
        obtain ⟨echo, member⟩ : ∃ q, q ∈ t.seg.tsValues := by
          cases values : t.seg.tsValues with
          | nil => rw [values] at stamped; cases stamped
          | cons q _ => exact ⟨q, List.mem_cons_self⟩
        have pins : ∀ {net : Network} {a : Agreed} {y : Rx} {v : UInt32},
            (∀ pe ∈ withPrefix (.received y :: (pre ++ .sent t :: post)), EventOk net cfg a pe) →
            y.seg.isSyn = true → y.d.action = .process → y.d.tsVal = some v → echo.2 = v := by
          intro net a y v meets first taken value
          have at_ : (.received y :: (pre ++ .sent t :: post))[pre.length + 1]? = some (.sent t) := by
            simp
          have ok := meets _ (mem_withPrefix_of_getElem? _ at_)
          rw [show (.received y :: (pre ++ .sent t :: post)).take (pre.length + 1) =
            .received y :: pre by simp] at ok
          have rules : SendRules net cfg a (.received y :: pre) t := ok.2.2.2.2.2.2.2.1
          obtain ⟨c, state, recent⟩ := tsRecent_before_own_syn a first taken value pre none_
          rw [← recent]
          exact sent_syn_echo rules syn (by simp [peerSyn, rxs, Event.rx?, first, taken]) state member
        rw [← pins one same.syn same.taken₁ value₁, ← pins two syn₂ same.taken₂ value₂]

/-- With RFC 5961 4.2, the only <SYN> processed after the peer's is an old <SYN,ACK>. -/
theorem second_syn_processed_acks {x : Rx} (recv : RecvOk net cfg a p x)
    (challenge : cfg.rfc5961Syn = true) (seen : (peerSyn p).isSome = true)
    (syn : x.seg.header.flags.syn = true) (reset : x.seg.header.flags.rst = false)
    (processed : x.d.action = .process) : x.seg.header.flags.ack = true := by
  cases acks : x.seg.header.flags.ack with
  | true => rfl
  | false =>
    exfalso
    have synced_ : ¬ SyncedActionOk cfg a p x .process := by
      intro ok
      unfold SyncedActionOk at ok
      simp only [reset, syn, acks, challenge, Bool.false_eq_true, ↓reduceIte, true_and, and_true] at ok
      cases back : relistens a p with
      | false => simp [back, ChallengeOk] at ok
      | true =>
        simp only [back, Bool.true_eq_false, ↓reduceIte] at ok
        repeat' split at ok
        all_goals cases ok
    have phase_cases : phase a p = .synReceived ∨ phase a p = .synchronized := by
      unfold phase
      simp only [seen]
      split <;> simp
    have action := recv.action
    split at action
    · rw [processed] at action
      cases action
    · unfold ActionOk at action
      rcases phase_cases with h | h <;>
        · simp only [h, reset, syn, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, processed,
            twReopenOk, false_and, and_false, reduceCtorEq, false_or, synced_, ChallengeOk, or_false] at action
          repeat' split at action
          all_goals simp_all

/-- A <SYN,ACK> that was processed is among the peer's <SYN>s. -/
private theorem peerSyns_synAck {q : List Event} {y : Rx} (among : y ∈ rxs q) (taken : y.d.action = .process)
    (synAck : y.seg.isSynAck = true) : (peerSyns q).any (·.isSynAck) = true := by
  obtain ⟨e, member, event⟩ := List.mem_filterMap.mp among
  cases e with
  | received x =>
    cases event
    obtain ⟨k, at_⟩ := List.getElem?_of_mem member
    have inside := mem_withPrefix_of_getElem? q at_
    unfold peerSyns
    cases found : (withPrefix q).findSome? fun pe =>
        match pe.2 with
        | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
        | _ => none with
    | none =>
      have := List.findSome?_eq_none_iff.mp found _ inside
      simp [synAck, taken] at this
    | some o =>
      obtain ⟨pe, -, here⟩ := List.exists_of_findSome?_eq_some found
      have own : o.isSynAck = true := by
        split at here
        · split at here
          · next is => cases here; exact ((Bool.and_eq_true _ _).mp is).1
          · cases here
        · cases here
      exact List.any_eq_true.mpr ⟨o, List.mem_filterMap.mpr
        ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), found⟩, own⟩
  | _ => cases event

/-- Without a <SYN,ACK> of the peer, its only <SYN> is the first initial one. -/
private theorem peerSyns_of_no_synAck {q : List Event} {o : Segment} (member : o ∈ peerSyns q)
    (noSynAck : (peerSyns q).any (·.isSynAck) = false) : peerInitialSyn q = some o := by
  have not_ := List.any_eq_false.mp noSynAck o member
  unfold peerSyns at member
  obtain ⟨found, among, some_⟩ := List.mem_filterMap.mp member
  simp only [List.mem_cons, List.not_mem_nil, or_false, id] at among some_
  rcases among with rfl | rfl
  · exact some_
  · obtain ⟨pe, -, here⟩ := List.exists_of_findSome?_eq_some some_
    split at here
    · split at here
      · next is => cases here; exact absurd ((Bool.and_eq_true _ _).mp is).1 not_
      · cases here
    · cases here

/-- Before the peer's <SYN,ACK>, the <SYN> that opened the connection is an initial one. -/
private theorem peerInitialSyn_of_no_synAck {q r : List Event} (seen : (peerSyn q).isSome = true)
    (noSynAck : (peerSyns (q ++ r)).any (·.isSynAck) = false) : ∃ s, peerInitialSyn q = some s := by
  obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp seen
  have among := List.mem_of_find?_eq_some found
  have is := List.find?_some (p := fun r : Rx => r.seg.isSyn && r.d.action == .process) found
  simp only [Bool.and_eq_true, beq_iff_eq] at is
  have syn : y.seg.header.flags.syn = true := is.1
  cases acks : y.seg.header.flags.ack with
  | false =>
    cases initial : peerInitialSyn q with
    | some s => exact ⟨s, rfl⟩
    | none =>
      unfold peerInitialSyn at initial
      have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp initial) y among
      simp [Segment.isInitialSyn, syn, acks, is.2] at this
  | true =>
    have wide : y ∈ rxs (q ++ r) := by
      unfold rxs at among ⊢
      rw [List.filterMap_append]
      exact List.mem_append_left _ among
    rw [peerSyns_synAck wide is.2 (by simp [Segment.isSynAck, syn, acks])] at noSynAck
    cases noSynAck

/-- In a connection log, all of this side's <SYN,ACK>s before the peer's <SYN,ACK> carry Timestamps, or none does. -/
private theorem own_syns_alike_before {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {ecfg : EndpointConfig} {tr : List (Entry Message)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm ecfg a tr reopened offer handedOff cookie) (k : Nat)
    (noSynAck : (peerSyns ((proj tr).take k)).any (·.isSynAck) = false)
    (passive : (ourSyns ((proj tr).take k)).any (·.isInitialSyn) = false) :
    ∃ b, ∀ o ∈ ourSyns ((proj tr).take k), (!o.tsValues.isEmpty) = b := by
  have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨n, same⟩ := proj_take tr k
  rw [same] at noSynAck passive ⊢
  refine own_syns_alike trace.1 trace.timestampOfferOk n (fun j x m less at_ synAck => ?_) passive
  have flags := (Bool.and_eq_true _ _).mp synAck
  have seen := ((events _ (sent_withPrefix at_)).sent_rules.2.2.2.2.2.1 flags.1 flags.2).1
  have longer : proj (tr.take n) = proj (tr.take j) ++ proj ((tr.take n).drop j) := by
    conv_lhs => rw [← List.take_append_drop j (tr.take n), List.take_take, Nat.min_eq_left (Nat.le_of_lt less)]
    simp [proj, List.filterMap_append]
  rw [longer] at noSynAck
  exact peerInitialSyn_of_no_synAck seen noSynAck

/-- Timestamps are agreed once a <SYN> of this side had them, when the peer's initial <SYN> had them and the
<SYN>s crossed, or when no <SYN> of either side lacks them. -/
theorem tsOk_of_stamped_syns {v : IpVersion} {r : Nat} (agreed : AgreedOk v r p a) (shaken : handshakeSeen p = true)
    (ours : (ourSyns p).any (fun o => !o.tsValues.isEmpty) = true)
    (crossed : crossingSyns p = true → (peerSyns p).any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true)
    (plain : crossingSyns p = false → (peerSyns p).any (·.tsValues.isEmpty) = false ∧
      (ourSyns p).any (·.tsValues.isEmpty) = false) : a.tsOk = true := by
  have fixed := (agreed.2 shaken).2
  cases crossing : crossingSyns p with
  | true =>
    have initial := crossed crossing
    have theirs : (peerSyns p).any (fun o => !o.tsValues.isEmpty) = true := by
      obtain ⟨o, member, both⟩ := List.any_eq_true.mp initial
      exact List.any_eq_true.mpr ⟨o, member, ((Bool.and_eq_true _ _).mp both).2⟩
    simp only [crossing, theirs, ours, Bool.and_self, ↓reduceIte] at fixed
    exact fixed initial
  | false =>
    obtain ⟨theirs, mine⟩ := plain crossing
    simp only [crossing, theirs, mine, Bool.false_eq_true, or_self, and_false, false_or, ↓reduceIte] at fixed
    exact fixed.1

/-- An arrival judged by a TSval, once timestamps are in use in one reading, is on a connection that uses
them in every reading. -/
private theorem agreed_tsOk {a₂ : Agreed} {x : Rx} {v : UInt32} (recv : RecvOk net cfg a p x)
    (agreed : AgreedOk net.version cfg.rcvShiftWanted p a) (challenge : cfg.rfc5961Syn = true)
    (alike : (peerSyns p).any (·.isSynAck) = false → (ourSyns p).any (·.isInitialSyn) = false →
      ∃ b, ∀ o ∈ ourSyns p, (!o.tsValues.isEmpty) = b)
    (seen : (peerSyn p).isSome = true) (used : tsOkNow a₂ p = true) (value : x.d.tsVal = some v) :
    a.tsOk = true := by
  have chosen := recv.2.2.1
  unfold tsOkNow at used
  simp only [Bool.and_eq_true] at used
  obtain ⟨⟨⟨shaken, -⟩, theirs⟩, ours⟩ := used
  cases hand : isHandshakeSyn p x with
  | false =>
    rw [hand, value] at chosen
    simp only [Bool.false_eq_true, ↓reduceIte, PawsTsInput] at chosen
    split at chosen
    · next now =>
      unfold tsOkNow at now
      simp only [Bool.and_eq_true] at now
      exact now.1.1.2
    · cases chosen
  | true =>
    unfold isHandshakeSyn at hand
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hand
    obtain ⟨⟨taken, reset⟩, kind⟩ := hand
    have syn : x.seg.header.flags.syn = true := by
      rcases kind with ⟨kind, -⟩ | ⟨kind, -⟩
      · exact ((Bool.and_eq_true _ _).mp kind).1
      · exact ((Bool.and_eq_true _ _).mp kind).1
    have acks : x.seg.header.flags.ack = true := by
      rcases taken with processed | crossed
      · exact second_syn_processed_acks recv challenge seen syn reset processed
      · have tests := crossingSynAckTests_of crossed
        unfold crossingSynAckTests at tests
        split at tests <;> simp_all [Segment.isSynAck]
    have noSynAck : (peerSyns p).any (·.isSynAck) = false := by
      rcases kind with ⟨kind, -⟩ | ⟨-, none_⟩
      · simp [Segment.isInitialSyn, acks] at kind
      · exact none_
    obtain ⟨o, member, stamped⟩ := List.any_eq_true.mp theirs
    have first := peerSyns_of_no_synAck member noSynAck
    refine tsOk_of_stamped_syns agreed shaken ours (fun _ => List.any_eq_true.mpr ⟨o, member, ?_⟩)
      fun crossing => ⟨?_, ?_⟩
    · obtain ⟨r, found, rfl⟩ := Option.map_eq_some_iff.mp first
      have initial := List.find?_some (p := fun r : Rx => r.seg.isInitialSyn && r.d.action == .process) found
      rw [((Bool.and_eq_true _ _).mp initial).1, stamped]
      rfl
    · refine List.any_eq_false.mpr fun o' member' empty => ?_
      cases Option.some.inj ((peerSyns_of_no_synAck member' noSynAck).symm.trans first)
      rw [empty] at stamped
      cases stamped
    · have passive : (ourSyns p).any (·.isInitialSyn) = false := by
        have opened : (rxs p).any (fun r => r.seg.isInitialSyn && r.d.action == .process) = true := by
          obtain ⟨r, found, -⟩ := Option.map_eq_some_iff.mp first
          exact List.any_eq_true.mpr ⟨r, List.mem_of_find?_eq_some found,
            List.find?_some (p := fun r : Rx => r.seg.isInitialSyn && r.d.action == .process) found⟩
        unfold crossingSyns at crossing
        rwa [opened, Bool.and_true] at crossing
      obtain ⟨b, same⟩ := alike noSynAck passive
      obtain ⟨o₁, member₁, with_⟩ := List.any_eq_true.mp ours
      refine List.any_eq_false.mpr fun o₂ member₂ without => ?_
      have := (same o₁ member₁).trans (same o₂ member₂).symm
      rw [with_, without] at this
      cases this

end Rules

/-! ## Every reading -/

/-- If one reading `xs₁` of a log uses PAWS on all its connections, then in every reading of it an arrival
with a TSval older than a TS.Recent recorded in the last 24 days is refused, and not processed. -/
theorem old_tsval_refused {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    (reopens : AllReopenClean xs₁) (listens : AllListenStartClean xs₁)
    (challenge : (cfgOf secret).rfc5961Syn = true)
    (paws : ∀ c ∈ xs₁, c.agreed.pawsEnabled = true) {c₂ : Inc Message} (member : c₂ ∈ xs₂)
    {i : Nat} {x : Rx} {c : TsConn} {v : UInt32} (at₂ : c₂.proto[i]? = some (.received x))
    (seen : (peerSyn (c₂.proto.take i)).isSome = true)
    (used : tsOkNow c₂.agreed (c₂.proto.take i) = true)
    (state : tsState c₂.agreed (c₂.proto.take i) = some c) (valid : c.st.tsRecentValid = true)
    (reset : x.seg.header.flags.rst = false) (value : x.d.tsVal = some v)
    (old : lt32 v c.st.tsRecent = true) (recent : x.t ≤ c.lastRecordMs + tsIdleLimitMs) :
    x.d.verdict = .rejectSendAck ∧ x.d.action ≠ .process := by
  have used' := used
  unfold tsOkNow at used'
  simp only [Bool.and_eq_true] at used'
  obtain ⟨⟨⟨-, on₂⟩, -⟩, stamped⟩ := used'
  have answered : (ourSyns c₂.proto).any (fun s => !s.tsValues.isEmpty) = true := by
    rw [← List.take_append_drop i c₂.proto, ourSyns_append, List.any_append, stamped]
    rfl
  have own : pevs c₂ ≠ [] := fun none_ => by
    rw [proto_eq_carried_append_pevs, none_, List.append_nil, no_own_syn_carried two member] at answered
    cases answered
  obtain ⟨c₁, member₁, rel⟩ := recReads_proto_back one two reopens listens member own
  obtain ⟨net₁, -, -, trace₁⟩ := one.2.2.2.2.2.2.2.2 c₁ member₁
  obtain ⟨net₂, -, -, trace₂⟩ := two.2.2.2.2.2.2.2.2 c₂ member
  have valid₁ := trace₁.2.2.2.2.1
  have events₁ := valid₁.2.2.2.2.2.2.2.2.2.2
  have events₂ := trace₂.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  cases i with
  | zero => cases seen
  | succ j =>
    have at₁ : c₁.proto[j + 1]? = some (.received x) := by
      rw [rel.getElem?_pos (Nat.succ_pos j)]
      exact at₂
    have within : j + 1 ≤ c₁.proto.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp at₁).1
    have before := rel.take (j + 1)
    have recv₁ : RecvOk net₁ (cfgOf secret) c₁.agreed (c₁.proto.take (j + 1)) x :=
      (events₁ _ (mem_withPrefix_of_getElem? _ at₁)).2.2.2.2.2.2
    have seen₁ : (peerSyn (c₁.proto.take (j + 1))).isSome = true := by
      rw [peerSyn_isSome_protoRel before]
      exact seen
    have on₁ := agreed_tsOk recv₁ (agreedOk_of_validTraceUntimed_prefix valid₁ (Nat.succ_pos j) within)
      challenge (own_syns_alike_before trace₁ (j + 1)) seen₁ ((tsOkNow_protoRel before rfl).trans used) value
    have both : c₁.agreed.tsOk = c₂.agreed.tsOk := on₁.trans on₂.symm
    have state₁ : tsState c₁.agreed (c₁.proto.take (j + 1)) = some c := by
      rcases rel with same | ⟨y₁, y₂, q, log₁, log₂, time, bytes, arrival, taken₁, taken₂, queued, fin, syn⟩
      · rw [same, tsState_same_log both]
        exact state
      · have start : SameStart y₁ y₂ := ⟨time, bytes, arrival, taken₁, taken₂, queued, fin, syn⟩
        change ∀ pe ∈ withPrefix c₁.proto, _ at events₁
        change ∀ pe ∈ withPrefix c₂.proto, _ at events₂
        rw [log₁] at events₁
        rw [log₂] at events₂ answered state
        rw [log₁, List.take_succ_cons,
          tsState_same_start both start (first_tsVal_eq start events₁ events₂ answered)]
        exact state
    exact recv₁.old_tsval_refused (paws c₁ member₁) seen₁ ((tsOkNow_protoRel before both).trans used)
      state₁ valid reset value old recent

end Uniq
end HostCalls
end TcpProtoSpec
