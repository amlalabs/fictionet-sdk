import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # `ProtoRel` and the protocol functions it preserves -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Predicates and `ProtoRel` -/

/-- When `crossingSyns p = false`, all of our SYNs agree on whether they carry
Window Scale and all of the peer's SYNs agree on whether they carry Window Scale. -/
def SynsWsConsistent (p : List Event) : Prop :=
  crossingSyns p = false →
    (∀ s1 ∈ ourSyns p, ∀ s2 ∈ ourSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ peerSyns p, ∀ s2 ∈ peerSyns p, s1.wsValues.isEmpty = s2.wsValues.isEmpty)

/-- Every reopened incarnation in `cs` carries a clean initial SYN (`queued = []`,
`fin = false`). -/
def AllReopenClean {Message : Type} (cs : List (Inc Message)) : Prop :=
  ∀ c ∈ cs, ∀ y m,
    (c.start = .reopened ∧ c.carried.getLast? = some (.entry (.received y m))) →
    y.d.queued = [] ∧ y.seg.header.flags.fin = false

/-- Every passive `SYN-RECEIVED` incarnation that ends with `nextStart = .listen`
had no protocol events before its initial SYN (`proj (entries (startPrefix ...)) = []`). -/
def AllListenStartClean {Message : Type} (cs : List (Inc Message)) : Prop :=
  ∀ c ∈ cs, nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = []

/-- Two protocol logs are either identical, or both start with the same reopened
SYN arrival (identical `t`, `bytes`, `arrival`, `d.action = .process`, with `y₁`
a clean SYN: `isSyn = true`, `queued = []`, `fin = false`) followed by the exact
same tail of events. -/
def ProtoRel (p₁ p₂ : List Event) : Prop :=
  p₁ = p₂ ∨
  ∃ y₁ y₂ tail,
    p₁ = .received y₁ :: tail ∧ p₂ = .received y₂ :: tail ∧
    y₁.t = y₂.t ∧ y₁.bytes = y₂.bytes ∧ y₁.arrival = y₂.arrival ∧
    y₁.d.action = .process ∧ y₂.d.action = .process ∧
    y₁.d.queued = [] ∧ y₁.seg.header.flags.fin = false ∧ y₁.seg.isSyn = true

theorem ProtoRel.refl (p : List Event) : ProtoRel p p := Or.inl rfl

/-- Two readings start a connection log the same way, except that where one
returns to LISTEN the other may start afresh (`Follows`, `ToListenOk`). -/
def StartRel (s₁ s₂ : Start) : Prop :=
  s₁ = s₂ ∨ ((s₁ = .listen ∨ s₁ = .fresh) ∧ (s₂ = .listen ∨ s₂ = .fresh))

theorem StartRel.reopened_iff {s₁ s₂ : Start} (h : StartRel s₁ s₂) :
    s₁ = .reopened ↔ s₂ = .reopened := by
  rcases h with rfl | ⟨h1 | h1, h2 | h2⟩ <;> simp_all

theorem StartRel.isReopened_eq {s₁ s₂ : Start} (h : StartRel s₁ s₂) :
    s₁.isReopened = s₂.isReopened := by
  rcases h with rfl | ⟨h1 | h1, h2 | h2⟩ <;> simp_all [Start.isReopened]

theorem ProtoRel.length {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) : p₁.length = p₂.length := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl, -⟩
  · rfl
  · rfl

theorem ProtoRel.append {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) (q : List Event) :
    ProtoRel (p₁ ++ q) (p₂ ++ q) := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨y₁, y₂, tail ++ q, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem ProtoRel.take {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) (k : Nat) :
    ProtoRel (p₁.take k) (p₂.take k) := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl rfl
  · cases k with
    | zero => exact Or.inl rfl
    | succ k' => exact Or.inr ⟨y₁, y₂, tail.take k', rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem ProtoRel.dropLast {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    ProtoRel p₁.dropLast p₂.dropLast := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl rfl
  · cases tail with
    | nil => exact Or.inl rfl
    | cons x rest =>
      exact Or.inr ⟨y₁, y₂, (x :: rest).dropLast, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem ProtoRel.getElem?_pos {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) {i : Nat} (hi : 0 < i) :
    p₁[i]? = p₂[i]? := by
  rcases h with rfl | ⟨_, _, tail, rfl, rfl, -⟩
  · rfl
  · cases i with
    | zero => omega
    | succ i' => rfl

theorem ProtoRel.getLast?_of_two {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂)
    (h2 : p₁ = p₂ ∨ 2 ≤ p₁.length) : p₁.getLast? = p₂.getLast? := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩
  · rfl
  · rcases h2 with heq | hlen
    · rw [heq]
    · cases tail with
      | nil => simp at hlen
      | cons x rest => simp

/-! ## `withPrefix` helpers -/

theorem withPrefixAux_append_snoc (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

theorem withPrefix_snoc (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_append_snoc [] xs e

theorem withPrefix_take_snoc (xs : List Event) {k : Nat} {e : Event} (hk : xs[k]? = some e) :
    xs.take (k + 1) = xs.take k ++ [e] := by
  rw [List.take_add_one, hk, Option.toList_some]

theorem lt32_irrefl (x : UInt32) : lt32 x x = false := by
  unfold lt32 SerialArithmetic.classify
  split <;> simp

theorem mem_withPrefix_of_getElem? (xs : List Event) {k : Nat} {e : Event} (hk : xs[k]? = some e) :
    (xs.take k, e) ∈ withPrefix xs := by
  have hsplit : xs = xs.take (k + 1) ++ xs.drop (k + 1) := (List.take_append_drop (k + 1) xs).symm
  have hwp : ∀ (acc a b : List Event), withPrefixAux acc (a ++ b) =
      withPrefixAux acc a ++ withPrefixAux (acc ++ a) b := by
    intro acc a b
    induction a generalizing acc with
    | nil => simp [withPrefixAux]
    | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]
  unfold withPrefix
  have h1 : withPrefixAux [] xs = withPrefixAux [] (xs.take (k + 1) ++ xs.drop (k + 1)) := by
    rw [← hsplit]
  rw [h1, hwp [] (xs.take (k + 1)) (xs.drop (k + 1)), withPrefix_take_snoc xs hk,
    withPrefixAux_append_snoc]
  simp

/-! ## `ProtoRel` invariance of protocol functions -/

theorem lastRxTx_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    awaitingRstClose p₁ = awaitingRstClose p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, -, ha1, ha2, -, -⟩
  · rfl
  · unfold awaitingRstClose lastRxTx
    simp only [List.filter_cons, List.getLast?_cons]
    cases hfilt : tail.filter (fun e => match e with | .sent _ | .received _ => true | _ => false) with
    | nil => simp [ha1, ha2]
    | cons x rest => simp

theorem ended_snoc (p : List Event) (e : Event) :
    ended (p ++ [e]) = (ended p || match e with
      | .closed _ _ => true
      | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
      | .sent _ => awaitingRstClose p
      | _ => false) := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  cases e <;> simp

theorem ended_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    ended p₁ = ended p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, h3, ha1, ha2, hq, hf, hsyn⟩
  · rfl
  · induction tail using List.reverseRecOn with
    | nil => simp [ended, withPrefix, withPrefixAux, ha1, ha2]
    | append_singleton ts e ih =>
      have hpr : ProtoRel (.received y₁ :: ts) (.received y₂ :: ts) :=
        Or.inr ⟨y₁, y₂, ts, rfl, rfl, h1, h2, h3, ha1, ha2, hq, hf, hsyn⟩
      rw [← List.cons_append, ← List.cons_append, ended_snoc, ended_snoc, ih,
        lastRxTx_protoRel hpr]

theorem txs_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    txs p₁ = txs p₂ := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl, -⟩
  · rfl
  · rfl

theorem ourSyns_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    ourSyns p₁ = ourSyns p₂ := by
  unfold ourSyns; rw [txs_protoRel h]

theorem peerSyn_seg_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    (peerSyn p₁).map (·.seg) = (peerSyn p₂).map (·.seg) := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, -, -⟩
  · rfl
  · unfold peerSyn rxs
    have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    simp only [List.filterMap_cons, Event.rx?, List.find?_cons, hseg, ha1, ha2]
    split <;> simp [hseg]

theorem peerSyn_isSome_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    (peerSyn p₁).isSome = (peerSyn p₂).isSome := by
  have := congrArg Option.isSome (peerSyn_seg_protoRel h)
  simpa using this

theorem handshakeSeen_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    handshakeSeen p₁ = handshakeSeen p₂ := by
  unfold handshakeSeen
  rw [peerSyn_isSome_protoRel h, ourSyns_protoRel h]

theorem rxs_any_initialSyn_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    (rxs p₁).any (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p₂).any (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, -, -⟩
  · rfl
  · have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    simp [rxs, Event.rx?, hseg, ha1, ha2]

theorem crossingSyns_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    crossingSyns p₁ = crossingSyns p₂ := by
  unfold crossingSyns
  rw [ourSyns_protoRel h, rxs_any_initialSyn_protoRel h]

/-! ## `sndState` core independence from `Agreed` and `ProtoRel` -/

/-- The four `SndState` fields that do not depend on `Agreed`. -/
def SndCoreEq (s₁ s₂ : SndState) : Prop :=
  s₁.iss = s₂.iss ∧ s₁.una = s₂.una ∧ s₁.nxt = s₂.nxt ∧ s₁.synAcked = s₂.synAcked

theorem sndStep_core_eq (a₁ a₂ : Agreed) {s₁ s₂ : SndState} (hs : SndCoreEq s₁ s₂)
    (p₁ p₂ : List Event) (e : Event) :
    SndCoreEq (sndStep a₁ s₁ (p₁, e)) (sndStep a₂ s₂ (p₂, e)) := by
  obtain ⟨hi, hu, hn, ha⟩ := hs
  cases e with
  | sent t =>
    have hka : keepAliveForm s₁ t.seg = keepAliveForm s₂ t.seg := by
      simp [keepAliveForm, ha, hu, hn]
    unfold sndStep
    simp only [hka]
    by_cases hskip : (t.seg.header.flags.rst || keepAliveForm s₂ t.seg) = true
    · simp only [hskip, ↓reduceIte]; exact ⟨hi, hu, hn, ha⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      cases h1 : s₁.iss with
      | none =>
        have h2 : s₂.iss = none := hi.symm.trans h1
        simp only [h2]
        by_cases hsyn : t.seg.isSyn = true
        · simp only [hsyn, ↓reduceIte]; exact ⟨rfl, rfl, rfl, ha⟩
        · simp only [hsyn, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi, hu, hn, ha⟩
      | some v =>
        have h2 : s₂.iss = some v := hi.symm.trans h1
        simp only [h2]
        exact ⟨rfl, hu, by rw [hn], ha⟩
  | received r =>
    unfold sndStep
    simp only [hi, hu, hn, ha]
    by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && s₂.iss.isSome) = true
    · simp only [h1, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2a : (r.d.action == .process && r.seg.isInitialSyn && s₂.iss.isSome && s₁.wnd.isNone) = true <;>
      by_cases h2b : (r.d.action == .process && r.seg.isInitialSyn && s₂.iss.isSome && s₂.wnd.isNone) = true <;>
      simp [h2a, h2b, SndCoreEq, hi, hu, hn, ha]
  | _ => exact ⟨hi, hu, hn, ha⟩

theorem sndState_core_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    SndCoreEq (sndState a₁ p₁) (sndState a₂ p₂) := by
  have hgen : ∀ (s₁ s₂ : SndState) (acc₁ acc₂ xs : List Event),
      SndCoreEq s₁ s₂ →
      SndCoreEq ((withPrefixAux acc₁ xs).foldl (sndStep a₁) s₁)
                ((withPrefixAux acc₂ xs).foldl (sndStep a₂) s₂) := by
    intro s₁ s₂ acc₁ acc₂ xs
    induction xs generalizing s₁ s₂ acc₁ acc₂ with
    | nil => intro hs; exact hs
    | cons x rest ih =>
      intro hs
      simp only [withPrefixAux, List.foldl_cons]
      exact ih _ _ _ _ (sndStep_core_eq a₁ a₂ hs acc₁ acc₂ x)
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩
  · exact hgen SndState.init SndState.init [] [] p₁ ⟨rfl, rfl, rfl, rfl⟩
  · unfold sndState withPrefix
    simp only [withPrefixAux, List.foldl_cons, sndStep, SndState.init, Option.isSome_none,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact hgen SndState.init SndState.init [.received y₁] [.received y₂] tail ⟨rfl, rfl, rfl, rfl⟩

theorem crossingAckSeen_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    crossingAckSeen p₁ = crossingAckSeen p₂ := by
  have hsa : ourSynAcked p₁ = ourSynAcked p₂ := by
    let a : Agreed := { sendMss := 0, rcvShift := 0, sndShift := 0, tsOk := false }
    rw [ourSynAcked_eq a, ourSynAcked_eq a]
    exact (sndState_core_eq a a h).2.2.2
  unfold crossingAckSeen
  rw [txs_protoRel h, hsa]

theorem crossingSynAckTests_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) (r : Rx) :
    crossingSynAckTests p₁ r = crossingSynAckTests p₂ r := by
  have hfin : ourFinSeq p₁ = ourFinSeq p₂ := by unfold ourFinSeq; rw [txs_protoRel h]
  have hsa : ourSynAcked p₁ = ourSynAcked p₂ := by
    let a : Agreed := { sendMss := 0, rcvShift := 0, sndShift := 0, tsOk := false }
    rw [ourSynAcked_eq a, ourSynAcked_eq a]
    exact (sndState_core_eq a a h).2.2.2
  unfold crossingSynAckTests
  rw [txs_protoRel h, crossingAckSeen_protoRel h, hfin, hsa]
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, -, -⟩
  · rfl
  · have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    cases (txs (.received y₂ :: tail)).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some ours =>
      simp only [rxs, List.filterMap_cons, Event.rx?, List.find?_cons, hseg, ha1, ha2]
      cases y₂.seg.isInitialSyn <;> simp [hseg]

theorem handshakeSynAck_any_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    (withPrefix p₁).any handshakeSynAckTest = (withPrefix p₂).any handshakeSynAckTest := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, har, ha1, ha2, hq, hf, hsyn⟩
  · rfl
  · have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    have hgen : ∀ (a₁ a₂ xs : List Event), ProtoRel a₁ a₂ →
        (withPrefixAux a₁ xs).any handshakeSynAckTest =
          (withPrefixAux a₂ xs).any handshakeSynAckTest := by
      intro a₁ a₂ xs
      induction xs generalizing a₁ a₂ with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro hpr
        simp only [withPrefixAux, List.any_cons]
        rw [ih (a₁ ++ [x]) (a₂ ++ [x]) (hpr.append [x])]
        cases x with
        | received r => simp only [handshakeSynAckTest, crossingSynAckTests_protoRel hpr r]
        | _ => rfl
    unfold withPrefix
    simp only [withPrefixAux, List.any_cons, List.nil_append]
    rw [hgen [.received y₁] [.received y₂] tail
      (Or.inr ⟨y₁, y₂, [], rfl, rfl, h1, h2, har, ha1, ha2, hq, hf, hsyn⟩)]
    simp only [handshakeSynAckTest, hseg, ha1, ha2, beq_self_eq_true, Bool.true_or, Bool.and_true]

theorem crossingSynAck_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) (r : Rx) :
    crossingSynAck p₁ r = crossingSynAck p₂ r := by
  unfold crossingSynAck
  rw [crossingSynAckTests_protoRel h r, handshakeSynAck_any_protoRel h]

theorem peerSyns_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    peerSyns p₁ = peerSyns p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, h1, h2, har, ha1, ha2, hq, hf, hsyn⟩
  · rfl
  · have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    unfold peerSyns
    have hsyn_opt : ((rxs (.received y₁ :: tail)).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg) =
        ((rxs (.received y₂ :: tail)).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg) := by
      simp only [rxs, List.filterMap_cons, Event.rx?, List.find?_cons, hseg, ha1, ha2]
      split <;> simp [hseg]
    let f : List Event × Event → Option Segment := fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none
    have hsynAck : (withPrefix (.received y₁ :: tail)).findSome? f =
        (withPrefix (.received y₂ :: tail)).findSome? f := by
      have hgen : ∀ (a₁ a₂ xs : List Event), ProtoRel a₁ a₂ →
          (withPrefixAux a₁ xs).findSome? f = (withPrefixAux a₂ xs).findSome? f := by
        intro a₁ a₂ xs
        induction xs generalizing a₁ a₂ with
        | nil => intro _; rfl
        | cons x rest ih =>
          intro hpr
          simp only [withPrefixAux, List.findSome?_cons]
          have hstep := ih (a₁ ++ [x]) (a₂ ++ [x]) (hpr.append [x])
          cases x with
          | received r =>
            dsimp only [f]
            rw [crossingSynAck_protoRel hpr r]
            by_cases hc : (r.seg.isSynAck && (r.d.action == .process || crossingSynAck a₂ r)) = true
            · simp [hc]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact hstep
          | _ => exact hstep
      unfold withPrefix
      simp only [withPrefixAux, List.findSome?_cons]
      dsimp only [f]
      simp only [hseg, ha1, ha2, beq_self_eq_true, Bool.true_or, Bool.and_true]
      by_cases hsa : y₂.seg.isSynAck = true
      · simp [hsa]
      · simp only [hsa, ↓reduceIte]
        exact hgen [.received y₁] [.received y₂] tail
          (Or.inr ⟨y₁, y₂, [], rfl, rfl, h1, h2, har, ha1, ha2, hq, hf, hsyn⟩)
    change [((rxs (.received y₁ :: tail)).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg),
        (withPrefix (.received y₁ :: tail)).findSome? f].filterMap id =
      [((rxs (.received y₂ :: tail)).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg),
        (withPrefix (.received y₂ :: tail)).findSome? f].filterMap id
    rw [hsyn_opt, hsynAck]

theorem windowScaleSeen_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    windowScaleSeen p₁ = windowScaleSeen p₂ := by
  unfold windowScaleSeen
  rw [ourSyns_protoRel h, peerSyns_protoRel h]

theorem ourFinSeq_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    ourFinSeq p₁ = ourFinSeq p₂ := by
  unfold ourFinSeq; rw [txs_protoRel h]

theorem established_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    established a₁ p₁ = established a₂ p₂ := by
  unfold established
  rw [peerSyn_isSome_protoRel h, (sndState_core_eq a₁ a₂ h).2.2.2]

theorem phase_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    phase a₁ p₁ = phase a₂ p₂ := by
  unfold phase
  rw [established_eq a₁ a₂ h, peerSyn_isSome_protoRel h, ourFinSeq_protoRel h, ourSyns_protoRel h]

end Uniq
end HostCalls
end TcpProtoSpec
