import RfcFormTcpCalls

/-! # Uniqueness of protocol boundaries and `needsAck` / `acksRx` across `HostReads`

Given a host log `l` read by `cs₁` (`HostReads ... (toHostLog l) cs₁`) and an
`Own`-extended log `l ++ ext` read by `cs₂` (`HostReads ... (toHostLog (l ++ ext)) cs₂`),
proves that:

1. **Protocol boundary alignment (`recReads_proto_align`):** Every incarnation
   `c₁ ∈ cs₁ nm` with non-empty protocol log aligns with an incarnation `c₂ ∈ cs₂ nm`
   via `ProtoRel` (exact equality on `c₁.proto`, or matching carried reopened SYN
   head with identical tail), extended on the right when `c₁` is live (`ended = false`).
   Moreover, a live last incarnation `c₁` maps to a non-superseded `c₂` whenever `ext`
   is `Own` (no `.received` events).

2. **`rcvShiftNow` / `sentAcks` / `receiveState` / `needsAck` / `acksRx` agreement:**
   * `sndState`'s `(iss, una, nxt, synAcked)` — hence `established` and `phase` —
     are independent of `a : Agreed` and invariant across `ProtoRel`.
   * Under `SynsWsConsistent c₁.proto` (`crossingSyns = false →` all `ourSyns` and
     all `peerSyns` agree on `wsValues.isEmpty`), `AgreedOk` at prefix `c₁.proto`
     uniquely fixes `rcvShiftNow a₁ q = rcvShiftNow a₂ q'` for every prefix `q` of
     `c₁.proto`.
   * Under `AllReopenClean (cs₁ nm)` (reopened carried SYN has `y.d.queued = []`
     and `y.seg.header.flags.fin = false`), `needsAck` and `acksRx` agree identically
     between `c₁` and `c₂` at every arrival in `c₁.proto`.

3. **Master extraction theorems from `HostCalls.form.Recoverable`:**
   * `ackDeadlinesOkCalls_of_recoverable`: `AckDeadlinesOkCalls l nm c₁.agreed c₁.proto`
     for every `c₁ ∈ cs₁ nm`.
   * `unacked_needsAck_deadline_of_recoverable`: every `needsAck` arrival in a live
     last incarnation `c₁` is either already acknowledged in `c₁.proto` (within
     `< r.t + ackDelayMs` or `AckDeferredBelow l nm r`), or `t' < r.t + ackDelayMs`,
     or `AckDeferredBelow l nm r`.
-/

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
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, -, -⟩
  · rfl
  · have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    unfold crossingAckSeen
    have htx : txs (.received y₁ :: tail) = txs (.received y₂ :: tail) := rfl
    rw [htx]
    cases (txs (.received y₂ :: tail)).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some ours =>
      simp only [rxs, List.filterMap_cons, Event.rx?, List.any_cons, hseg, ha1, ha2]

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

/-! ## Monotonicity of `handshakeSeen` / `windowScaleSeen` and `rcvShiftNow` uniqueness -/

theorem ourSyns_append (p q : List Event) : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  simp [ourSyns, txs, List.filterMap_append, List.filter_append]

theorem peerSyn_isSome_mono (p q : List Event) (h : (peerSyn p).isSome = true) :
    (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hf : (p.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rw [hf] at h; simp at h
  | some _ => simp

theorem handshakeSeen_mono (p q : List Event) (h : handshakeSeen p = true) :
    handshakeSeen (p ++ q) = true := by
  unfold handshakeSeen at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  refine ⟨peerSyn_isSome_mono p q h.1, ?_⟩
  rw [ourSyns_append]
  cases ho : ourSyns p with
  | nil => rw [ho] at h; simp at h
  | cons _ _ => rfl

theorem peerSyns_subset_append (p q : List Event) {s : Segment} (hs : s ∈ peerSyns p) :
    s ∈ peerSyns (p ++ q) := by
  unfold peerSyns at hs ⊢
  have h1 : ∀ (a b : Option Segment), s ∈ [a, b].filterMap id ↔ a = some s ∨ b = some s := by
    intro a b
    cases a <;> cases b <;> simp [eq_comm]
  rw [h1] at hs ⊢
  rcases hs with hsyn | hsa
  · left
    simp only [rxs, List.filterMap_append, List.find?_append]
    cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | none => rw [hf] at hsyn; cases hsyn
    | some r =>
      rw [hf] at hsyn
      have hf' : (p.filterMap Event.rx?).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some r := hf
      rw [hf']
      simpa using hsyn
  · right
    have hwp : ∀ (acc a b : List Event),
        withPrefixAux acc (a ++ b) = withPrefixAux acc a ++ withPrefixAux (acc ++ a) b := by
      intro acc a b
      induction a generalizing acc with
      | nil => simp [withPrefixAux]
      | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]
    unfold withPrefix at hsa ⊢
    rw [hwp [] p q, List.findSome?_append]
    let f : List Event × Event → Option Segment := fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none
    change (withPrefixAux [] p).findSome? f = some s at hsa
    change ((withPrefixAux [] p).findSome? f).or ((withPrefixAux ([] ++ p) q).findSome? f) = some s
    rw [hsa]; rfl

theorem windowScaleSeen_mono (p q : List Event) (h : windowScaleSeen p = true) :
    windowScaleSeen (p ++ q) = true := by
  unfold windowScaleSeen at h ⊢
  simp only [Bool.and_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨s1, hs1, hws1⟩, ⟨s2, hs2, hws2⟩⟩ := h
  exact ⟨⟨s1, by rw [ourSyns_append]; exact List.mem_append_left _ hs1, hws1⟩,
    ⟨s2, peerSyns_subset_append p q hs2, hws2⟩⟩

theorem agreedOk_of_validTraceUntimed_prefix {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) {k : Nat} (hk0 : 0 < k)
    (hkle : k ≤ tr.length) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted (tr.take k) a := by
  have hlt : k - 1 < tr.length := by omega
  rcases he : tr[k - 1]? with _ | e
  · exact absurd (List.getElem?_eq_none_iff.mp he) (by omega)
  · have hmem := mem_withPrefix_of_getElem? tr he
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (tr.take (k - 1), e) hmem
    have htk : tr.take (k - 1) ++ [e] = tr.take k := by
      have h1 := withPrefix_take_snoc tr he
      have h2 : k - 1 + 1 = k := by omega
      rw [h2] at h1
      exact h1.symm
    rw [← htk]
    exact hev.1

theorem agreedOk_rcvShift_eq {v₁ v₂ : IpVersion} {r : Nat} {p₁ p₂ : List Event} {a₁ a₂ : Agreed}
    (h1 : AgreedOk v₁ r p₁ a₁) (h2 : AgreedOk v₂ r p₂ a₂)
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁)
    (hhs : handshakeSeen p₁ = true) (hwsSeen : windowScaleSeen p₁ = true) :
    a₁.rcvShift = r ∧ a₂.rcvShift = r := by
  have hhs2 : handshakeSeen p₂ = true := by rw [← handshakeSeen_protoRel hrel]; exact hhs
  have hws2 : windowScaleSeen p₂ = true := by rw [← windowScaleSeen_protoRel hrel]; exact hwsSeen
  have hcr : crossingSyns p₂ = crossingSyns p₁ := (crossingSyns_protoRel hrel).symm
  have ho : ourSyns p₂ = ourSyns p₁ := (ourSyns_protoRel hrel).symm
  have hp : peerSyns p₂ = peerSyns p₁ := (peerSyns_protoRel hrel).symm
  have ha1 := (h1.2 hhs).1
  have ha2 := (h2.2 hhs2).1
  cases hcs : crossingSyns p₁ with
  | true =>
    rw [hcs, hwsSeen] at ha1
    rw [hcr, hcs, hws2] at ha2
    simp only [↓reduceIte] at ha1 ha2
    exact ⟨ha1.1, ha2.1⟩
  | false =>
    obtain ⟨hwo, hwp⟩ := hws hcs
    unfold windowScaleSeen at hwsSeen
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hwsSeen
    obtain ⟨⟨so, hso, hne_o⟩, ⟨sp, hsp, hne_p⟩⟩ := hwsSeen
    have hno_o : (ourSyns p₁).any (·.wsValues.isEmpty) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨s, hs, hemp⟩ := List.any_eq_true.mp h
      have := hwo s hs so hso
      rw [hemp, hne_o] at this
      cases this
    have hno_p : (peerSyns p₁).any (·.wsValues.isEmpty) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨s, hs, hemp⟩ := List.any_eq_true.mp h
      have := hwp s hs sp hsp
      rw [hemp, hne_p] at this
      cases this
    rw [hcs] at ha1
    rw [hcr, hcs, ho, hp] at ha2
    simp only [Bool.false_eq_true, ↓reduceIte, hno_o, hno_p, or_self, and_false, false_or] at ha1 ha2
    exact ⟨ha1.1, ha2.1⟩

theorem rcvShiftNow_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁)
    {k : Nat} (hk : k ≤ p₁.length) :
    rcvShiftNow a₁ (p₁.take k) = rcvShiftNow a₂ ((p₂ ++ ext_p).take k) := by
  have hlen : p₁.length = p₂.length := hrel.length
  rw [List.take_append_of_le_length (by omega)]
  have hrelk : ProtoRel (p₁.take k) (p₂.take k) := hrel.take k
  unfold rcvShiftNow
  rw [handshakeSeen_protoRel hrelk, windowScaleSeen_protoRel hrelk]
  cases hcond : (handshakeSeen (p₂.take k) && windowScaleSeen (p₂.take k)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true] at hcond
    have hhs_k : handshakeSeen (p₁.take k) = true := by
      rw [handshakeSeen_protoRel hrelk]; exact hcond.1
    have hws_k : windowScaleSeen (p₁.take k) = true := by
      rw [windowScaleSeen_protoRel hrelk]; exact hcond.2
    have hk0 : 0 < k := by
      cases k with
      | zero => simp [handshakeSeen, peerSyn, rxs] at hhs_k
      | succ _ => exact Nat.succ_pos _
    have hsplit : p₁ = p₁.take k ++ p₁.drop k := (List.take_append_drop k p₁).symm
    have hhs_full : handshakeSeen p₁ = true := by
      rw [hsplit]; exact handshakeSeen_mono _ _ hhs_k
    have hws_full : windowScaleSeen p₁ = true := by
      rw [hsplit]; exact windowScaleSeen_mono _ _ hws_k
    have hag1 : AgreedOk net₁.version (cfgOf secret).rcvShiftWanted p₁ a₁ := by
      have := agreedOk_of_validTraceUntimed_prefix hv1 (k := p₁.length) (by omega) (Nat.le_refl _)
      rwa [List.take_length] at this
    have hag2 : AgreedOk net₂.version (cfgOf secret).rcvShiftWanted p₂ a₂ := by
      have := agreedOk_of_validTraceUntimed_prefix hv2 (k := p₂.length) (by omega) (by simp)
      rwa [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at this
    obtain ⟨hr1, hr2⟩ := agreedOk_rcvShift_eq hag1 hag2 hrel hws hhs_full hws_full
    simp [hr1, hr2]

/-! ## `sentAcks`, `receiveState`, `needsAck`, and `acksRx` agreement -/

theorem sentAcks_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentAcks a (p ++ [e]) =
      match e with
      | .sent t =>
        if t.seg.header.flags.ack && !t.seg.header.flags.rst then
          (sentAcks a p).filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
            if t.seg.isSyn then t.seg.header.window.toNat
            else t.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
        else sentAcks a p
      | .received r =>
        if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
        else sentAcks a p
      | _ => sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem sentAcks_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁) :
    ∀ k, k ≤ p₁.length → sentAcks a₁ (p₁.take k) = sentAcks a₂ ((p₂ ++ ext_p).take k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlen : p₁.length = p₂.length := hrel.length
    have hkl : k < p₁.length := by omega
    have hih := ih (by omega)
    rw [List.take_append_of_le_length (by omega)] at hih ⊢
    rcases he1 : p₁[k]? with _ | e1
    · exact absurd (List.getElem?_eq_none_iff.mp he1) (by omega)
    · rcases he2 : p₂[k]? with _ | e2
      · exact absurd (List.getElem?_eq_none_iff.mp he2) (by omega)
      · rw [withPrefix_take_snoc p₁ he1, withPrefix_take_snoc p₂ he2, sentAcks_snoc, sentAcks_snoc]
        by_cases hk0 : k = 0
        · subst hk0
          rcases hrel with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩
          · rw [he1] at he2; cases he2
            have hr := rcvShiftNow_eq hv1 hv2 (ProtoRel.refl _) hws (Nat.zero_le _)
            simp only [List.take_zero] at hr ⊢
            cases e1 with
            | sent t => simp [sentAcks, withPrefix, withPrefixAux, hr]
            | _ => rfl
          · simp at he1 he2; subst he1; subst he2
            simp [peerSyn, rxs, sentAcks, withPrefix, withPrefixAux]
        · have heeq : e1 = e2 := by
            have := hrel.getElem?_pos (i := k) (by omega)
            rw [he1, he2] at this
            exact Option.some.inj this
          subst heeq
          have hr := rcvShiftNow_eq hv1 hv2 hrel hws (k := k) (by omega)
          rw [List.take_append_of_le_length (by omega)] at hr
          have hps := peerSyn_isSome_protoRel (hrel.take k)
          cases e1 with
          | sent t => simp [hih, hr]
          | received r => simp [hih, hps]
          | _ => exact hih

theorem receiveState_snoc (a : Agreed) (p : List Event) (e : Event) :
    receiveState a (p ++ [e]) = receiveStep a (receiveState a p) (p, e) := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem receivePositions_congr {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (r : Rx)
    (hps : (peerSyn p₁).isSome = (peerSyn p₂).isSome)
    (hos : ourSyns p₁ = ourSyns p₂)
    (hsa : sentAcks a₁ p₁ = sentAcks a₂ p₂) :
    receivePositions a₁ p₁ r = receivePositions a₂ p₂ r := by
  unfold receivePositions
  have hnone : (peerSyn p₁).isNone = (peerSyn p₂).isNone := by
    cases h1 : peerSyn p₁ <;> cases h2 : peerSyn p₂ <;> simp_all
  rw [hnone, hos, hsa]

/-- Either `receiveState` agrees identically at prefix `k`, OR we are in the
pre-first-send state right after a clean reopened SYN (where `txs = []`,
`established = false`, `q₁.queued = []`, and `q₁.fin = none = q₂.fin`). -/
def RecvStateRel (a₁ a₂ : Agreed) (p₁ p₂ : List Event) : Prop :=
  receiveState a₁ p₁ = receiveState a₂ p₂ ∨
  (txs p₁ = [] ∧
   ∃ q₁ q₂, receiveState a₁ p₁ = some q₁ ∧ receiveState a₂ p₂ = some q₂ ∧
     q₁.next = q₂.next ∧ q₁.queued = [] ∧ q₁.fin = none ∧ q₁.finDone = false ∧
     q₂.fin = none ∧ q₂.finDone = false)

theorem sndState_synAcked_of_txs_nil (a : Agreed) (p : List Event) (h : txs p = []) :
    (sndState a p).iss = none ∧ (sndState a p).synAcked = false := by
  have hgen : ∀ (s : SndState) (acc xs : List Event),
      s.iss = none → s.synAcked = false → txs xs = [] →
      ((withPrefixAux acc xs).foldl (sndStep a) s).iss = none ∧
      ((withPrefixAux acc xs).foldl (sndStep a) s).synAcked = false := by
    intro s acc xs
    induction xs generalizing s acc with
    | nil => intro h1 h2 _; exact ⟨h1, h2⟩
    | cons x rest ih =>
      intro h1 h2 htx
      cases x with
      | sent t => simp [txs, Event.tx?] at htx
      | received r =>
        simp only [withPrefixAux, List.foldl_cons, sndStep, h1, Option.isSome_none,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih s (acc ++ [.received r]) h1 h2 (by simpa [txs, Event.tx?] using htx)
      | _ =>
        simp only [withPrefixAux, List.foldl_cons, sndStep]
        exact ih s (acc ++ [_]) h1 h2 (by simpa [txs, Event.tx?] using htx)
  exact hgen SndState.init [] p rfl rfl h

theorem established_false_of_txs_nil (a : Agreed) (p : List Event) (h : txs p = []) :
    established a p = false := by
  unfold established
  rw [(sndState_synAcked_of_txs_nil a p h).2, Bool.and_false]

theorem ourFinSeq_isSome_false_of_txs_nil (p : List Event) (h : txs p = []) :
    (ourFinSeq p).isSome = false := by
  unfold ourFinSeq; rw [h]; rfl

theorem receiveState_rel {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁) :
    ∀ k, k ≤ p₁.length → RecvStateRel a₁ a₂ (p₁.take k) ((p₂ ++ ext_p).take k) := by
  intro k
  induction k with
  | zero => intro _; exact Or.inl rfl
  | succ k ih =>
    intro hk
    have hlen : p₁.length = p₂.length := hrel.length
    have hih := ih (by omega)
    rw [List.take_append_of_le_length (by omega)] at hih ⊢
    rcases he1 : p₁[k]? with _ | e1
    · exact absurd (List.getElem?_eq_none_iff.mp he1) (by omega)
    · rcases he2 : p₂[k]? with _ | e2
      · exact absurd (List.getElem?_eq_none_iff.mp he2) (by omega)
      · rw [withPrefix_take_snoc p₁ he1, withPrefix_take_snoc p₂ he2]
        by_cases hk0 : k = 0
        · subst hk0
          rcases hrel with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, hq1, hf1, hsyn1⟩
          · rw [he1] at he2; cases he2
            left
            simp only [List.take_zero, List.nil_append]
            rw [show [e1] = [] ++ [e1] from rfl, receiveState_snoc, receiveState_snoc]
            have hsa := sentAcks_eq hv1 hv2 (ProtoRel.refl _) hws 0 (Nat.zero_le _)
            have hest := established_eq a₁ a₂ (ProtoRel.refl [e1])
            cases e1 with
            | received r =>
              have hrc1 : receiveState a₁ [] = none := rfl
              have hrc2 : receiveState a₂ [] = none := rfl
              simp only [receiveStep, receiveArrival, List.nil_append, hrc1, hrc2]
              rw [receivePositions_congr r rfl rfl (by simpa using hsa), hest]
            | _ => rfl
          · simp at he1 he2; subst he1; subst he2
            have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
            have hf2 : y₂.seg.header.flags.fin = false := by rw [← hseg]; exact hf1
            have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn1
            have hv_acc : ∀ (net : Network) (a : Agreed) (y : Rx) (tl : List Event),
                ValidTraceUntimed cfgOf secret net tolPpm a (.received y :: tl) →
                y.seg.isSyn = true → y.d.action = .process → y.taken = true := by
              intro net a y tl hv hsy hact
              have hev := hv.2.2.2.2.2.2.2.2.2.2 ([], .received y) (by simp [withPrefix, withPrefixAux])
              have hvo := hev.2.2.2.2.2.2.2.2.2.1
              have hmiss : missingTs a [] y = false := by
                simp [missingTs, synced, phase, established, peerSyn, rxs, ourSyns, txs, ourFinSeq]
              rcases hvo with h1 | ⟨_, hm⟩
              · have hacc : y.d.verdict = .accept := by
                  simpa [rxEffect, peerSyn, rxs, hsy, hact] using h1
                simp [Rx.taken, hacc, hact]
              · rw [hmiss] at hm; cases hm
            have ht1 : y₁.taken = true := hv_acc net₁ a₁ y₁ tail hv1 hsyn1 ha1
            have ht2 : y₂.taken = true := hv_acc net₂ a₂ y₂ (tail ++ ext_p) hv2 hsyn2 ha2
            have he1' : established a₁ [.received y₁] = false :=
              established_false_of_txs_nil a₁ _ rfl
            have he2' : established a₂ [.received y₂] = false :=
              established_false_of_txs_nil a₂ _ rfl
            right
            refine ⟨rfl,
              { next := y₁.seg.header.seq + 1, queued := [], fin := none, finDone := false },
              { next := y₂.seg.header.seq + 1, queued := y₂.d.queued, fin := none, finDone := false },
              ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
            · simp [receiveStep, receiveArrival, ht1, hf1, he1', hq1, receiveState, withPrefix,
                withPrefixAux, ourFinSeq_isSome_false_of_txs_nil [] rfl]
            · simp [receiveStep, receiveArrival, ht2, hf2, he2', receiveState, withPrefix,
                withPrefixAux, ourFinSeq_isSome_false_of_txs_nil [] rfl]
            · simp [hseg]
        · have heeq : e1 = e2 := by
            have := hrel.getElem?_pos (i := k) (by omega)
            rw [he1, he2] at this
            exact Option.some.inj this
          subst heeq
          have hrelk : ProtoRel (p₁.take k) (p₂.take k) := hrel.take k
          have hsa := sentAcks_eq hv1 hv2 hrel hws k (by omega)
          rw [List.take_append_of_le_length (by omega)] at hsa
          have hps := peerSyn_isSome_protoRel hrelk
          have hest := established_eq a₁ a₂ (hrelk.append [e1])
          rcases hih with heq | ⟨htx, q₁, q₂, hq1, hq2, hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩
          · left
            rw [receiveState_snoc, receiveState_snoc, heq]
            cases e1 with
            | received r =>
              simp only [receiveStep, receiveArrival]
              rw [receivePositions_congr r hps (ourSyns_protoRel hrelk) hsa, hest, hps,
                ourFinSeq_protoRel hrelk]
            | _ => rfl
          · cases e1 with
            | sent t =>
              -- `SendRules` on `p₁` at `k` forces `t.loc.held y = false` for all `y`
              have hmem := mem_withPrefix_of_getElem? p₁ he1
              have hev := hv1.2.2.2.2.2.2.2.2.2.2 (p₁.take k, .sent t) hmem
              have hheld : ∀ y, t.loc.held y = false := by
                intro y
                cases hb : t.loc.held y with
                | false => rfl
                | true =>
                  have hsr := hev.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hb
                  obtain ⟨q, hq, hy, -⟩ := hsr
                  rw [hq1] at hq; cases hq
                  rw [hqq1] at hy; cases hy
              left
              rw [receiveState_snoc, receiveState_snoc]
              simp only [receiveStep, hq1, hq2, Option.map_some, hfin1, hfin2, hqq1]
              have hfilt : q₂.queued.filter (fun y => t.loc.held y || (none : Option UInt32) == some y) = [] := by
                simp [hheld]
              rw [hfilt]
              cases q₁; cases q₂
              simp only at hnext hqq1 hfin1 hfd1 hfin2 hfd2
              subst hnext; subst hqq1; subst hfin1; subst hfd1; subst hfin2; subst hfd2
              rfl
            | received r =>
              have htx' : txs (p₁.take k ++ [.received r]) = [] := by
                unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl
              have he1' : established a₁ (p₁.take k ++ [.received r]) = false :=
                established_false_of_txs_nil a₁ _ htx'
              have he2' : established a₂ (p₂.take k ++ [.received r]) = false := by
                rw [← hest]; exact he1'
              have hof1 : (ourFinSeq (p₁.take k)).isSome = false :=
                ourFinSeq_isSome_false_of_txs_nil _ htx
              have hof2 : (ourFinSeq (p₂.take k)).isSome = false := by
                rw [← ourFinSeq_protoRel hrelk]; exact hof1
              left
              rw [receiveState_snoc, receiveState_snoc]
              simp only [receiveStep, receiveArrival, hq1, hq2, hfd1, hfd2, hfin1, hfin2, hnext,
                he1', he2', hof1, hof2, Bool.and_false, Bool.or_false,
                receivePositions_congr r hps (ourSyns_protoRel hrelk) hsa, Option.getD_some,
                Bool.false_eq_true, ↓reduceIte, Option.map_some]
              cases ht : r.taken <;> simp [hnext, hfin1, hfin2, hfd1, hfd2]
            | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _
            | closeRequested _ | closed _ _ =>
              right
              exact ⟨by unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl, q₁, q₂,
                by rw [receiveState_snoc]; simp [receiveStep, hq1],
                by rw [receiveState_snoc]; simp [receiveStep, hq2],
                hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩

theorem needsAck_and_acksRx_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ ext_p : List Event}
    (hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ (p₂ ++ ext_p))
    (hrel : ProtoRel p₁ p₂) (hws : SynsWsConsistent p₁)
    {i : Nat} {r : Rx} (hi : p₁[i]? = some (.received r)) :
    (i = 0 → needsAck a₁ (p₁.take i) r = false ∧
      ∀ r2, (p₂ ++ ext_p)[i]? = some (.received r2) → needsAck a₂ ((p₂ ++ ext_p).take i) r2 = false) ∧
    (0 < i → (p₂ ++ ext_p)[i]? = some (.received r) ∧
      needsAck a₁ (p₁.take i) r = needsAck a₂ ((p₂ ++ ext_p).take i) r ∧
      (needsAck a₁ (p₁.take i) r = true →
        ∀ tx, acksRx a₁ (p₁.take i) r tx = acksRx a₂ ((p₂ ++ ext_p).take i) r tx)) := by
  have hilt : i < p₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlen : p₁.length = p₂.length := hrel.length
  constructor
  · intro hi0
    subst hi0
    refine ⟨?_, ?_⟩
    · have hest : established a₁ [.received r] = false := established_false_of_txs_nil a₁ _ rfl
      simp only [List.take_zero, needsAck, receiveState, withPrefix, withPrefixAux, List.foldl_nil,
        receiveArrival, List.nil_append, hest, ourFinSeq_isSome_false_of_txs_nil [] rfl,
        Bool.and_false, Bool.or_false]
      cases ht : r.taken <;> simp [lt32_irrefl]
    · intro r2 _
      have hest : established a₂ [.received r2] = false := established_false_of_txs_nil a₂ _ rfl
      simp only [List.take_zero, needsAck, receiveState, withPrefix, withPrefixAux, List.foldl_nil,
        receiveArrival, List.nil_append, hest, ourFinSeq_isSome_false_of_txs_nil [] rfl,
        Bool.and_false, Bool.or_false]
      cases ht : r2.taken <;> simp [lt32_irrefl]
  · intro hipos
    have hi2 : (p₂ ++ ext_p)[i]? = some (.received r) := by
      rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos hipos, hi]
    refine ⟨hi2, ?_⟩
    have hst := receiveState_rel hv1 hv2 hrel hws i (by omega)
    rw [List.take_append_of_le_length (by omega)] at hst ⊢
    have hrel_i : ProtoRel (p₁.take i) (p₂.take i) := hrel.take i
    have hsa := sentAcks_eq hv1 hv2 hrel hws i (by omega)
    rw [List.take_append_of_le_length (by omega)] at hsa
    have hps := peerSyn_isSome_protoRel hrel_i
    have hest := established_eq a₁ a₂ (hrel_i.append [.received r])
    rcases hst with heq | ⟨htx, q₁, q₂, hq1, hq2, hnext, hqq1, hfin1, hfd1, hfin2, hfd2⟩
    · have harr : receiveArrival a₁ (p₁.take i) (receiveState a₁ (p₁.take i)) r =
          receiveArrival a₂ (p₂.take i) (receiveState a₂ (p₂.take i)) r := by
        rw [heq]
        unfold receiveArrival
        rw [receivePositions_congr r hps (ourSyns_protoRel hrel_i) hsa, hest, hps,
          ourFinSeq_protoRel hrel_i]
      refine ⟨?_, fun _ tx => ?_⟩
      · unfold needsAck; rw [harr, heq]
      · unfold acksRx; rw [harr]
    · have htx' : txs (p₁.take i ++ [.received r]) = [] := by
        unfold txs at htx ⊢; rw [List.filterMap_append, htx]; rfl
      have he1' : established a₁ (p₁.take i ++ [.received r]) = false :=
        established_false_of_txs_nil a₁ _ htx'
      have he2' : established a₂ (p₂.take i ++ [.received r]) = false := by
        rw [← hest]; exact he1'
      have hof1 : (ourFinSeq (p₁.take i)).isSome = false :=
        ourFinSeq_isSome_false_of_txs_nil _ htx
      have hof2 : (ourFinSeq (p₂.take i)).isSome = false := by
        rw [← ourFinSeq_protoRel hrel_i]; exact hof1
      have hn1 : needsAck a₁ (p₁.take i) r = false := by
        unfold needsAck receiveArrival
        rw [hq1, he1', hof1]
        cases ht : r.taken <;> simp [hfd1, Option.getD_some, lt32_irrefl]
      have hn2 : needsAck a₂ (p₂.take i) r = false := by
        unfold needsAck receiveArrival
        rw [hq2, he2', hof2]
        cases ht : r.taken <;> simp [hfd2, Option.getD_some, lt32_irrefl]
      exact ⟨by rw [hn1, hn2], fun h => by rw [hn1] at h; cases h⟩

/-! ## Part (a): Protocol boundary alignment across `RecReads` -/

/-- Protocol events contributed by one incarnation's own events. -/
def pevs {Message : Type} (c : Inc Message) : List Event := proj (entries c.own)

theorem proto_eq_carried_append_pevs {Message : Type} (c : Inc Message) :
    c.proto = proj (entries c.carried) ++ pevs c := by
  unfold Conn.proto Conn.log pevs
  rw [entries_append, proj_append]

theorem proj_entries_flatten {Message : Type} (cs : List (Inc Message)) :
    proj (entries ((cs.map fun c => c.own).flatten)) = (cs.map pevs).flatten := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, entries_append, proj_append, ih]
    rfl

/-- In a valid trace, no prefix strictly shorter than `tr` can have `ended = true`. -/
theorem ended_prefix_false {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {p q : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ q)) (hq : q ≠ []) :
    ended p = false := by
  cases q with
  | nil => exact absurd rfl hq
  | cons e rest =>
    have hget : (p ++ e :: rest)[p.length]? = some e := by simp
    have hmem := mem_withPrefix_of_getElem? (p ++ e :: rest) hget
    have hev := hv.2.2.2.2.2.2.2.2.2.2 ((p ++ e :: rest).take p.length, e) hmem
    have htk : (p ++ e :: rest).take p.length = p := by simp
    rw [htk] at hev
    exact hev.2.1

/-- `startPrefix` projected to protocol events depends only on `proj (entries l)` (and
in fact on `ProtoRel`), because `phase _ p == .start` is prefix-closed and
independent of `Agreed`. -/
def isStartPhase (p : List Event) : Bool :=
  (peerSyn p).isNone && (ourSyns p).isEmpty

theorem phase_eq_start_iff (a : Agreed) (p : List Event) :
    (phase a p == .start) = isStartPhase p := by
  unfold phase isStartPhase established
  cases hps : peerSyn p with
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.true_and, Bool.false_and,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases ourSyns p <;> rfl
  | some _ =>
    simp only [Option.isSome_some, Option.isNone_some, Bool.false_and]
    split <;> rfl

theorem isStartPhase_prefix {p q : List Event} (h : isStartPhase (p ++ q) = true) :
    isStartPhase p = true := by
  unfold isStartPhase at h ⊢
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · cases hps : peerSyn p with
    | none => rfl
    | some _ =>
      have := peerSyn_isSome_mono p q (by simp [hps])
      rw [h.1] at this; simp at this
  · rw [ourSyns_append, List.append_eq_nil_iff] at h
    exact h.2.1

theorem startPrefix_proj_eq_takeWhile {Message : Type} (a : Agreed) (l : List (Ev Message)) :
    proj (entries (startPrefix a l)) =
      (proj (entries l)).takeWhile (fun e => match e with
        | .received r => !(r.seg.isSyn && r.d.action == .process)
        | .sent t => !t.seg.isSyn
        | _ => true) := by
  -- Helper: `isStartPhase p = true` iff every element of `p` satisfies the predicate `ok`.
  let ok : Event → Bool := fun e => match e with
    | .received r => !(r.seg.isSyn && r.d.action == .process)
    | .sent t => !t.seg.isSyn
    | _ => true
  have hiff : ∀ p : List Event, isStartPhase p = true ↔ ∀ e ∈ p, ok e = true := by
    intro p
    induction p with
    | nil => simp [isStartPhase, peerSyn, rxs, ourSyns, txs]
    | cons x rest ih =>
      constructor
      · intro h e he
        have h1 : isStartPhase [x] = true := isStartPhase_prefix (p := [x]) (q := rest) h
        have h2 : isStartPhase rest = true := by
          unfold isStartPhase at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          constructor
          · cases x with
            | received r =>
              simp only [peerSyn, rxs, List.filterMap_cons, Event.rx?, List.find?_cons] at h
              split at h
              · simp at h
              · exact h.1
            | _ => simpa [peerSyn, rxs, Event.rx?] using h.1
          · cases x with
            | sent t =>
              simp only [ourSyns, txs, List.filterMap_cons, Event.tx?, List.map_cons,
                List.filter_cons] at h
              split at h
              · simp at h
              · exact h.2
            | _ => simpa [ourSyns, txs, Event.tx?] using h.2
        rcases List.mem_cons.mp he with rfl | hr
        · cases e with
          | received r =>
            simp only [isStartPhase, peerSyn, rxs, List.filterMap_cons, List.filterMap_nil,
              Event.rx?, List.find?_cons, List.find?_nil, ourSyns, txs, List.map_nil,
              List.filter_nil, List.isEmpty_nil, Bool.and_true] at h1
            dsimp only [ok]
            cases hb : (r.seg.isSyn && r.d.action == .process) <;> simp_all
          | sent t =>
            simp only [isStartPhase, peerSyn, rxs, List.filterMap_cons, List.filterMap_nil,
              Event.rx?, List.find?_nil, Option.isNone_none, Bool.true_and, ourSyns, txs,
              Event.tx?, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil] at h1
            dsimp only [ok]
            cases hb : t.seg.isSyn <;> simp_all
          | _ => rfl
        · exact (ih.mp h2) e hr
      · intro hall
        have hx : ok x = true := hall x List.mem_cons_self
        have hrest : isStartPhase rest = true := ih.mpr (fun e he => hall e (List.mem_cons_of_mem _ he))
        unfold isStartPhase at hrest ⊢
        simp only [Bool.and_eq_true] at hrest ⊢
        cases x with
        | received r =>
          dsimp only [ok] at hx
          have hf : (r.seg.isSyn && r.d.action == .process) = false := by
            cases hb : (r.seg.isSyn && r.d.action == .process)
            · rfl
            · rw [hb] at hx; cases hx
          constructor
          · simpa [peerSyn, rxs, Event.rx?, List.filterMap_cons, List.find?_cons, hf] using hrest.1
          · simpa [ourSyns, txs, Event.tx?] using hrest.2
        | sent t =>
          dsimp only [ok] at hx
          have hf : t.seg.isSyn = false := by
            cases hb : t.seg.isSyn
            · rfl
            · rw [hb] at hx; cases hx
          constructor
          · simpa [peerSyn, rxs, Event.rx?] using hrest.1
          · simpa [ourSyns, txs, Event.tx?, List.filterMap_cons, List.map_cons, List.filter_cons, hf] using hrest.2
        | _ =>
          exact ⟨by simpa [peerSyn, rxs, Event.rx?] using hrest.1,
            by simpa [ourSyns, txs, Event.tx?] using hrest.2⟩
  -- Now relate `startPrefix a l` to `takeWhile ok (proj (entries l))`.
  unfold startPrefix
  set filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  have h0mem : 0 ∈ filt := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (Nat.succ_pos _), by
      rw [phase_eq_start_iff]
      simp [isStartPhase, peerSyn, rxs, ourSyns, txs, entries, proj]⟩
  have hne : filt ≠ [] := List.ne_nil_of_mem h0mem
  rcases hlast : filt.getLast? with _ | n
  · exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  · simp only [Option.getD_some]
    have hn_mem : n ∈ filt := List.mem_of_getLast? hlast
    have hn_le : n ≤ l.length := by
      have := List.mem_range.mp (List.mem_filter.mp hn_mem).1; omega
    have hn_ok : isStartPhase (proj (entries (l.take n))) = true := by
      have := (List.mem_filter.mp hn_mem).2
      rwa [phase_eq_start_iff] at this
    -- Any m ∈ filt has m ≤ n (since `filt` is sorted ascending as a filter of `List.range`).
    have hmax : ∀ m, m ≤ l.length → isStartPhase (proj (entries (l.take m))) = true → m ≤ n := by
      intro m hml hmok
      have hm_mem : m ∈ filt := by
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr (by omega), by rw [phase_eq_start_iff]; exact hmok⟩
      have hpw : filt.Pairwise (· < ·) :=
        List.Pairwise.filter _ List.pairwise_lt_range
      have hsub : ∃ pre, filt = pre ++ [n] := by
        obtain ⟨pre, last, h⟩ := (List.eq_nil_or_concat filt).resolve_left hne
        rw [List.concat_eq_append] at h
        have : filt.getLast? = some last := by rw [h]; simp
        rw [hlast] at this; cases this
        exact ⟨pre, h⟩
      obtain ⟨pre, hpre⟩ := hsub
      rw [hpre] at hm_mem hpw
      rcases List.mem_append.mp hm_mem with h1 | h2
      · have := (List.pairwise_append.mp hpw).2.2 m h1 n List.mem_cons_self
        omega
      · simp at h2; omega
    have hsplit : proj (entries l) = proj (entries (l.take n)) ++ proj (entries (l.drop n)) := by
      conv_lhs => rw [← List.take_append_drop n l, entries_append, proj_append]
    rw [hsplit]
    have hall_n : ∀ e ∈ proj (entries (l.take n)), ok e = true := (hiff _).mp hn_ok
    have htw_append : ∀ (xs ys : List Event), (∀ e ∈ xs, ok e = true) →
        (xs ++ ys).takeWhile ok = xs ++ ys.takeWhile ok := by
      intro xs ys hxs
      induction xs with
      | nil => rfl
      | cons x r ih =>
        simp [List.takeWhile_cons, hxs x List.mem_cons_self,
          ih (fun e he => hxs e (List.mem_cons_of_mem _ he))]
    rw [htw_append _ _ hall_n]
    suffices hdrop : (proj (entries (l.drop n))).takeWhile ok = [] by
      rw [hdrop, List.append_nil]
    cases hrem : proj (entries (l.drop n)) with
    | nil => rfl
    | cons e rest =>
      by_cases hoke : ok e = true
      · exfalso
        have hfind : ∀ (xs : List (Ev Message)), proj (entries xs) = e :: rest →
            ∃ k < xs.length, proj (entries (xs.take (k + 1))) = [e] := by
          intro xs
          induction xs with
          | nil => intro h; simp [entries, proj] at h
          | cons ev r ih =>
            intro h
            cases ev with
            | entry ent =>
              cases hev : Entry.event? ent with
              | none =>
                have hr : proj (entries r) = e :: rest := by simpa [entries, proj, hev] using h
                obtain ⟨k, hk, htk⟩ := ih hr
                exact ⟨k + 1, by simp; omega, by simpa [entries, proj, hev] using htk⟩
              | some ev0 =>
                simp only [entries, proj, List.filterMap_cons, hev, List.cons.injEq] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨0, by simp, by simp [entries, proj, hev]⟩
            | dropped t s err =>
              have hr : proj (entries r) = e :: rest := by simpa [entries, proj] using h
              obtain ⟨k, hk, htk⟩ := ih hr
              exact ⟨k + 1, by simp; omega, by simpa [entries, proj] using htk⟩
            | reset t s err =>
              have hr : proj (entries r) = e :: rest := by
                simpa [entries, proj, List.filterMap_cons, Entry.event?] using h
              obtain ⟨k, hk, htk⟩ := ih hr
              exact ⟨k + 1, by simp; omega, by
                simpa [entries, proj, List.filterMap_cons, Entry.event?] using htk⟩
        obtain ⟨k, hk, htk⟩ := hfind (l.drop n) hrem
        have hmle : n + (k + 1) ≤ l.length := by simp at hk; omega
        have htake_eq : l.take (n + (k + 1)) = l.take n ++ (l.drop n).take (k + 1) := by
          rw [List.take_add]
        have hproj_eq : proj (entries (l.take (n + (k + 1)))) = proj (entries (l.take n)) ++ [e] := by
          rw [htake_eq, entries_append, proj_append, htk]
        have hmok : isStartPhase (proj (entries (l.take (n + (k + 1))))) = true := by
          rw [hiff, hproj_eq]
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hall_n x h1
          · simp at h2; subst h2; exact hoke
        have := hmax (n + (k + 1)) hmle hmok
        omega
      · simp [List.takeWhile_cons, hoke]

theorem startPrefix_proj_protoRel {Message : Type} {a₁ a₂ : Agreed}
    {l₁ l₂ : List (Ev Message)}
    (h : ProtoRel (proj (entries l₁)) (proj (entries l₂))) :
    proj (entries (startPrefix a₁ l₁)) = proj (entries (startPrefix a₂ l₂)) := by
  rw [startPrefix_proj_eq_takeWhile, startPrefix_proj_eq_takeWhile]
  rcases h with heq | ⟨y₁, y₂, tail, h1, h2, -, -, har, ha1, ha2, -, -, hsyn⟩
  · rw [heq]
  · rw [h1, h2]
    have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn
    simp [List.takeWhile_cons, hseg, ha1, ha2, hsyn2, beq_self_eq_true]

/-- `nextStart c b?` depends only on `c.start`, `c.proto`, and `b?.map (·.start.isReopened)`
(even across `ProtoRel` when `ended = true`). -/
theorem nextStart_protoRel {Message : Type} {c₁ c₂ : Inc Message}
    {b₁? b₂? : Option (Conn Message)}
    (hs : c₁.start = .reopened ↔ c₂.start = .reopened) (hrel : ProtoRel c₁.proto c₂.proto)
    (hend : ended c₁.proto = true)
    (hb : b₁?.map (·.start.isReopened) = b₂?.map (·.start.isReopened)) :
    nextStart c₁.toConn b₁? = nextStart c₂.toConn b₂? := by
  have h2 : c₁.proto = c₂.proto ∨ 2 ≤ c₁.proto.length := by
    rcases hrel with heq | ⟨y₁, y₂, tail, h1, h2, -, -, -, ha1, -, -, -⟩
    · exact Or.inl heq
    · right
      cases tail with
      | nil =>
        rw [h1] at hend
        simp [ended, withPrefix, withPrefixAux, ha1] at hend
      | cons _ _ => rw [h1]; simp
  unfold nextStart
  rw [show c₁.toConn.proto = c₁.proto from rfl, show c₂.toConn.proto = c₂.proto from rfl,
    hrel.getLast?_of_two h2, show c₁.toConn.start = c₁.start from rfl,
    show c₂.toConn.start = c₂.start from rfl]
  by_cases hre1 : c₁.start = .reopened
  · have hre2 : c₂.start = .reopened := hs.mp hre1
    simp only [hre1, hre2, ↓reduceIte]
    cases hb1 : b₁? <;> cases hb2 : b₂?
    · rfl
    · simp [hb1, hb2] at hb
    · simp [hb1, hb2] at hb
    · simp only [hb1, hb2, Option.map_some, Option.some.injEq] at hb ⊢
      rw [hb]
  · have hre2 : c₂.start ≠ .reopened := fun h => hre1 (hs.mpr h)
    simp only [hre1, hre2, ↓reduceIte]

private theorem nextStart_eq_reopened_iff {Message : Type} (c : Conn Message)
    (b? : Option (Conn Message)) :
    nextStart c b? = .reopened ↔ nextStart c none = .reopened := by
  unfold nextStart
  cases c.proto.getLast? with
  | none => rfl
  | some ev =>
    cases ev with
    | received x =>
      dsimp only
      by_cases h1 : x.d.action = .toListen
      · simp only [h1, ↓reduceIte]; by_cases h2 : c.start = .reopened <;> simp [h2]
      · simp only [h1, ↓reduceIte]
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout => dsimp only; by_cases h2 : c.start = .reopened <;> simp [h2]
      | _ => rfl
    | _ => rfl

private theorem nextStart_eq_fresh_iff {Message : Type} (c : Conn Message)
    (b? : Option (Conn Message)) :
    nextStart c b? = .fresh ↔ nextStart c none = .fresh := by
  unfold nextStart
  cases c.proto.getLast? with
  | none => rfl
  | some ev =>
    cases ev with
    | received x =>
      dsimp only
      by_cases h1 : x.d.action = .toListen
      · simp only [h1, ↓reduceIte]; by_cases h2 : c.start = .reopened <;> simp [h2]
      · simp only [h1, ↓reduceIte]
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout => dsimp only; by_cases h2 : c.start = .reopened <;> simp [h2]
      | _ => rfl
    | _ => rfl

/-- An arrival a connection reopens on is an initial SYN without RST, and it
arrives in TIME-WAIT. -/
theorem actionOk_reopen_isInitialSyn (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (h : ActionOk cfg a p x) (hr : x.d.action = .reopen) :
    x.seg.isInitialSyn = true ∧ x.seg.header.flags.rst = false ∧ timeWait a p = true ∧
      (phase a p = .synReceived ∨ phase a p = .synchronized) := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .reopen := by
    intro act hc hre; subst hre; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act ≠ .reopen := by
    intro act hs hre; subst hre; dsimp only [SyncedActionOk] at hs
    repeat (first | split at hs
                  | (exact absurd rfl (hnc _ hs))
                  | (rcases hs with hs | hs)
                  | cases hs
                  | (unfold ackAction at hs; repeat (first | split at hs | cases hs)))
  dsimp only [ActionOk] at h
  split at h
  · rw [hr] at h; cases h
  · cases hph : phase a p with
    | start =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [hr] at h; cases h)
      · split at h
        · rw [hr] at h; cases h
        · split at h <;> (rw [hr] at h; cases h)
    | synSent =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [hr] at h; cases h)
      · split at h
        · split at h <;> (rw [hr] at h; cases h)
        · split at h <;> (rw [hr] at h; rcases h with h | ⟨-, h⟩ <;> cases h)
    | synReceived | synchronized =>
      rw [hph] at h; dsimp only at h
      rcases h with ⟨htw, hinit, hrst, -⟩ | hrest
      · exact ⟨hinit, hrst, htw, by simp⟩
      · exfalso
        split at hrest
        · rw [hr] at hrest; cases hrest
        · split at hrest
          · rw [hr] at hrest; cases hrest
          · split at hrest
            · exact hns _ hrest hr
            · split at hrest
              · exact hns _ hrest hr
              · split at hrest
                · exact hns _ hrest hr
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3⟩
                  · split at h1 <;> (rw [hr] at h1; cases h1)
                  · exact hnc _ h2 hr
                  · exact hns _ h3 hr

/-- Inductive alignment of two `RecReads` incarnation lists over `tl₁` and `tl₁ ++ tl₂`. -/
theorem recReads_proto_align_aux {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} :
    ∀ (b₁? b₂? : Option (Inc Message)) (xs₁ xs₂ : List (Inc Message)) (rem₂ : List Event),
      (∀ b₁ b₂, b₁? = some b₁ → b₂? = some b₂ →
        (b₁.start = .reopened ↔ b₂.start = .reopened) ∧
        b₁.start.isReopened = b₂.start.isReopened ∧
        ProtoRel b₁.proto b₂.proto ∧
        (∀ c₁ r₁, xs₁ = c₁ :: r₁ → c₁.start = .reopened →
          (∃ x₁ m₁, b₁.log.getLast? = some (.entry (.received x₁ m₁))) ∧
          (∃ x₂ m₂, b₂.log.getLast? = some (.entry (.received x₂ m₂))) ∧
          ended b₁.proto.dropLast = false)) →
      (b₁?.isSome ↔ b₂?.isSome) →
      Linked (b₁?.map Inc.toConn) (xs₁.map Inc.toConn) →
      Linked (b₂?.map Inc.toConn) (xs₂.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs₁ →
      IncReopens cfgOf secret tolPpm xs₂ →
      (∀ c, xs₂.getLast? = some c → ended c.proto = true →
        nextStart c.toConn = .fresh ∨ nextStart c.toConn = .listen) →
      (∀ c ∈ xs₁, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ xs₂, c.Ok cfgOf secret tolPpm cfg) →
      AllReopenClean xs₁ →
      AllListenStartClean xs₁ →
      (xs₁.map pevs).flatten ++ rem₂ = (xs₂.map pevs).flatten →
      (∀ c₁ r₁, xs₁ = c₁ :: r₁ →
        (∃ c₂ r₂, xs₂ = c₂ :: r₂ ∧
          StartRel c₁.start c₂.start ∧
          ProtoRel (proj (entries c₁.carried)) (proj (entries c₂.carried)) ∧
          (ended (proj (entries c₁.carried)) = false)) ∨
        (xs₂ = [] ∧ r₁ = [] ∧ c₁.proto = [])) →
      ∀ k c₁, xs₁[k]? = some c₁ →
        c₁.proto = [] ∨
        ∃ c₂ rest₂, xs₂.drop k = c₂ :: rest₂ ∧ StartRel c₁.start c₂.start ∧
          (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto ∧ pevs c₂ = pevs c₁) ∧
          (ended c₁.proto = false →
            ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
              pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
                (∀ e ∈ ext_p, e ∈ rem₂) ∧
                ((∀ e ∈ rem₂, match e with | .received _ => False | _ => True) →
                  ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro b₁? b₂? xs₁
  induction xs₁ generalizing b₁? b₂? with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k c hc; cases hc
  | cons c₁ r₁ ih =>
    intro xs₂ rem₂ hb hbi hL1 hL2 hRe1 hRe2 hLast2 hOk1 hOk2 hCl1 hLs1 hflat hhead
    rcases hhead c₁ r₁ rfl with ⟨c₂, r₂, rfl, hsrel, hcar, hcar_ne⟩ | ⟨rfl, rfl, hemp⟩
    · -- Both `xs₁ = c₁ :: r₁` and `xs₂ = c₂ :: r₂` are non-empty.
      have hst := hsrel.reopened_iff
      have hst_reop := hsrel.isReopened_eq
      obtain ⟨net₁, hnet₁, -, htr1⟩ := hOk1 c₁ List.mem_cons_self
      obtain ⟨net₂, hnet₂, -, htr2⟩ := hOk2 c₂ List.mem_cons_self
      have hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
      have hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hflat
      -- Either `pevs c₁` is a prefix of `pevs c₂` or `pevs c₂` is a strict prefix of `pevs c₁`.
      have hprefix : (∃ ext_p, pevs c₂ = pevs c₁ ++ ext_p) ∨
          (∃ tail1, tail1 ≠ [] ∧ pevs c₁ = pevs c₂ ++ tail1) := by
        by_cases hle : (pevs c₁).length ≤ (pevs c₂).length
        · left
          refine ⟨(pevs c₂).drop (pevs c₁).length, ?_⟩
          have htk := congrArg (List.take (pevs c₁).length) hflat
          rw [List.take_left, List.take_append_of_le_length hle] at htk
          conv_lhs => rw [← List.take_append_drop (pevs c₁).length (pevs c₂), ← htk]
        · right
          refine ⟨(pevs c₁).drop (pevs c₂).length, ?_, ?_⟩
          · intro h0
            have := congrArg List.length h0
            simp at this; omega
          · have htk := congrArg (List.take (pevs c₂).length) hflat
            rw [List.take_append_of_le_length (by omega), List.take_left] at htk
            conv_lhs => rw [← List.take_append_drop (pevs c₂).length (pevs c₁), htk]
      -- Rule out `pevs c₂` being a strict prefix of `pevs c₁`!
      have hpevs_le : ∃ ext_p, pevs c₂ = pevs c₁ ++ ext_p := by
        rcases hprefix with h | ⟨tail1, hne1, heq1⟩
        · exact h
        · exfalso
          cases r₂ with
          | nil =>
            have hlen := congrArg List.length hflat
            rw [heq1] at hlen
            simp only [List.length_append, List.map_nil, List.flatten_nil, List.length_nil,
              Nat.add_zero] at hlen
            have hpos := List.length_pos_of_ne_nil hne1
            omega
          | cons d₂ r₂' =>
            have hend2 : ended c₂.proto = true := hL2.1.1
            have hpr : ProtoRel (proj (entries c₁.carried) ++ pevs c₂) c₂.proto := by
              rw [proto_eq_carried_append_pevs c₂]
              exact hcar.append (pevs c₂)
            have hend1_pre : ended (proj (entries c₁.carried) ++ pevs c₂) = true := by
              rw [ended_protoRel hpr]; exact hend2
            have hc1_eq : c₁.proto = (proj (entries c₁.carried) ++ pevs c₂) ++ tail1 := by
              rw [proto_eq_carried_append_pevs c₁, heq1, List.append_assoc]
            rw [hc1_eq] at hv1
            have hfalse := ended_prefix_false hv1 hne1
            rw [hend1_pre] at hfalse
            cases hfalse
      obtain ⟨ext_p, hext_p⟩ := hpevs_le
      -- Handle `ended c₁.proto = true` vs `ended c₁.proto = false`!
      have hc1_rel : (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
          (ended c₁.proto = false →
            ∃ p₂ ext_p', ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p' ∧
              pevs c₂ = pevs c₁ ++ ext_p' ∧ ((c₁ :: r₁).getLast? = some c₁ →
                (∀ e ∈ ext_p', e ∈ rem₂) ∧
                ((∀ e ∈ rem₂, match e with | .received _ => False | _ => True) →
                  ¬ Superseded (r₂.map Inc.toConn)))) := by
        constructor
        · intro hend1
          have hext_nil : ext_p = [] := by
            by_contra hne
            have hc2_eq : c₂.proto = (proj (entries c₂.carried) ++ pevs c₁) ++ ext_p := by
              rw [proto_eq_carried_append_pevs c₂, hext_p, List.append_assoc]
            rw [hc2_eq] at hv2
            have hfalse := ended_prefix_false hv2 hne
            have hpr : ProtoRel c₁.proto (proj (entries c₂.carried) ++ pevs c₁) := by
              rw [proto_eq_carried_append_pevs c₁]
              exact hcar.append (pevs c₁)
            rw [← ended_protoRel hpr, hend1] at hfalse
            cases hfalse
          subst hext_nil
          rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p,
            List.append_nil]
          exact hcar.append (pevs c₁)
        · intro hne1
          refine ⟨proj (entries c₂.carried) ++ pevs c₁, ext_p, ?_, ?_, hext_p, ?_⟩
          · rw [proto_eq_carried_append_pevs c₁]
            exact hcar.append (pevs c₁)
          · rw [proto_eq_carried_append_pevs c₂, hext_p, List.append_assoc]
          · intro hlast1
            have hr1_nil : r₁ = [] := by
              cases r₁ with
              | nil => rfl
              | cons _ _ =>
                have := hL1.1.1
                rw [hne1] at this; cases this
            subst hr1_nil
            have hrem_eq : rem₂ = ext_p ++ (r₂.map pevs).flatten := by
              rw [hext_p, List.append_assoc] at hflat
              have h1 := List.append_cancel_left hflat
              simpa using h1
            refine ⟨fun e he => by rw [hrem_eq]; exact List.mem_append_left _ he, ?_⟩
            intro hno_rx hsup
            cases r₂ with
            | nil => cases hsup
            | cons d₂ r₂' =>
              cases r₂' with
              | nil => cases hsup
              | cons e₂ r₂'' =>
                simp only [List.map_cons, Superseded] at hsup
                have hd2_start : d₂.start = .reopened := hsup.1
                have hfol : Follows (b₂?.map Inc.toConn) c₂.toConn d₂.toConn := hL2.1
                have hnext2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .reopened := by
                  rcases hfol.2.1 with h | ⟨_, hf⟩
                  · exact h.symm.trans hd2_start
                  · rw [hd2_start] at hf; cases hf
                have hlast_rx : ∃ x, c₂.proto.getLast? = some (.received x) ∧ x.d.action = .reopen := by
                  unfold nextStart at hnext2
                  cases hg : c₂.toConn.proto.getLast? with
                  | none => rw [hg] at hnext2; cases hnext2
                  | some ev =>
                    rw [hg] at hnext2
                    cases ev with
                    | received x =>
                      simp only at hnext2
                      by_cases htl : x.d.action = .toListen
                      · simp only [htl, ↓reduceIte] at hnext2
                        split at hnext2 <;> cases hnext2
                      · simp only [htl, ↓reduceIte] at hnext2
                        by_cases hre : x.d.action = .reopen
                        · exact ⟨x, rfl, hre⟩
                        · simp only [hre, ↓reduceIte] at hnext2; cases hnext2
                    | closed _ c0 =>
                      cases c0 with
                      | toListenTimeout => simp only at hnext2; split at hnext2 <;> cases hnext2
                      | hardIcmp passive => cases passive <;> simp at hnext2
                      | _ => simp at hnext2
                    | _ => simp at hnext2
                obtain ⟨x, hx_last, _⟩ := hlast_rx
                have hext_ne : ext_p ≠ [] := by
                  intro h0
                  have hpr : ProtoRel c₁.proto c₂.proto := by
                    rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p, h0,
                      List.append_nil]
                    exact hcar.append (pevs c₁)
                  have hend2 : ended c₂.proto = true := hfol.1
                  rw [← ended_protoRel hpr, hne1] at hend2; cases hend2
                have hx_mem : Event.received x ∈ ext_p := by
                  rw [proto_eq_carried_append_pevs c₂, hext_p, ← List.append_assoc,
                    List.getLast?_append_of_ne_nil _ hext_ne] at hx_last
                  exact List.mem_of_getLast? hx_last
                have hx_rem : Event.received x ∈ rem₂ := by
                  rw [hrem_eq]; exact List.mem_append_left _ hx_mem
                exact hno_rx (.received x) hx_rem
      -- Dispatch the `k`-th log of `c₁ :: r₁`.
      have hhead_pevs : ended c₁.proto = true → pevs c₂ = pevs c₁ := fun hend1 => by
        have h1 := (hc1_rel.1 hend1).length
        rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p] at h1
        simp only [List.length_append] at h1
        have hcar_len := hcar.length
        have h0 : ext_p.length = 0 := by omega
        rw [List.length_eq_zero_iff.mp h0, List.append_nil] at hext_p
        exact hext_p
      intro k c hc
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        right
        exact ⟨c₂, r₂, rfl, hsrel, fun hend1 => ⟨hc1_rel.1 hend1, hhead_pevs hend1⟩, hc1_rel.2⟩
      | succ k =>
        have hcr1 : r₁[k]? = some c := by simpa using hc
        cases r₁ with
        | nil => cases hcr1
        | cons d₁ r₁' =>
          have hend1 : ended c₁.proto = true := hL1.1.1
          have hrel12 : ProtoRel c₁.proto c₂.proto := hc1_rel.1 hend1
          have hpevs_eq : pevs c₁ = pevs c₂ := by
            have h1 := hrel12.length
            rw [proto_eq_carried_append_pevs c₁, proto_eq_carried_append_pevs c₂, hext_p] at h1
            simp only [List.length_append] at h1
            have hcar_len := hcar.length
            have h0 : ext_p.length = 0 := by omega
            rw [List.length_eq_zero_iff.mp h0] at hext_p
            simpa using hext_p.symm
          have hflat' : ((d₁ :: r₁').map pevs).flatten ++ rem₂ = (r₂.map pevs).flatten := by
            rw [← hpevs_eq] at hflat
            exact List.append_cancel_left hflat
          have hb_reop : (b₁?.map Inc.toConn).map (·.start.isReopened) =
              (b₂?.map Inc.toConn).map (·.start.isReopened) := by
            cases hb1 : b₁? <;> cases hb2 : b₂?
            · rfl
            · simp [hb1, hb2] at hbi
            · simp [hb1, hb2] at hbi
            · simp only [Option.map_some, Option.some.injEq, Conn.start]
              exact (hb _ _ hb1 hb2).2.1
          have hns : nextStart c₁.toConn (b₁?.map Inc.toConn) =
              nextStart c₂.toConn (b₂?.map Inc.toConn) :=
            nextStart_protoRel hst hrel12 hend1 hb_reop
          have hih_res := ih (some c₁) (some c₂) r₂ rem₂
            (fun x y hx hy => by
              cases hx; cases hy
              refine ⟨hst, hst_reop, hrel12, fun d₁' r₁'' hdeq hreop => ?_⟩
              cases hdeq
              have hfol1 := hL1.1.2.2
              rw [show d₁.toConn.start = d₁.start from rfl, hreop] at hfol1
              obtain ⟨x₁, y₁, m₁, hx₁, _⟩ := hfol1
              have hend2 : ended c₂.proto = true := by rw [← ended_protoRel hrel12]; exact hend1
              have hns1_reop : nextStart c₁.toConn (b₁?.map Inc.toConn) = .reopened := by
                rcases hL1.1.2.1 with h | ⟨_, hf⟩
                · exact h.symm.trans hreop
                · rw [hreop] at hf; cases hf
              have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .reopened :=
                hns.symm.trans hns1_reop
              have hr2_ne : r₂ ≠ [] := by
                intro h0; subst h0
                rcases hLast2 c₂ (by simp) hend2 with h | h <;>
                  (rw [(nextStart_eq_reopened_iff _ _).mp hns2] at h; cases h)
              cases r₂ with
              | nil => exact absurd rfl hr2_ne
              | cons d₂ r₂' =>
                have hd2_reop : d₂.start = .reopened := by
                  rcases hL2.1.2.1 with h | ⟨hl, _⟩
                  · exact h.trans hns2
                  · rw [hns2] at hl; cases hl
                have hfol2 := hL2.1.2.2
                rw [show d₂.toConn.start = d₂.start from rfl, hd2_reop] at hfol2
                obtain ⟨x₂, y₂, m₂, hx₂, _⟩ := hfol2
                have hdrop_ne : ended c₁.proto.dropLast = false := by
                  have hne : c₁.proto ≠ [] := by
                    intro h0; rw [h0] at hend1; cases hend1
                  obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c₁.proto).resolve_left hne
                  rw [List.concat_eq_append] at hsp
                  have hdl : c₁.proto.dropLast = init := by
                    rw [hsp, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                      List.append_nil]
                  rw [hdl]
                  rw [hsp] at hv1
                  exact ended_prefix_false hv1 (by simp)
                exact ⟨⟨x₁, m₁, hx₁⟩, ⟨x₂, m₂, hx₂⟩, hdrop_ne⟩)
            ⟨fun _ => rfl, fun _ => rfl⟩
            hL1.2
            (by
              cases r₂ with
              | nil => trivial
              | cons _ _ => exact hL2.2)
            hRe1.2
            (by
              cases r₂ with
              | nil => trivial
              | cons _ _ => exact hRe2.2)
            (fun d hd hend => by
              apply hLast2 d _ hend
              cases r₂ with
              | nil => simp at hd
              | cons _ _ => simpa using hd)
            (fun c hc' => hOk1 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hOk2 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hCl1 c (List.mem_cons_of_mem _ hc'))
            (fun c hc' => hLs1 c (List.mem_cons_of_mem _ hc'))
            hflat'
            (by
              intro d₁' r₁'' hdeq
              cases hdeq
              have hlc_proj : ∀ (a : Agreed) (l : List (Ev Message)),
                  proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
                intro a l
                unfold listenCarried
                dsimp only
                rw [entries_append, proj_append]
                have hfilt : ∀ (p : Ev Message → Bool) (xs : List (Ev Message)),
                    (∀ x ∈ xs, p x = true → ∀ en, x = .entry en → en.event? = none) →
                    proj (entries (xs.filter p)) = [] := by
                  intro p xs hp
                  induction xs with
                  | nil => rfl
                  | cons x xs ih =>
                    have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
                    cases hpx : p x
                    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]; exact ih'
                    · cases x with
                      | entry en =>
                        have he := hp _ List.mem_cons_self hpx en rfl
                        simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, he]
                        exact ih'
                      | dropped _ _ _ =>
                        simp only [List.filter_cons, hpx, ↓reduceIte, entries]
                        exact ih'
                      | reset _ _ _ =>
                        simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, Entry.event?]
                        exact ih'
                rw [hfilt _ _ (fun x _ hx en hxe => by
                  subst hxe
                  cases en with
                  | user _ uc => cases uc <;> simp [isListenerSetting, UserCall.isSetting] at hx <;> rfl
                  | _ => simp at hx), List.append_nil]
              have hns_listen_none : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen →
                  nextStart c₁.toConn none = .listen := by
                intro h
                unfold nextStart at h ⊢
                cases hg : c₁.toConn.proto.getLast? with
                | none => rw [hg] at h; cases h
                | some ev =>
                  rw [hg] at h
                  cases ev with
                  | received x =>
                    simp only at h ⊢
                    split at h
                    · rename_i htl; simp only [htl, ↓reduceIte]
                      split at h
                      · cases h
                      · rename_i hnr; simp only [hnr, ↓reduceIte]; rfl
                    · split at h <;> cases h
                  | closed _ c0 =>
                    cases c0 with
                    | toListenTimeout =>
                      simp only at h ⊢
                      split at h
                      · cases h
                      · rename_i hnr; simp only [hnr, ↓reduceIte]; rfl
                    | hardIcmp _ => exact h
                    | _ => simp at h
                  | _ => simp at h
              cases r₂ with
              | nil =>
                have hend2 : ended c₂.proto = true := by rw [← ended_protoRel hrel12]; exact hend1
                have hd1_car_proj : proj (entries d₁.carried) = [] := by
                  have hfol1 := hL1.1.2.2
                  rw [show d₁.toConn.start = d₁.start from rfl] at hfol1
                  rcases hLast2 c₂ (by simp) hend2 with hfr | hli
                  · have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .fresh :=
                      (nextStart_eq_fresh_iff _ _).mpr hfr
                    have hns1 : nextStart c₁.toConn (b₁?.map Inc.toConn) = .fresh := hns.trans hns2
                    have hd1_fresh : d₁.start = .fresh := by
                      rcases hL1.1.2.1 with h | ⟨hl, _⟩
                      · exact h.trans hns1
                      · rw [hns1] at hl; cases hl
                    rw [hd1_fresh] at hfol1; rw [hfol1]; rfl
                  · have hns1_li : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen := by
                      have hns2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .listen := by
                        unfold nextStart at hli ⊢
                        cases hg : c₂.toConn.proto.getLast? with
                        | none => rw [hg] at hli; cases hli
                        | some ev =>
                          rw [hg] at hli
                          cases ev with
                          | received x =>
                            simp only at hli ⊢
                            split at hli
                            · rename_i htl; simp only [htl, ↓reduceIte]
                              split at hli
                              · cases hli
                              · rename_i hnr; simp only [hnr, ↓reduceIte]; rfl
                            · split at hli <;> cases hli
                          | closed _ c0 =>
                            cases c0 with
                            | toListenTimeout =>
                              simp only at hli ⊢
                              split at hli
                              · cases hli
                              · rename_i hnr; simp only [hnr, ↓reduceIte]; rfl
                            | hardIcmp _ => exact hli
                            | _ => simp at hli
                          | _ => simp at hli
                      exact hns.trans hns2
                    rcases hL1.1.2.1 with h | ⟨_, hd1_fr⟩
                    · have hd1_li : d₁.start = .listen := h.trans hns1_li
                      rw [hd1_li] at hfol1; rw [hfol1, hlc_proj]
                      exact hLs1 c₁ List.mem_cons_self (hns_listen_none hns1_li)
                    · rw [hd1_fr] at hfol1; rw [hfol1]; rfl
                have hd1_pevs : pevs d₁ = [] := by
                  simp only [List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil,
                    List.append_assoc, List.append_eq_nil_iff] at hflat'
                  exact hflat'.1
                have hd1_proto : d₁.proto = [] := by
                  rw [proto_eq_carried_append_pevs d₁, hd1_car_proj, hd1_pevs]; rfl
                have hr1'_nil : r₁' = [] := by
                  cases r₁' with
                  | nil => rfl
                  | cons _ _ =>
                    have := hL1.2.1.1
                    rw [show d₁.toConn.proto = d₁.proto from rfl, hd1_proto] at this
                    cases this
                exact Or.inr ⟨rfl, hr1'_nil, hd1_proto⟩
              | cons d₂ r₂' =>
                left
                have hfol1 := hL1.1.2.2
                have hfol2 := hL2.1.2.2
                rw [show d₁.toConn.start = d₁.start from rfl] at hfol1
                rw [show d₂.toConn.start = d₂.start from rfl] at hfol2
                by_cases hli : nextStart c₁.toConn (b₁?.map Inc.toConn) = .listen
                · have hli2 : nextStart c₂.toConn (b₂?.map Inc.toConn) = .listen := hns.symm.trans hli
                  have hd1_fl : d₁.start = .listen ∨ d₁.start = .fresh := by
                    rcases hL1.1.2.1 with h | ⟨_, hf⟩
                    · exact Or.inl (h.trans hli)
                    · exact Or.inr hf
                  have hd2_fl : d₂.start = .listen ∨ d₂.start = .fresh := by
                    rcases hL2.1.2.1 with h | ⟨_, hf⟩
                    · exact Or.inl (h.trans hli2)
                    · exact Or.inr hf
                  have hsp1 : proj (entries (startPrefix c₁.agreed c₁.log)) = [] :=
                    hLs1 c₁ List.mem_cons_self (hns_listen_none hli)
                  have hsp2 : proj (entries (startPrefix c₂.agreed c₂.log)) = [] := by
                    rw [← startPrefix_proj_protoRel hrel12]; exact hsp1
                  have hc1_nil : proj (entries d₁.carried) = [] := by
                    rcases hd1_fl with h | h <;> rw [h] at hfol1 <;> rw [hfol1]
                    · rw [hlc_proj]; exact hsp1
                    · rfl
                  have hc2_nil : proj (entries d₂.carried) = [] := by
                    rcases hd2_fl with h | h <;> rw [h] at hfol2 <;> rw [hfol2]
                    · rw [hlc_proj]; exact hsp2
                    · rfl
                  refine ⟨d₂, r₂', rfl, Or.inr ⟨hd1_fl, hd2_fl⟩, ?_, ?_⟩
                  · rw [hc1_nil, hc2_nil]; exact ProtoRel.refl []
                  · rw [hc1_nil]; rfl
                · have hd1_start : d₁.start = nextStart c₁.toConn (b₁?.map Inc.toConn) :=
                    hL1.1.2.1.resolve_right (fun ⟨hl, _⟩ => hli hl)
                  have hd2_start : d₂.start = nextStart c₂.toConn (b₂?.map Inc.toConn) :=
                    hL2.1.2.1.resolve_right (fun ⟨hl, _⟩ => hli (hns.trans hl))
                  have hdst : d₁.start = d₂.start := hd1_start.trans (hns.trans hd2_start.symm)
                  refine ⟨d₂, r₂', rfl, Or.inl hdst, ?_⟩
                  rw [← hdst] at hfol2
                  cases hds : d₁.start with
                  | fresh =>
                    rw [hds] at hfol1 hfol2
                    rw [hfol1, hfol2]
                    exact ⟨ProtoRel.refl [], rfl⟩
                  | listen => exact absurd (hd1_start.symm.trans hds) hli
                  | reopened =>
                    rw [hds] at hfol1 hfol2
                    obtain ⟨x₁, y₁, m₁, hx₁, hcar1⟩ := hfol1
                    obtain ⟨x₂, y₂, m₂, hx₂, hcar2⟩ := hfol2
                    obtain ⟨net_b1, hnet_b1, -, -⟩ := hOk1 c₁ List.mem_cons_self
                    obtain ⟨net_b2, hnet_b2, -, -⟩ := hOk2 c₂ List.mem_cons_self
                    have hrop1 := hRe1.1 hds net_b1 hnet_b1
                    have hrop2 := hRe2.1 (hdst.symm.trans hds) net_b2 hnet_b2
                    obtain ⟨x₁', y₁', tail₁', hx₁', hx1_reop, hop1, ht1, hbs1, har1⟩ := hrop1.2.2.1
                    obtain ⟨x₂', y₂', tail₂', hx₂', hx2_reop, hop2, ht2, hbs2, har2⟩ := hrop2.2.2.1
                    have hy1_eq : y₁ = y₁' := by
                      have hp1 : d₁.proto = .received y₁ :: pevs d₁ := by
                        rw [proto_eq_carried_append_pevs d₁, hcar1, reopenCarried_proj]; rfl
                      rw [hp1] at hop1; cases hop1; rfl
                    have hy2_eq : y₂ = y₂' := by
                      have hp2 : d₂.proto = .received y₂ :: pevs d₂ := by
                        rw [proto_eq_carried_append_pevs d₂, hcar2, reopenCarried_proj]; rfl
                      rw [hp2] at hop2; cases hop2; rfl
                    have hx_eq : x₁' = x₂' := by
                      have h2 : c₁.proto = c₂.proto ∨ 2 ≤ c₁.proto.length := by
                        rcases hrel12 with heq | ⟨u₁, u₂, tl, hu1, -, -, -, -, hua1, -, -, -, -⟩
                        · exact Or.inl heq
                        · right
                          cases tl with
                          | nil => rw [hu1] at hend1; simp [ended, withPrefix, withPrefixAux, hua1] at hend1
                          | cons _ _ => rw [hu1]; simp
                      have hgl := hrel12.getLast?_of_two h2
                      rw [hx₁', hx₂'] at hgl
                      cases hgl; rfl
                    subst hy1_eq; subst hy2_eq; subst hx_eq
                    have hact1_and_syn : y₁.d.action = .process ∧ y₁.seg.isSyn = true := by
                      have hev := hrop1.2.1.2.2.2.2.2.2.2.2.2.2 ([], .received y₁)
                        (by rw [hop1]; simp [withPrefix, withPrefixAux])
                      have ha := hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have hno_disc_and_init :
                          (discardsSyn y₁.arrival || (y₁.seg.header.flags.syn && net_b1.localGroup)) = false ∧
                          y₁.seg.isInitialSyn = true ∧ y₁.seg.header.flags.rst = false := by
                        have hne : c₁.proto ≠ [] := by intro h0; rw [h0] at hx₁'; cases hx₁'
                        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c₁.proto).resolve_left hne
                        rw [List.concat_eq_append] at hsp
                        have : c₁.proto.getLast? = some last := by rw [hsp]; simp
                        rw [hx₁'] at this; cases this
                        have hev_x := hrop1.1.2.2.2.2.2.2.2.2.2.2 (init, .received x₁')
                          (by rw [hsp, withPrefix_snoc]; simp)
                        have hax := hev_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        cases hd : (discardsSyn x₁'.arrival || (x₁'.seg.header.flags.syn && net_b1.localGroup)) with
                        | false =>
                          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hax
                          obtain ⟨hinit_x, hrst_x, -, -⟩ := actionOk_reopen_isInitialSyn _ _ _ _ hax hx1_reop
                          have hseg : y₁.seg = x₁'.seg := by unfold Rx.seg; rw [har1]
                          exact ⟨by rw [har1, hseg]; exact hd, by rw [hseg]; exact hinit_x,
                            by rw [hseg]; exact hrst_x⟩
                        | true =>
                          simp only [hd, ↓reduceIte] at hax
                          rw [hx1_reop] at hax; cases hax
                      have hinit := hno_disc_and_init.2.1
                      unfold Segment.isInitialSyn at hinit
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit
                      have hsyn_y : y₁.seg.header.flags.syn = true := hinit.1
                      have hack_y : y₁.seg.header.flags.ack = false := hinit.2
                      have hrst_y : y₁.seg.header.flags.rst = false := hno_disc_and_init.2.2
                      rw [hno_disc_and_init.1] at ha
                      simp only [Bool.false_eq_true, ↓reduceIte, ActionOk, phase,
                        established, peerSyn, rxs, ourSyns, txs, ourFinSeq, Option.isSome_none,
                        Bool.false_and, Bool.or_self, List.isEmpty_nil, bne_self_eq_false,
                        hack_y, hrst_y, hsyn_y] at ha
                      exact ⟨ha, hinit.1⟩
                    have hact1 : y₁.d.action = .process := hact1_and_syn.1
                    have hsyn1 : y₁.seg.isSyn = true := hact1_and_syn.2
                    have hact2 : y₂.d.action = .process := by
                      have hev := hrop2.2.1.2.2.2.2.2.2.2.2.2.2 ([], .received y₂)
                        (by rw [hop2]; simp [withPrefix, withPrefixAux])
                      have ha := hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      have hno_disc_and_init :
                          (discardsSyn y₂.arrival || (y₂.seg.header.flags.syn && net_b2.localGroup)) = false ∧
                          y₂.seg.isInitialSyn = true ∧ y₂.seg.header.flags.rst = false := by
                        have hne : c₂.proto ≠ [] := by intro h0; rw [h0] at hx₂'; cases hx₂'
                        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c₂.proto).resolve_left hne
                        rw [List.concat_eq_append] at hsp
                        have : c₂.proto.getLast? = some last := by rw [hsp]; simp
                        rw [hx₂'] at this; cases this
                        have hev_x := hrop2.1.2.2.2.2.2.2.2.2.2.2 (init, .received x₁')
                          (by rw [hsp, withPrefix_snoc]; simp)
                        have hax := hev_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        cases hd : (discardsSyn x₁'.arrival || (x₁'.seg.header.flags.syn && net_b2.localGroup)) with
                        | false =>
                          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hax
                          obtain ⟨hinit_x, hrst_x, -, -⟩ := actionOk_reopen_isInitialSyn _ _ _ _ hax hx2_reop
                          have hseg : y₂.seg = x₁'.seg := by unfold Rx.seg; rw [har2]
                          exact ⟨by rw [har2, hseg]; exact hd, by rw [hseg]; exact hinit_x,
                            by rw [hseg]; exact hrst_x⟩
                        | true =>
                          simp only [hd, ↓reduceIte] at hax
                          rw [hx2_reop] at hax; cases hax
                      have hinit := hno_disc_and_init.2.1
                      unfold Segment.isInitialSyn at hinit
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit
                      have hsyn_y : y₂.seg.header.flags.syn = true := hinit.1
                      have hack_y : y₂.seg.header.flags.ack = false := hinit.2
                      have hrst_y : y₂.seg.header.flags.rst = false := hno_disc_and_init.2.2
                      rw [hno_disc_and_init.1] at ha
                      simp only [Bool.false_eq_true, ↓reduceIte, ActionOk, phase,
                        established, peerSyn, rxs, ourSyns, txs, ourFinSeq, Option.isSome_none,
                        Bool.false_and, Bool.or_self, List.isEmpty_nil, bne_self_eq_false,
                        hack_y, hrst_y, hsyn_y] at ha
                      exact ha
                    obtain ⟨hq1, hf1⟩ := hCl1 d₁ (List.mem_cons_of_mem _ List.mem_cons_self) y₁ m₁
                      ⟨hds, by rw [hcar1, reopenCarried_getLast]⟩
                    rw [hcar1, hcar2, reopenCarried_proj, reopenCarried_proj]
                    refine ⟨Or.inr ⟨y₁, y₂, [], rfl, rfl, ht1.trans ht2.symm, hbs1.trans hbs2.symm,
                      har1.trans har2.symm, hact1, hact2, hq1, hf1, hsyn1⟩, ?_⟩
                    simp [entries, proj, Entry.event?, ended, withPrefix, withPrefixAux, hact1]
                  | resumed r =>
                  rw [hds] at hfol1 hfol2
                  obtain ⟨b₁_c, hb1_eq, hcar1, -, -⟩ := hfol1
                  obtain ⟨b₂_c, hb2_eq, hcar2, -, -⟩ := hfol2
                  cases b₁? with
                  | none => simp at hb1_eq
                  | some b₁ =>
                    cases b₂? with
                    | none => simp at hb2_eq
                    | some b₂ =>
                      simp only [Option.map_some, Option.some.injEq] at hb1_eq hb2_eq
                      subst hb1_eq; subst hb2_eq
                      have hc1_reop : c₁.start = .reopened := by
                        have hns_r : nextStart c₁.toConn (some b₁.toConn) = .resumed r :=
                          hd1_start.symm.trans hds
                        unfold nextStart at hns_r
                        cases hg : c₁.toConn.proto.getLast? with
                        | none => rw [hg] at hns_r; cases hns_r
                        | some ev =>
                          rw [hg] at hns_r
                          cases ev with
                          | received x =>
                            simp only at hns_r
                            by_cases htl : x.d.action = .toListen
                            · simp only [htl, ↓reduceIte] at hns_r
                              by_cases hr : c₁.toConn.start = .reopened
                              · exact hr
                              · simp only [hr, ↓reduceIte] at hns_r; cases hns_r
                            · simp only [htl, ↓reduceIte] at hns_r
                              split at hns_r <;> cases hns_r
                          | closed _ c0 =>
                            cases c0 with
                            | toListenTimeout =>
                              simp only at hns_r
                              by_cases hr : c₁.toConn.start = .reopened
                              · exact hr
                              · simp only [hr, ↓reduceIte] at hns_r; cases hns_r
                            | hardIcmp passive => cases passive <;> simp at hns_r
                            | _ => simp at hns_r
                          | _ => simp at hns_r
                      obtain ⟨-, -, hb_rel, hb_last⟩ := hb b₁ b₂ rfl rfl
                      obtain ⟨hb1_l, hb2_l, hb1_nd⟩ := hb_last c₁ (d₁ :: r₁') rfl hc1_reop
                      have hdrop_proj : ∀ (b : Inc Message),
                          (∃ x m, b.log.getLast? = some (.entry (.received x m))) →
                          proj (entries b.log.dropLast) = b.proto.dropLast := by
                        intro b ⟨x, m, hgl⟩
                        have hne : b.log ≠ [] := by intro h0; rw [h0] at hgl; cases hgl
                        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat b.log).resolve_left hne
                        rw [List.concat_eq_append] at hsp
                        have : b.log.getLast? = some last := by rw [hsp]; simp
                        rw [hgl] at this; cases this
                        unfold Conn.proto
                        rw [hsp, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                          List.append_nil, entries_append, proj_append]
                        simp [entries, proj, Entry.event?]
                      rw [hcar1, hcar2, resumeCarried_proj, resumeCarried_proj,
                        hdrop_proj b₁ hb1_l, hdrop_proj b₂ hb2_l]
                      exact ⟨hb_rel.dropLast, hb1_nd⟩)
          rcases hih_res k c hcr1 with hemp' | ⟨c₂', rest₂', hsuf, hsr', he1, he2⟩
          · exact Or.inl hemp'
          · refine Or.inr ⟨c₂', rest₂', by simpa using hsuf, hsr', he1, ?_⟩
            · intro hne
              obtain ⟨p₂, ext_p', hpr, hpeq, owned, hnsup⟩ := he2 hne
              refine ⟨p₂, ext_p', hpr, hpeq, owned, fun hlast => hnsup (by simpa using hlast)⟩
    · -- `xs₂ = []`, `r₁ = []`, `c₁.proto = []`.
      intro k c hc
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact Or.inl hemp
      | succ k => simp at hc

/-- Index-by-index protocol alignment of a reading of `tl₁` with a reading of
`tl₁ ++ tl₂`: the `k`-th connection log of the first, if it has protocol
events, lines up with the `k`-th log of the second; they start alike, an
ended one has exactly the same own protocol events, and a live one is
extended on the right. -/
theorem recReads_proto_align_at {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ k c₁, xs₁[k]? = some c₁ →
      c₁.proto = [] ∨
      ∃ c₂ rest₂, xs₂.drop k = c₂ :: rest₂ ∧ StartRel c₁.start c₂.start ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto ∧ pevs c₂ = pevs c₁) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  rcases h1 with ⟨⟨c10, r10, rfl, hst1, hcar1⟩, hL1, -, hRe1, -, hfl1, -, -, hOk1⟩
  rcases h2 with ⟨⟨c20, r20, rfl, hst2, hcar2⟩, hL2, -, hRe2, hLast2, hfl2, -, -, hOk2⟩
  have hflat : ((c10 :: r10).map pevs).flatten ++ proj (entries (tl₂.map Tagged.ev)) =
      ((c20 :: r20).map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← hfl1, ← hfl2,
      List.map_append, entries_append, proj_append]
  exact recReads_proto_align_aux none none (c10 :: r10) (c20 :: r20)
    (proj (entries (tl₂.map Tagged.ev)))
    (fun _ _ h => by cases h)
    Iff.rfl
    hL1 hL2 hRe1 hRe2 hLast2 hOk1 hOk2 hCl1 hLs1 hflat
    (by
      intro a b hab
      cases hab
      left
      have hst : c10.start = c20.start := hst1.trans hst2.symm
      refine ⟨c20, r20, rfl, Or.inl hst, ?_, ?_⟩
      · rw [hcar1, hcar2]; exact ProtoRel.refl []
      · rw [hcar1]; rfl)

/-- Top-level `RecReads` alignment theorem over `tl₁` and `tl₁ ++ tl₂`. -/
theorem recReads_proto_align_owned {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ c₁ ∈ xs₁,
      c₁.proto = [] ∨
      ∃ c₂ rest₂, c₂ :: rest₂ <:+ xs₂ ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            pevs c₂ = pevs c₁ ++ ext_p ∧ (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro c₁ member
  obtain ⟨k, at₁⟩ := List.mem_iff_getElem?.mp member
  rcases recReads_proto_align_at h1 h2 hCl1 hLs1 k c₁ at₁ with empty | ⟨c₂, rest₂, dropped, -, closed, live⟩
  · exact Or.inl empty
  · exact Or.inr ⟨c₂, rest₂, dropped ▸ List.drop_suffix k xs₂, fun h => (closed h).1, live⟩

/-- Protocol alignment without the owned-event readback. -/
theorem recReads_proto_align {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl₁ tl₂ : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
    (h1 : RecReads cfgOf secret tolPpm cfg tl₁ xs₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) xs₂)
    (hCl1 : AllReopenClean xs₁)
    (hLs1 : AllListenStartClean xs₁) :
    ∀ c₁ ∈ xs₁,
      c₁.proto = [] ∨
      ∃ c₂ rest₂, c₂ :: rest₂ <:+ xs₂ ∧
        (ended c₁.proto = true → ProtoRel c₁.proto c₂.proto) ∧
        (ended c₁.proto = false →
          ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p ∧
            (xs₁.getLast? = some c₁ →
              (∀ e ∈ ext_p, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
              ((∀ e ∈ proj (entries (tl₂.map Tagged.ev)), match e with | .received _ => False | _ => True) →
                ¬ Superseded (rest₂.map Inc.toConn)))) := by
  intro c member
  rcases recReads_proto_align_owned h1 h2 hCl1 hLs1 c member with empty | ⟨d, tail, suffix, closed, live⟩
  · exact Or.inl empty
  · refine Or.inr ⟨d, tail, suffix, closed, ?_⟩
    intro endedFalse
    obtain ⟨proto, ext, rel, eq, _, final⟩ := live endedFalse
    exact ⟨proto, ext, rel, eq, final⟩

/-- An active OPEN with an explicit local address names the whole pair even
when its event has no pair tag. -/
theorem activeOpen_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {c : Inc Message} {x : Tagged Message} {t : Nat} {localAddress : HostForm.Address}
    {localPort : UInt16} {remote : Lookup.Socket HostForm.Address}
    {b : Bool} {route : Option (List Nat)}
    (correct : c.Ok cfgOf secret tolPpm cfg) (member : x.ev ∈ c.own)
    (tag : TagOk c.pair x) (call : x.ev = .entry (.user t (.openActive (some localAddress) b route)))
    (opens : x.opens = some (.active localPort remote)) :
    c.pair = ⟨⟨localAddress, localPort⟩, remote⟩ := by
  obtain ⟨net, networkRead, _, trace⟩ := correct
  have openOk : OpenOk net (entries c.log) :=
    trace.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have event : Entry.user t (.openActive (some localAddress) b route) ∈ entries c.log := by
    rw [call] at member
    obtain ⟨pre, post, eq⟩ := List.append_of_mem member
    simp [Conn.log, eq, entries_append, entries]
  obtain ⟨i, atEvent⟩ := List.mem_iff_getElem?.mp event
  have localNet := ((openOk.1 i t _ atEvent).1 localAddress (Or.inl ⟨b, route, rfl⟩)).1
  have localPair : net.localAddress = c.pair.localSocket.address := by
    unfold HostForm.network at networkRead
    cases hl : c.pair.localSocket.address <;> cases hr : c.pair.remoteSocket.address <;>
      simp [hl, hr] at networkRead
    all_goals subst networkRead; rfl
  have sockets := tag.2.2.2
  rw [opens, call] at sockets
  change c.pair.localSocket.port = localPort ∧ c.pair.remoteSocket = remote at sockets
  have localSocket : c.pair.localSocket = ⟨localAddress, localPort⟩ := by
    calc
      c.pair.localSocket = ⟨c.pair.localSocket.address, c.pair.localSocket.port⟩ := rfl
      _ = _ := by rw [← localPair, localNet, sockets.1]
  calc
    c.pair = ⟨c.pair.localSocket, c.pair.remoteSocket⟩ := rfl
    _ = _ := by rw [localSocket, sockets.2]

private theorem linked_live_suffix {Message : Type} :
    ∀ (init tail : List (Inc Message)) (c : Inc Message) (before : Option (Conn Message)),
      Linked before ((init ++ c :: tail).map Inc.toConn) →
      ended c.proto = false → tail = []
  | [], [], _, _, _, _ => rfl
  | [], d :: tail, c, _, linked, live => by
      have closed : ended c.proto = true := linked.1.1
      rw [live] at closed
      cases closed
  | a :: init, tail, c, before, linked, live => by
      cases init with
      | nil =>
        exact linked_live_suffix [] tail c (some a.toConn) linked.2 live
      | cons d init =>
        exact linked_live_suffix (d :: init) tail c (some a.toConn) linked.2 live

private theorem split_last_inc {Message : Type} {xs : List (Inc Message)} {c : Inc Message}
    (last : xs.getLast? = some c) : xs = xs.dropLast ++ [c] := by
  have nonnil : xs ≠ [] := fun nil => by rw [nil] at last; cases last
  have read := List.getLast?_eq_some_getLast nonnil
  rw [last] at read
  rw [Option.some.inj read, List.dropLast_append_getLast]

/-- A live final incarnation with a nonempty protocol log aligns with the
other reading's final incarnation, including its owned events and their
starting index in the complete projected record history. -/
theorem recReads_live_last_owned {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    (first : RecReads cfgOf secret tolPpm cfg log xs)
    (second : RecReads cfgOf secret tolPpm cfg log ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (nonempty : c.proto ≠ [])
    (live : ended c.proto = false) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto ∧ pevs c = pevs d ∧
      (xs.dropLast.map pevs).flatten.length = (ys.dropLast.map pevs).flatten.length := by
  have second' : RecReads cfgOf secret tolPpm cfg (log ++ []) ys := by simpa using second
  rcases recReads_proto_align_owned first second' cleanReopen cleanListen c (List.mem_of_getLast? last) with
    empty | ⟨d, tail, suffix, _, align⟩
  · exact (nonempty empty).elim
  obtain ⟨p, ext, same, tree, owned, endFacts⟩ := align live
  have extIn := (endFacts last).1
  have empty : ext = [] := by
    cases ext with
    | nil => rfl
    | cons e rest => exact (by simpa [entries, proj] using extIn e List.mem_cons_self)
  have relation : ProtoRel c.proto d.proto := by rwa [tree, empty, List.append_nil]
  have dLive : ended d.proto = false := (ended_protoRel relation).symm.trans live
  obtain ⟨init, equation⟩ := suffix
  have linked := second.2.1
  rw [← equation] at linked
  have emptyTail := linked_live_suffix init tail d none linked dLive
  have ownSame : pevs c = pevs d := by rw [owned, empty, List.append_nil]
  have dSplit : ys = init ++ [d] := by rw [← equation, emptyTail]
  have cSplit := split_last_inc last
  have all : (xs.map pevs).flatten = (ys.map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← first.2.2.2.2.2.1,
      ← second.2.2.2.2.2.1]
  rw [cSplit, dSplit, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
    List.map_singleton, List.map_singleton, List.flatten_singleton, List.flatten_singleton, ownSame] at all
  refine ⟨d, by simp [dSplit], relation, ownSame, ?_⟩
  rw [dSplit, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  exact congrArg List.length (List.append_cancel_right all)

/-- The final live protocol traces agree even if the carried opening SYN
has different decision metadata. -/
theorem recReads_live_last_proto {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    (first : RecReads cfgOf secret tolPpm cfg log xs)
    (second : RecReads cfgOf secret tolPpm cfg log ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (nonempty : c.proto ≠ [])
    (live : ended c.proto = false) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto := by
  obtain ⟨d, selected, proto, _, _⟩ :=
    recReads_live_last_owned first second cleanReopen cleanListen last nonempty live
  exact ⟨d, selected, proto⟩

/-- A record with no own protocol events has a single fresh incarnation in
every reading, with exactly the own events of the tagged record. -/
theorem recReads_no_protocol {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg log xs)
    (noProtocol : proj (entries (log.map Tagged.ev)) = []) :
    ∃ c, xs = [c] ∧ c.start = .fresh ∧ c.carried = [] ∧ c.own = log.map Tagged.ev := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, linked, _, _, _, events, _, _, _⟩ := reads
  have projection : ((c :: rest).map pevs).flatten = [] := by
    rw [← proj_entries_flatten, ← events, noProtocol]
  have ownProtocol : pevs c = [] := (List.append_eq_nil_iff.mp
    (show pevs c ++ (rest.map pevs).flatten = [] from projection)).1
  have live : ended c.proto = false := by
    rw [proto_eq_carried_append_pevs, carried, ownProtocol]
    rfl
  have noRest := linked_live_suffix [] rest c none linked live
  subst rest
  exact ⟨c, rfl, fresh, carried, by simpa using events.symm⟩

/-- A fresh record whose only event is an active OPEN already holds the
specified tuple, before any SYN appears in the protocol log. -/
theorem recordAt_single_activeOpen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat} {x : Tagged Message}
    {t : Nat} {localAddress : HostForm.Address} {localPort : UInt16}
    {remote : Lookup.Socket HostForm.Address} {b : Bool} {route : Option (List Nat)}
    (named : nm ∈ names log) (reads : HostReads cfgOf secret tolPpm cfg log cs)
    (history : subLog nm log = [x])
    (call : x.ev = .entry (.user t (.openActive (some localAddress) b route)))
    (opens : x.opens = some (.active localPort remote)) :
    (recordAt cs log nm).tcbs = [⟨⟨localAddress, localPort⟩, remote⟩] := by
  have record := reads.1 nm named
  have noProtocol : proj (entries ((subLog nm log).map Tagged.ev)) = [] := by
    rw [history, List.map_singleton, call]
    rfl
  obtain ⟨c, singleton, fresh, carried, own⟩ := recReads_no_protocol record noProtocol
  rw [history, List.map_singleton] at own
  obtain ⟨d, selected, tag⟩ := record.2.2.2.2.2.2.2.1 0 x (by simp [history])
  rw [singleton, incAt, own] at selected
  have same : c = d := Option.some.inj selected
  subst d
  have pair := activeOpen_pair
    (record.2.2.2.2.2.2.2.2 c (by rw [singleton]; exact List.mem_cons_self))
    (by rw [own]; exact List.mem_cons_self) tag call opens
  unfold recordAt stateOf
  rw [singleton, history, List.length_singleton]
  simp only [current, carried, own, List.nil_append, List.take_succ_cons, List.take_zero, call]
  change [c.pair] = _
  rw [pair]

private theorem activeOpen_tag_of_active {Message : Type} {log : List (Tagged Message)}
    (active : activeOpen (log.map Tagged.ev) = true) :
    ∃ x ∈ log, ∃ t la b r, x.ev = .entry (.user t (.openActive la b r)) := by
  let op : UserCall → Option Bool := fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none
  have latest : lastCall (entries (log.map Tagged.ev)) op = some true := by
    change (lastCall (entries (log.map Tagged.ev)) op == some true) = true at active
    exact beq_iff_eq.mp active
  unfold lastCall at latest
  obtain ⟨entry, member, read⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? latest)
  rw [List.mem_reverse] at member
  cases entry <;> try cases read
  case user t call =>
    cases call <;> simp [op] at read
    case openActive la b r =>
      have find : ∀ es : List (Ev Message),
          Entry.user t (.openActive la b r) ∈ entries es →
          .entry (.user t (.openActive la b r)) ∈ es := by
        intro es
        induction es with
        | nil => intro empty; cases empty
        | cons e rest ih =>
          cases e <;> simp only [entries, List.mem_cons]
          case entry other =>
            rintro (rfl | later)
            · exact Or.inl rfl
            · exact Or.inr (ih later)
          all_goals intro later; exact Or.inr (ih (by simpa using later))
      obtain ⟨x, inLog, eq⟩ := List.mem_map.mp (find _ member)
      exact ⟨x, inLog, t, la, b, r, eq⟩

/-- Every reading of a native record's history before its first protocol
event gives the same held record. Explicitly addressed active OPEN calls
provide the pair when the record has a TCB. -/
theorem recordAt_no_protocol_eq {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs ds : Nat → List (Inc Message)} {nm : Nat}
    (named : nm ∈ names log) (left : HostReads cfgOf secret tolPpm cfg log cs)
    (right : HostReads cfgOf secret tolPpm cfg log ds)
    (noProtocol : proj (entries ((subLog nm log).map Tagged.ev)) = [])
    (readLocal : ∀ x ∈ subLog nm log, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a) :
    recordAt cs log nm = recordAt ds log nm := by
  let sub := subLog nm log
  obtain ⟨c, leftOne, _, leftCarried, leftOwn⟩ := recReads_no_protocol (left.1 nm named) noProtocol
  obtain ⟨d, rightOne, _, rightCarried, rightOwn⟩ := recReads_no_protocol (right.1 nm named) noProtocol
  have nowCurrent (x : Inc Message) (carried : x.carried = []) (own : x.own = sub.map Tagged.ev) :
      current [x] sub.length = some (x, sub.map Tagged.ev) := by
    have length : sub.length = (sub.map Tagged.ev).length := by simp
    rw [current, carried, own, length]
    simp
  unfold recordAt stateOf
  rw [leftOne, rightOne, nowCurrent c leftCarried leftOwn, nowCurrent d rightCarried rightOwn]
  have noProjection : proj (entries (sub.map Tagged.ev)) = [] := noProtocol
  have phaseStart (a : Agreed) : phase a [] = .start := rfl
  simp only [noProjection, ended_nil, Bool.false_eq_true, ↓reduceIte, phaseStart, beq_self_eq_true]
  change (if listens (sub.map Tagged.ev) then _ else if activeOpen (sub.map Tagged.ev) then _ else _) =
    (if listens (sub.map Tagged.ev) then _ else if activeOpen (sub.map Tagged.ev) then _ else _)
  by_cases active : activeOpen (sub.map Tagged.ev) = true
  · obtain ⟨tag, tagMember, t, la, b, r, call⟩ := activeOpen_tag_of_active active
    obtain ⟨idx, atTag⟩ := List.mem_iff_getElem?.mp tagMember
    have observe {xs : List (Inc Message)} {x : Inc Message}
        (reads : RecReads cfgOf secret tolPpm cfg sub xs) (one : xs = [x])
        (own : x.own = sub.map Tagged.ev) : TagOk x.pair tag := by
      obtain ⟨y, whereRead, tagging⟩ := reads.2.2.2.2.2.2.2.1 idx tag atTag
      have inside : idx < x.own.length := by simpa [own] using (List.getElem?_eq_some_iff.mp atTag).1
      rw [one, incAt, ite_eq_left inside] at whereRead
      obtain rfl := Option.some.inj whereRead
      exact tagging
    have leftTag := observe (left.1 nm named) leftOne leftOwn
    have rightTag := observe (right.1 nm named) rightOne rightOwn
    have fit := leftTag.2.2.2
    rw [call] at fit
    obtain ⟨lp, remote, opens⟩ : ∃ lp remote, tag.opens = some (.active lp remote) := by
      cases h : tag.opens with
      | none => simp [h, OpensOk, Ev.openCall] at fit
      | some op =>
        cases op with
        | active lp remote => exact ⟨lp, remote, rfl⟩
        | passive w => simp [h, OpensOk, Ev.openCall] at fit
    obtain ⟨addr, rfl⟩ := readLocal tag tagMember t la b r _ call opens
    have leftCorrect := (left.1 nm named).2.2.2.2.2.2.2.2 c (by rw [leftOne]; exact List.mem_cons_self)
    have rightCorrect := (right.1 nm named).2.2.2.2.2.2.2.2 d (by rw [rightOne]; exact List.mem_cons_self)
    have leftPair := activeOpen_pair leftCorrect (by rw [leftOwn]; exact List.mem_map_of_mem tagMember)
      leftTag call opens
    have rightPair := activeOpen_pair rightCorrect (by rw [rightOwn]; exact List.mem_map_of_mem tagMember)
      rightTag call opens
    rw [leftPair, rightPair]
  · simp [active]

private theorem singleton_protocol {Message : Type} (e : Ev Message) :
    proj (entries [e]) = [] ∨ ∃ pe, proj (entries [e]) = [pe] := by
  cases e with
  | entry en =>
    cases h : en.event? with
    | none => exact Or.inl (by simp [entries, proj, h])
    | some pe => exact Or.inr ⟨pe, by simp [entries, proj, h]⟩
  | dropped => exact Or.inl rfl
  | reset => exact Or.inl rfl

private theorem projection_cons {Message : Type} (e : Ev Message) (es : List (Ev Message)) :
    proj (entries (e :: es)) = proj (entries [e]) ++ proj (entries es) := by
  exact (show proj (entries ([e] ++ es)) = _ by rw [entries_append, proj_append])

/-- A projected event reads the exact source position that produced it. The
number of protocol events before that source position is its projected index. -/
theorem read_projected_event {Message : Type} (es : List (Ev Message)) (k : Nat) (pe : Event)
    (read : (proj (entries es))[k]? = some pe) :
    ∃ j e, es[j]? = some e ∧ (proj (entries (es.take j))).length = k ∧
      proj (entries [e]) = [pe] := by
  induction es generalizing k with
  | nil => cases read
  | cons e es ih =>
    rw [projection_cons] at read
    rcases singleton_protocol e with empty | ⟨head, project⟩
    · rw [empty, List.nil_append] at read
      obtain ⟨j, own, atOwn, before, readOwn⟩ := ih k read
      refine ⟨j + 1, own, atOwn, ?_, readOwn⟩
      simpa only [List.take_succ_cons, projection_cons, empty, List.nil_append] using before
    · rw [project] at read
      cases k with
      | zero =>
        obtain rfl := Option.some.inj read
        exact ⟨0, e, rfl, rfl, project⟩
      | succ k =>
        obtain ⟨j, own, atOwn, before, readOwn⟩ := ih k read
        refine ⟨j + 1, own, atOwn, ?_, readOwn⟩
        simp only [List.take_succ_cons, projection_cons, project, List.length_append,
          List.length_singleton, before, Nat.add_comm]

private theorem incAt_read_own {Message : Type} (init tail : List (Inc Message)) (c : Inc Message) (j : Nat)
    (inside : j < c.own.length) :
    incAt (init ++ c :: tail) ((init.map fun x => x.own).flatten.length + j) = some c := by
  induction init with
  | nil => simp [incAt, inside]
  | cons d rest ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append, incAt]
    split
    · omega
    · convert ih using 2
      omega

/-- A protocol event owned by one incarnation identifies the original tagged
event in the record log. The read returns that event's exact global projected
index and the incarnation selected at the original position. -/
theorem recReads_own_protocol_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {init tail : List (Inc Message)} {c : Inc Message}
    (reads : RecReads cfgOf secret tolPpm cfg log (init ++ c :: tail))
    {k : Nat} {pe : Event} (read : (pevs c)[k]? = some pe) :
    ∃ j tag, log[j]? = some tag ∧
      (proj (entries ((log.take j).map Tagged.ev))).length = (init.map pevs).flatten.length + k ∧
      proj (entries [tag.ev]) = [pe] ∧
      incAt (init ++ c :: tail) j = some c ∧ TagOk c.pair tag := by
  obtain ⟨i, e, readOwn, ownBefore, event⟩ := read_projected_event c.own k pe read
  let earlier := (init.map fun x => x.own).flatten
  let idx := earlier.length + i
  have inside := (List.getElem?_eq_some_iff.mp readOwn).1
  have flat : log.map Tagged.ev = earlier ++ c.own ++ (tail.map fun x => x.own).flatten := by
    rw [reads.2.2.2.2.2.1]
    simp [earlier, List.flatten_append, List.append_assoc]
  have readFlat : (log.map Tagged.ev)[idx]? = some e := by
    rw [flat, List.append_assoc, List.getElem?_append_right (by omega : earlier.length ≤ idx)]
    simp only [idx, Nat.add_sub_cancel_left, List.getElem?_append_left inside, readOwn]
  rw [List.getElem?_map] at readFlat
  cases readTag : log[idx]? with
  | none => simp [readTag] at readFlat
  | some tag =>
    have eventEq : tag.ev = e := Option.some.inj (by simpa only [readTag, Option.map_some] using readFlat)
    have ownInc := incAt_read_own init tail c i inside
    obtain ⟨d, selected, tagOk⟩ := reads.2.2.2.2.2.2.2.1 idx tag readTag
    rw [ownInc] at selected
    obtain rfl := Option.some.inj selected
    refine ⟨idx, tag, readTag, ?_, by rwa [eventEq], ownInc, tagOk⟩
    rw [List.map_take, flat, List.append_assoc, List.take_append, List.take_of_length_le (by omega : earlier.length ≤ idx)]
    simp only [idx, Nat.add_sub_cancel_left, List.take_append_of_le_length (Nat.le_of_lt inside)]
    rw [entries_append, proj_append, List.length_append, ownBefore, proj_entries_flatten]

/-- Distinct source positions that project to protocol events have distinct
projected indices, even when the events themselves have identical values. -/
theorem projected_tag_index_unique {Message : Type} {log : List (Tagged Message)}
    {i j : Nat} {a b : Tagged Message} {pa pb : Event}
    (atA : log[i]? = some a) (atB : log[j]? = some b)
    (projectA : proj (entries [a.ev]) = [pa]) (projectB : proj (entries [b.ev]) = [pb])
    (same : (proj (entries ((log.take i).map Tagged.ev))).length =
      (proj (entries ((log.take j).map Tagged.ev))).length) : i = j := by
  let count (k : Nat) := (proj (entries ((log.take k).map Tagged.ev))).length
  have mono {p q : Nat} (le : p ≤ q) : count p ≤ count q := by
    have split : log.take p ++ (log.take q).drop p = log.take q := by
      rw [show log.take p = (log.take q).take p by rw [List.take_take, Nat.min_eq_left le]]
      exact List.take_append_drop _ _
    unfold count
    rw [← split, List.map_append, entries_append, proj_append, List.length_append]
    omega
  have increases {p : Nat} {x : Tagged Message} {pe : Event}
      (source : log[p]? = some x) (projects : proj (entries [x.ev]) = [pe]) :
      count (p + 1) = count p + 1 := by
    obtain ⟨inside, real⟩ := List.getElem?_eq_some_iff.mp source
    unfold count
    rw [List.take_succ_eq_append_getElem inside, real, List.map_append, entries_append,
      proj_append, List.map_singleton, projects, List.length_append, List.length_singleton]
  change count i = count j at same
  rcases Nat.lt_trichotomy i j with before | equal | after
  · have steps := mono (Nat.succ_le_of_lt before)
    rw [increases atA projectA] at steps
    omega
  · exact equal
  · have steps := mono (Nat.succ_le_of_lt after)
    rw [increases atB projectB] at steps
    omega

/-- If the final incarnation of each reading owns protocol events, their
last owned protocol event is one and the same original tag of the record. -/
theorem recReads_last_protocol_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {beforeC beforeD : List (Inc Message)} {c d : Inc Message}
    (left : RecReads cfgOf secret tolPpm cfg log (beforeC ++ [c]))
    (right : RecReads cfgOf secret tolPpm cfg log (beforeD ++ [d]))
    {pe₁ pe₂ : Event} (lastC : (pevs c).getLast? = some pe₁)
    (lastD : (pevs d).getLast? = some pe₂) :
    ∃ tag ∈ log, proj (entries [tag.ev]) = [pe₁] ∧ pe₁ = pe₂ ∧ TagOk c.pair tag ∧ TagOk d.pair tag := by
  have read {xs : List (Inc Message)} {x : Inc Message} {pe : Event}
      (reads : RecReads cfgOf secret tolPpm cfg log (xs ++ [x])) (last : (pevs x).getLast? = some pe) :
      ∃ j tag, log[j]? = some tag ∧
        (proj (entries ((log.take j).map Tagged.ev))).length =
          (proj (entries (log.map Tagged.ev))).length - 1 ∧
        proj (entries [tag.ev]) = [pe] ∧ TagOk x.pair tag := by
    rw [List.getLast?_eq_getElem?] at last
    obtain ⟨j, tag, source, absolute, event, _, ok⟩ :=
      recReads_own_protocol_tag (tail := []) reads last
    have len := (List.getElem?_eq_some_iff.mp last).1
    have all : (proj (entries (log.map Tagged.ev))).length =
        (xs.map pevs).flatten.length + (pevs x).length := by
      rw [reads.2.2.2.2.2.1, proj_entries_flatten, List.map_append, List.flatten_append]
      simp
    refine ⟨j, tag, source, ?_, event, ok⟩
    rw [absolute, all]
    omega
  obtain ⟨i, a, readA, indexA, projectA, tagA⟩ := read left lastC
  obtain ⟨j, b, readB, indexB, projectB, tagB⟩ := read right lastD
  have index := projected_tag_index_unique readA readB projectA projectB (indexA.trans indexB.symm)
  subst j
  rw [readA] at readB
  obtain rfl := Option.some.inj readB
  have same : pe₁ = pe₂ := List.cons.inj (projectA.symm.trans projectB) |>.1
  exact ⟨a, List.mem_of_getElem? readA, projectA, same, tagA, tagB⟩

/-- A tagged send or receive in a valid record is addressed. Wire-only
placeholders for them are excluded by the endpoint log's shape. -/
theorem recReads_addressed_segment_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs : List (Inc Message)} {tag : Tagged Message}
    (reads : RecReads cfgOf secret tolPpm cfg log xs) (member : tag ∈ log)
    {pe : Event} (projected : proj (entries [tag.ev]) = [pe])
    (segment : (∃ tx, pe = .sent tx) ∨ ∃ rx, pe = .received rx) : tag.ev.addressed = true := by
  have eventMember := List.mem_map_of_mem (f := Tagged.ev) member
  rw [reads.2.2.2.2.2.1] at eventMember
  obtain ⟨own, inOwn, heard⟩ := List.mem_flatten.mp eventMember
  obtain ⟨c, inRecord, rfl⟩ := List.mem_map.mp inOwn
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 c inRecord
  cases heardAs : tag.ev with
  | dropped => rfl
  | reset => rfl
  | entry e =>
    have asEntry : e ∈ entries c.log := by
      rw [heardAs] at heard
      obtain ⟨pre, post, eq⟩ := List.append_of_mem heard
      simp [Conn.log, eq, entries_append, entries]
    have shape := trace.1 e asEntry
    rw [heardAs] at projected
    have eventProjected : e.event? = some pe := by
      cases projectedEntry : e.event? with
      | none => simp [entries, proj, projectedEntry] at projected
      | some event => simpa [entries, proj, projectedEntry] using projected
    rcases segment with ⟨tx, rfl⟩ | ⟨rx, rfl⟩
    all_goals
      cases e <;> simp [Entry.event?, Ev.addressed] at eventProjected ⊢
      case wire event =>
        subst event
        exact False.elim shape
      case user t call =>
        cases call <;> simp [Entry.event?] at eventProjected

/-- A final send or receive owned by both readings fixes their current pair. -/
theorem recReads_last_segment_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {beforeC beforeD : List (Inc Message)} {c d : Inc Message}
    (left : RecReads cfgOf secret tolPpm cfg log (beforeC ++ [c]))
    (right : RecReads cfgOf secret tolPpm cfg log (beforeD ++ [d]))
    {pe₁ pe₂ : Event} (lastC : (pevs c).getLast? = some pe₁)
    (lastD : (pevs d).getLast? = some pe₂)
    (segment : (∃ tx, pe₁ = .sent tx) ∨ ∃ rx, pe₁ = .received rx) : c.pair = d.pair := by
  obtain ⟨tag, member, projection, _, tagC, tagD⟩ := recReads_last_protocol_tag left right lastC lastD
  have addressed := recReads_addressed_segment_tag left member projection segment
  exact Option.some.inj ((tagC.2.1 addressed).symm.trans (tagD.2.1 addressed))

/-- A sent or received segment owned by the live final incarnation fixes
its pair in every reading of the same record. Later metadata and protocol
events need not be addressed. -/
theorem recReads_live_owned_segment_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    (left : RecReads cfgOf secret tolPpm cfg log xs)
    (right : RecReads cfgOf secret tolPpm cfg log ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (live : ended c.proto = false)
    {k : Nat} {pe : Event} (read : (pevs c)[k]? = some pe)
    (segment : (∃ tx, pe = .sent tx) ∨ ∃ rx, pe = .received rx) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto ∧ c.pair = d.pair := by
  have nonempty : c.proto ≠ [] := by
    rw [proto_eq_carried_append_pevs c]
    intro empty
    have ownEmpty := (List.append_eq_nil_iff.mp empty).2
    rw [ownEmpty] at read
    cases read
  obtain ⟨d, lastD, protocol, own, offset⟩ :=
    recReads_live_last_owned left right cleanReopen cleanListen last nonempty live
  have splitLeft : RecReads cfgOf secret tolPpm cfg log (xs.dropLast ++ c :: []) :=
    (split_last_inc last) ▸ left
  have splitRight : RecReads cfgOf secret tolPpm cfg log (ys.dropLast ++ d :: []) :=
    (split_last_inc lastD) ▸ right
  obtain ⟨i, a, readA, indexA, projectA, _, tagA⟩ := recReads_own_protocol_tag splitLeft read
  obtain ⟨j, b, readB, indexB, projectB, _, tagB⟩ :=
    recReads_own_protocol_tag splitRight (by rw [← own]; exact read)
  have index : i = j := projected_tag_index_unique readA readB projectA projectB (by rw [indexA, indexB, offset])
  subst j
  rw [readA] at readB
  obtain rfl := Option.some.inj readB
  have addressed := recReads_addressed_segment_tag left (List.mem_of_getElem? readA) projectA segment
  exact ⟨d, lastD, protocol, Option.some.inj ((tagA.2.1 addressed).symm.trans (tagB.2.1 addressed))⟩

/-! ## Master extraction theorems from `HostCalls.form.Recoverable` -/

theorem subLog_append {Message : Type} (nm : Nat) (L₁ L₂ : List (HostEv Message)) :
    subLog nm (L₁ ++ L₂) = subLog nm L₁ ++ subLog nm L₂ := by
  induction L₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn m x => by_cases h : m = nm <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem names_append {Message : Type} (L₁ L₂ : List (HostEv Message)) :
    names (L₁ ++ L₂) = names L₁ ++ names L₂ := by
  induction L₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [names, ih]

theorem own_ext_no_received {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L_pre : List (HostEv Message)} {ext : List (CallsEv Message)} {cs₂ : Nat → List (Inc Message)}
    (hR2 : HostReads cfgOf secret tolPpm cfg (L_pre ++ toHostLog ext) cs₂)
    (hown : ∀ e ∈ ext, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e)
    (nm : Nat) :
    ∀ e ∈ proj (entries ((subLog nm (toHostLog ext)).map Tagged.ev)),
      match e with | .received _ => False | _ => True := by
  intro ev hev
  obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev
  -- Trace `ent` back to some `x ∈ subLog nm (toHostLog ext)`.
  have hex_x : ∃ x ∈ subLog nm (toHostLog ext), x.ev = .entry ent ∨
      (∃ t s err, x.ev = .reset t s err ∧ ent = .optionReset t s.bytes err) := by
    have hgo : ∀ (xs : List (Tagged Message)), ent ∈ entries (xs.map Tagged.ev) →
        ∃ x ∈ xs, x.ev = .entry ent ∨
          (∃ t s err, x.ev = .reset t s err ∧ ent = .optionReset t s.bytes err) := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x rest ih =>
        intro h
        cases hx : x.ev with
        | entry e0 =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inl hx⟩
          · obtain ⟨y, hy, hye⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
        | dropped t s err =>
          simp only [List.map_cons, hx, entries] at h
          obtain ⟨y, hy, hye⟩ := ih h
          exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
        | reset t s err =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr ⟨t, s, err, hx, rfl⟩⟩
          · obtain ⟨y, hy, hye⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
    exact hgo _ hent
  obtain ⟨x, hx_sub, hx_ev⟩ := hex_x
  -- Show `HostEv.conn nm x ∈ toHostLog ext`.
  have hx_mem : HostEv.conn nm x ∈ toHostLog ext := by
    have hgo : ∀ (L : List (HostEv Message)), x ∈ subLog nm L → HostEv.conn nm x ∈ L := by
      intro L
      induction L with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | conn m y =>
          by_cases hm : m = nm
          · subst hm
            simp only [subLog, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
          · simp only [subLog, hm, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih h)
        | _ => exact List.mem_cons_of_mem _ (ih h)
    exact hgo _ hx_sub
  -- Suppose `ev = .received r`.
  cases ev with
  | received r =>
    -- Then `ent = .received r m` (since `ShapeOk` rules out `.wire (.received r)` — wait,
    -- even simpler: `x` came from some `ce ∈ ext` with `ce.below = []`, and `HostReads` gives `TagOk`!).
    have hshape : ∀ e, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e →
        ∀ y, HostEv.conn nm y ∈ toHostLog [e] →
          y.below nm = [] := by
      intro e ho y hy
      cases e with
      | host he =>
        simp only [toHostLog, List.mem_singleton] at hy
        subst hy
        have hb : (CallsEv.host (HostEv.conn nm y)).below = [] := ho.1
        simp only [CallsEv.below, HostEv.below, List.map_eq_nil_iff] at hb
        exact hb
      | connRstOwe _ _ _ _ _ _ _ =>
        have hb := ho.1; simp [HostCalls.form, CallsEv.below] at hb
      | abortOwe _ _ _ _ _ =>
        have ha := ho.2; simp [HostCalls.form, CallsEv.above] at ha
      | unsentSeg _ _ _ _ _ =>
        have hb := ho.1; simp [HostCalls.form, CallsEv.below] at hb
      | queueReport nm' t' r' =>
        simp only [toHostLog, List.mem_singleton] at hy
        cases hy
        rfl
      | negativeAdvice nm' pair' t' =>
        simp only [toHostLog, List.mem_singleton] at hy
        cases hy
        rfl
      | _ => simp [toHostLog] at hy
    have hbelow_nil : x.below nm = [] := by
      have hfind : ∀ (es : List (CallsEv Message)), HostEv.conn nm x ∈ toHostLog es →
          (∀ e ∈ es, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e) →
          x.below nm = [] := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons e rest ih =>
          intro h ho
          have hsp : toHostLog (e :: rest) = toHostLog [e] ++ toHostLog rest := by
            rw [← List.singleton_append, toHostLog_append]
          rw [hsp, List.mem_append] at h
          rcases h with h1 | h2
          · exact hshape e (ho e List.mem_cons_self) x h1
          · exact ih h2 (fun e' he' => ho e' (List.mem_cons_of_mem _ he'))
      exact hfind ext hx_mem hown
    -- From `hR2`, `x` satisfies `TagOk c.pair x` for some `c ∈ cs₂ nm`!
    have hnm_in : nm ∈ names (L_pre ++ toHostLog ext) := by
      have hgo : ∀ (L : List (HostEv Message)), HostEv.conn nm x ∈ L → nm ∈ names L := by
        intro L
        induction L with
        | nil => intro h; cases h
        | cons e rest ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | hr
          · exact List.mem_cons_self
          · cases e <;> simp [names, ih hr]
      exact hgo _ (List.mem_append_right _ hx_mem)
    have hrec2 := hR2.1 nm hnm_in
    have hx_sub2 : x ∈ subLog nm (L_pre ++ toHostLog ext) := by
      rw [subLog_append]; exact List.mem_append_right _ hx_sub
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx_sub2
    obtain ⟨c, hc_at, htag⟩ := hrec2.2.2.2.2.2.2.2.1 k x hk
    -- Now check `ent`: `Entry.event? ent = some (.received r)` means `ent = .received r m` or `ent = .wire (.received r)`.
    rcases hx_ev with hx_ent | ⟨_, _, _, _, hent_opt⟩
    · cases ent with
      | received r' m =>
        simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev_eq
        subst hev_eq
        have hpair : x.pair = some c.pair := htag.2.1 (by simp [hx_ent, Ev.addressed])
        simp [Tagged.below, hx_ent, Ev.below, hpair] at hbelow_nil
      | wire w =>
        -- `ShapeOk` on `c` forbids `.wire (.received r)`!
        simp only [Entry.event?, Option.some.injEq] at hev_eq
        subst hev_eq
        have hc_mem : c ∈ cs₂ nm := incAt_mem _ _ _ hc_at
        obtain ⟨_, _, _, htr_c⟩ := hrec2.2.2.2.2.2.2.2.2 c hc_mem
        -- Show `Ev.entry (.wire (.received r)) ∈ c.own` (hence `.wire (.received r) ∈ entries c.log`)!
        have hev_in_own : Ev.entry (Entry.wire (.received r)) ∈ c.own := by
          have hfl := hrec2.2.2.2.2.2.1
          -- `x.ev` is at index `k` of `(subLog nm ...).map Tagged.ev = (cs₂ nm).map own |>.flatten`,
          -- and `incAt (cs₂ nm) k = some c`, so `x.ev ∈ c.own`!
          have hgo_inc : ∀ (cs : List (Inc Message)) (j : Nat) (e : Ev Message),
              ((cs.map fun d => d.own).flatten)[j]? = some e → incAt cs j = some c → e ∈ c.own := by
            intro cs
            induction cs with
            | nil => intro _ _ _ h; cases h
            | cons d rest ih =>
              intro j e hj hat
              simp only [incAt] at hat
              simp only [List.map_cons, List.flatten_cons] at hj
              by_cases hlt : j < d.own.length
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hat
                subst hat
                rw [List.getElem?_append_left hlt] at hj
                exact List.mem_of_getElem? hj
              · simp only [hlt, ↓reduceIte] at hat
                rw [List.getElem?_append_right (by omega)] at hj
                exact ih (j - d.own.length) e hj hat
          have hget_ev : ((cs₂ nm).map fun d => d.own).flatten[k]? = some x.ev := by
            rw [← hfl, List.getElem?_map, hk]; rfl
          rw [← hx_ent]
          exact hgo_inc (cs₂ nm) k x.ev hget_ev hc_at
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log
          rw [entries_append]
          apply List.mem_append_right
          have hgo_ent : ∀ (l : List (Ev Message)), Ev.entry (Entry.wire (.received r)) ∈ l →
              Entry.wire (.received r) ∈ entries l := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a r' ih =>
              intro h
              rcases List.mem_cons.mp h with rfl | hr
              · exact List.mem_cons_self
              · cases a <;> simp [entries, ih hr]
          exact hgo_ent c.own hev_in_own
        exact htr_c.1 _ hent_in
      | user _ uc => cases uc <;> simp [Entry.event?] at hev_eq
      | _ => simp [Entry.event?] at hev_eq
    · rw [hent_opt] at hev_eq; simp [Entry.event?] at hev_eq
  | _ => trivial

/-- Every `CallsEv.deferred t_def nm ∈ l ++ ext` with `t_def < r.t + ackDelayMs`,
when `r.From t' ext` and `r.t + ackDelayMs ≤ t'`, must already be in `l`. -/
theorem ackDeferredBelow_of_from {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l ext : List (CallsEv Message)} {nm : Nat} {r : Rx} {t' : Nat}
    (hfrom : (HostCalls.form Message cfgOf secret tolPpm cfg).From t' ext)
    (hdef : AckDeferredBelow (l ++ ext) nm r)
    (hle : r.t + ackDelayMs ≤ t') :
    AckDeferredBelow l nm r := by
  obtain ⟨t_def, hmem, h1, h2⟩ := hdef
  rcases List.mem_append.mp hmem with hm1 | hm2
  · exact ⟨t_def, hm1, h1, h2⟩
  · have := hfrom (.deferred t_def nm) hm2 t_def rfl
    omega

theorem mem_subLog_time_of_pevs {Message : Type} {tl : List (Tagged Message)}
    {xs : List (Inc Message)}
    (hfl : tl.map Tagged.ev = (xs.map fun c => c.own).flatten)
    {c : Inc Message} (hc : c ∈ xs) {ev : Event} (hev : ev ∈ pevs c) :
    ∃ x ∈ tl, x.ev.time = some ev.time := by
  obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev
  have hmem_own : ∃ e ∈ c.own, e.time = some ev.time := by
    have hgo : ∀ (es : List (Ev Message)), ent ∈ entries es → ∃ e ∈ es, e.time = some ev.time := by
      intro es
      induction es with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | entry e0 =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · refine ⟨.entry ent, List.mem_cons_self, ?_⟩
            cases ent with
            | user _ uc =>
              cases uc <;> simp [Entry.event?] at hev_eq
              subst hev_eq; rfl
            | _ =>
              simp [Entry.event?] at hev_eq
              all_goals subst hev_eq; rfl
          · obtain ⟨e', he', ht'⟩ := ih hr
            exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
        | dropped t s err =>
          obtain ⟨e', he', ht'⟩ := ih h
          exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
        | reset t s err =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · simp [Entry.event?] at hev_eq
          · obtain ⟨e', he', ht'⟩ := ih hr
            exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
    exact hgo c.own hent
  obtain ⟨e, he_own, he_t⟩ := hmem_own
  have he_flat : e ∈ (xs.map fun d => d.own).flatten := by
    rw [List.mem_flatten]
    exact ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, he_own⟩
  rw [← hfl] at he_flat
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he_flat
  exact ⟨x, hx, by rw [hxe]; exact he_t⟩

theorem mem_subLog_time_of_proto_aux {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} :
    ∀ (b? : Option (Inc Message)) (xs : List (Inc Message)),
      (∀ b, b? = some b → ∀ ev ∈ b.proto, ∃ x ∈ tl, x.ev.time = some ev.time) →
      Linked (b?.map Inc.toConn) (xs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs →
      (∀ c ∈ xs, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ xs, ∀ ev ∈ pevs c, ∃ x ∈ tl, x.ev.time = some ev.time) →
      (∀ c r, xs = c :: r → ∀ ev ∈ proj (entries c.carried), ∃ x ∈ tl, x.ev.time = some ev.time) →
      ∀ c ∈ xs, ∀ ev ∈ c.proto, ∃ x ∈ tl, x.ev.time = some ev.time := by
  intro b? xs
  induction xs generalizing b? with
  | nil => intro _ _ _ _ _ _ _ hc; cases hc
  | cons c rest ih =>
    intro hb hL hRe hOk hpevs hhead
    have hc_all : ∀ ev ∈ c.proto, ∃ x ∈ tl, x.ev.time = some ev.time := by
      intro ev hev
      rw [proto_eq_carried_append_pevs c, List.mem_append] at hev
      rcases hev with hcar | hp
      · exact hhead c rest rfl ev hcar
      · exact hpevs c List.mem_cons_self ev hp
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd_rest
    · exact hc_all
    · cases rest with
      | nil => cases hd_rest
      | cons d0 rest' =>
        refine ih (some c) (fun b hb' => by cases hb'; exact hc_all) hL.2 hRe.2
          (fun e he => hOk e (List.mem_cons_of_mem _ he))
          (fun e he => hpevs e (List.mem_cons_of_mem _ he))
          ?_ d hd_rest
        intro a b hab ev hev
        cases hab
        have hfol := hL.1.2.2
        rw [show d0.toConn.start = d0.start from rfl] at hfol
        cases hds : d0.start with
        | fresh =>
          rw [hds] at hfol; rw [hfol] at hev; cases hev
        | listen =>
          rw [hds] at hfol; rw [hfol] at hev
          have hlc_proj : ∀ (a : Agreed) (l : List (Ev Message)),
              proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
            intro a l
            unfold listenCarried
            dsimp only
            rw [entries_append, proj_append]
            have hfilt : ∀ (p : Ev Message → Bool) (xs : List (Ev Message)),
                (∀ x ∈ xs, p x = true → ∀ en, x = .entry en → en.event? = none) →
                proj (entries (xs.filter p)) = [] := by
              intro p xs hp
              induction xs with
              | nil => rfl
              | cons x xs ih =>
                have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
                cases hpx : p x
                · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]; exact ih'
                · cases x with
                  | entry en =>
                    have he := hp _ List.mem_cons_self hpx en rfl
                    simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, he]
                    exact ih'
                  | dropped _ _ _ =>
                    simp only [List.filter_cons, hpx, ↓reduceIte, entries]
                    exact ih'
                  | reset _ _ _ =>
                    simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, Entry.event?]
                    exact ih'
            rw [hfilt _ _ (fun x _ hx en hxe => by
              subst hxe
              cases en with
              | user _ uc => cases uc <;> simp [isListenerSetting, UserCall.isSetting] at hx <;> rfl
              | _ => simp at hx), List.append_nil]
          rw [hlc_proj] at hev
          have hsub : ev ∈ c.proto := by
            unfold Conn.proto Conn.log
            unfold startPrefix at hev
            have hsp : c.log = c.log.take (((List.range (c.log.length + 1)).filter fun n =>
                phase c.agreed (proj (entries (c.log.take n))) == .start).getLast?.getD 0) ++
                c.log.drop (((List.range (c.log.length + 1)).filter fun n =>
                phase c.agreed (proj (entries (c.log.take n))) == .start).getLast?.getD 0) :=
              (List.take_append_drop _ _).symm
            rw [show c.carried ++ c.own = c.log from rfl, hsp, entries_append, proj_append]
            exact List.mem_append_left _ hev
          exact hc_all ev hsub
        | reopened =>
          rw [hds] at hfol
          obtain ⟨x0, y0, m0, -, hcar0⟩ := hfol
          obtain ⟨net_c, hnet_c, -, -⟩ := hOk c List.mem_cons_self
          have hrop := hRe.1 hds net_c hnet_c
          obtain ⟨x', y', tail', hx', -, hop, ht, -, -⟩ := hrop.2.2.1
          have hy_eq : y0 = y' := by
            have hp : d0.proto = .received y0 :: pevs d0 := by
              rw [proto_eq_carried_append_pevs d0, hcar0, reopenCarried_proj]; rfl
            rw [hp] at hop; cases hop; rfl
          subst hy_eq
          rw [hcar0, reopenCarried_proj, List.mem_singleton] at hev
          subst hev
          have hx_mem : Event.received x' ∈ c.proto := List.mem_of_getLast? hx'
          obtain ⟨x, hx, hxt⟩ := hc_all (.received x') hx_mem
          exact ⟨x, hx, by simpa [Event.time, ht] using hxt⟩
        | resumed =>
          rw [hds] at hfol
          obtain ⟨b_c, hbc, hcar0, -⟩ := hfol
          cases b? with
          | none => simp at hbc
          | some b =>
            simp only [Option.map_some, Option.some.injEq] at hbc
            subst hbc
            rw [hcar0, resumeCarried_proj] at hev
            have hsub : ev ∈ b.proto := by
              cases hne : b.log with
              | nil => rw [hne] at hev; cases hev
              | cons _ _ =>
                have hsp : b.log = b.log.dropLast ++ [b.log.getLast (by simp [hne])] :=
                  (List.dropLast_append_getLast (by simp [hne])).symm
                unfold Conn.proto
                rw [hsp, entries_append, proj_append]
                exact List.mem_append_left _ hev
            exact hb b rfl ev hsub

theorem proto_event_time_le {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {t' : Nat} (ht' : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t')
    {nm : Nat} (hnm : nm ∈ names L) {c : Inc Message} (hc : c ∈ cs nm)
    {ev : Event} (hev : ev ∈ c.proto) :
    ev.time ≤ t' := by
  obtain ⟨⟨c0, r0, hcs, -, hcar0⟩, hL, -, hRe, -, hfl, -, -, hOk⟩ := hR.1 nm hnm
  have hmem := mem_subLog_time_of_proto_aux none (cs nm)
    (fun _ h => by cases h) hL hRe hOk
    (fun d hd e he => mem_subLog_time_of_pevs hfl hd he)
    (fun d r hdr e he => by rw [hcs] at hdr; cases hdr; rw [hcar0] at he; cases he)
    c hc ev hev
  obtain ⟨x, hx_sub, hxt⟩ := hmem
  have hxL : HostEv.conn nm x ∈ L := by
    have hgo : ∀ (K : List (HostEv Message)), x ∈ subLog nm K → HostEv.conn nm x ∈ K := by
      intro K
      induction K with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | conn m y =>
          by_cases hm : m = nm
          · subst hm
            simp only [subLog, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
          · simp only [subLog, hm, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih h)
        | _ => exact List.mem_cons_of_mem _ (ih h)
    exact hgo L hx_sub
  exact ht' (HostEv.conn nm x) hxL ev.time hxt

/-- **Master Extraction Theorem 1 (`AckDeadlinesOkCalls`):**
If `l` is `HostReads`-read by `cs₁` (all events in `toHostLog l` at `≤ t'`) and
`HostCalls.form.Recoverable l t'`, then every incarnation `c₁ ∈ cs₁ nm` satisfying
`SynsWsConsistent c₁.proto` (with `AllReopenClean (cs₁ nm)`) satisfies
`AckDeadlinesOkCalls l nm c₁.agreed c₁.proto`. -/
theorem ackDeadlinesOkCalls_of_recoverable {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs₁ : Nat → List (Inc Message)} {t' : Nat}
    (hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs₁)
    (ht' : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t')
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg).Recoverable l t')
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    (hCl1 : AllReopenClean (cs₁ nm))
    (hLs1 : AllListenStartClean (cs₁ nm))
    {c₁ : Inc Message} (hc₁ : c₁ ∈ cs₁ nm) (hws : SynsWsConsistent c₁.proto) :
    AckDeadlinesOkCalls l nm c₁.agreed c₁.proto := by
  obtain ⟨ext, hown, hfrom, ⟨cs₂, hR2, hack2, _⟩, _, _, _⟩ := hrec
  rw [toHostLog_append] at hR2 hack2
  have hnm2 : nm ∈ names (toHostLog l ++ toHostLog ext) := by
    rw [names_append]; exact List.mem_append_left _ hnm
  have hrec1 := hR1.1 nm hnm
  have hrec2 := hR2.1 nm hnm2
  rw [subLog_append] at hrec2
  rcases recReads_proto_align hrec1 hrec2 hCl1 hLs1 c₁ hc₁ with hemp | ⟨c₂, rest₂, hsuf, hEnd, hLive⟩
  · intro i j r hij hi; rw [hemp] at hi; simp at hi
  · have hc₂_mem : c₂ ∈ cs₂ nm := hsuf.subset List.mem_cons_self
    obtain ⟨net₁, -, -, htr1⟩ := hrec1.2.2.2.2.2.2.2.2 c₁ hc₁
    obtain ⟨net₂, -, -, htr2⟩ := hrec2.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
    have hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
    have hsplit : ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p := by
      cases he : ended c₁.proto with
      | true => exact ⟨c₂.proto, [], hEnd he, (List.append_nil _).symm⟩
      | false =>
        obtain ⟨p₂, ext_p, hpr, hpeq, -⟩ := hLive he
        exact ⟨p₂, ext_p, hpr, hpeq⟩
    obtain ⟨p₂, ext_p, hrel, hc2_eq⟩ := hsplit
    rw [hc2_eq] at hv2
    have hack_c2 := hack2 nm hnm2 c₂ hc₂_mem
    rw [hc2_eq] at hack_c2
    intro i j r hij hi hneeds ⟨e, hj, hge⟩
    have hjlt : j < c₁.proto.length := (List.getElem?_eq_some_iff.mp hj).1
    have hilt : i < c₁.proto.length := by omega
    have hlen : c₁.proto.length = p₂.length := hrel.length
    have hne := needsAck_and_acksRx_eq hv1 hv2 hrel hws hi
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hfalse := (hne.1 hi0).1
      rw [hfalse] at hneeds; cases hneeds
    obtain ⟨hi2, hneeds_eq, hacks_eq⟩ := hne.2 hipos
    have hneeds2 : needsAck c₂.agreed ((p₂ ++ ext_p).take i) r = true := by
      rw [← hneeds_eq]; exact hneeds
    have hj2 : (p₂ ++ ext_p)[j]? = some e := by
      rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega), hj]
    rcases hack_c2 i j r hij hi2 hneeds2 ⟨e, hj2, hge⟩ with
      ⟨k, tx, hik, hkj, htk2, hkt, hacks2⟩ | hdef2
    · left
      have htk1 : c₁.proto[k]? = some (.sent tx) := by
        rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega)] at htk2
        exact htk2
      exact ⟨k, tx, hik, hkj, htk1, hkt, by rw [hacks_eq hneeds tx]; exact hacks2⟩
    · right
      have he_le : e.time ≤ t' := proto_event_time_le hR1 ht' hnm hc₁ (List.mem_of_getElem? hj)
      exact ackDeferredBelow_of_from hfrom hdef2 (Nat.le_trans hge he_le)

/-- **Master Extraction Theorem 2 (Live `needsAck` deadline):**
If `l` is `HostReads`-read by `cs₁` and `HostCalls.form.Recoverable l t'`, then for
every live last incarnation `c₁` of `cs₁ nm` (`ended c₁.proto = false`) satisfying
`SynsWsConsistent c₁.proto` (with `AllReopenClean (cs₁ nm)`), every `needsAck`
arrival `r` in `c₁.proto` is either already acknowledged in `c₁.proto` (within
`< r.t + ackDelayMs` or `AckDeferredBelow l nm r`), or `t' < r.t + ackDelayMs`,
or `AckDeferredBelow l nm r`. -/
theorem unacked_needsAck_deadline_of_recoverable {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs₁ : Nat → List (Inc Message)} {t' : Nat}
    (hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs₁)
    (ht' : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t')
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg).Recoverable l t')
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    (hCl1 : AllReopenClean (cs₁ nm))
    (hLs1 : AllListenStartClean (cs₁ nm))
    {c₁ : Inc Message} (hlast : (cs₁ nm).getLast? = some c₁)
    (hne_end : ended c₁.proto = false) (hws : SynsWsConsistent c₁.proto) :
    ∀ i r, c₁.proto[i]? = some (.received r) → needsAck c₁.agreed (c₁.proto.take i) r = true →
      (∃ k tx, i < k ∧ c₁.proto[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx c₁.agreed (c₁.proto.take i) r tx = true) ∨
      t' < r.t + ackDelayMs ∨ AckDeferredBelow l nm r := by
  obtain ⟨ext, hown, hfrom, ⟨cs₂, hR2, _, hlive2⟩, _, _, _⟩ := hrec
  rw [toHostLog_append] at hR2 hlive2
  have hnm2 : nm ∈ names (toHostLog l ++ toHostLog ext) := by
    rw [names_append]; exact List.mem_append_left _ hnm
  have hrec1 := hR1.1 nm hnm
  have hrec2 := hR2.1 nm hnm2
  rw [subLog_append] at hrec2
  have hc₁ : c₁ ∈ cs₁ nm := List.mem_of_getLast? hlast
  rcases recReads_proto_align hrec1 hrec2 hCl1 hLs1 c₁ hc₁ with hemp | ⟨c₂, rest₂, hsuf, _, hLive⟩
  · intro i r hi; rw [hemp] at hi; simp at hi
  · obtain ⟨p₂, ext_p, hrel, hc2_eq, hlast_info⟩ := hLive hne_end
    have hnorx := own_ext_no_received hR2 hown nm
    obtain ⟨hext_sub, hnsup_fn⟩ := hlast_info hlast
    have hnsup' : ¬ Superseded (rest₂.map Inc.toConn) := hnsup_fn hnorx
    -- Extract `IncFinishedCalls` on `c₂` from `hlive2 nm hnm2` and `c₂ :: rest₂ <:+ cs₂ nm`.
    have hfin_c2 : IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c₂ := by
      have hgo : ∀ (xs : List (Inc Message)),
          IncLive (IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm) xs →
          c₂ :: rest₂ <:+ xs → IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c₂ := by
        intro xs
        induction xs with
        | nil => intro _ hs; obtain ⟨pre, hp⟩ := hs; cases pre <;> simp at hp
        | cons a r ih =>
          intro hlv hs
          obtain ⟨pre, hp⟩ := hs
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact hlv.1 hnsup'
          | cons b pre' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ih hlv.2 ⟨pre', hp.2⟩
      exact hgo (cs₂ nm) (hlive2 nm hnm2) hsuf
    obtain ⟨_, _, _, _, _, _, hfinAck2, _⟩ := hfin_c2
    have hc₂_mem : c₂ ∈ cs₂ nm := hsuf.subset List.mem_cons_self
    obtain ⟨net₁, -, -, htr1⟩ := hrec1.2.2.2.2.2.2.2.2 c₁ hc₁
    obtain ⟨net₂, -, -, htr2⟩ := hrec2.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have hv1 : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
    have hv2 : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
    rw [hc2_eq] at hv2 hfinAck2
    have hlen : c₁.proto.length = p₂.length := hrel.length
    -- Every event in `ext_p` came from `ext` (`Own` + `From t' ext`), hence has `t' ≤ ev.time`!
    have hext_p_ge : ∀ ev ∈ ext_p, t' ≤ ev.time := by
      intro ev hev
      have hev_ext := hext_sub ev hev
      obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev_ext
      have hex_x : ∃ x ∈ subLog nm (toHostLog ext), x.ev.time = some ev.time := by
        have hgo : ∀ (xs : List (Tagged Message)), ent ∈ entries (xs.map Tagged.ev) →
            ∃ x ∈ xs, x.ev.time = some ev.time := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons x rest ih =>
            intro h
            cases hx : x.ev with
            | entry e0 =>
              simp only [List.map_cons, hx, entries, List.mem_cons] at h
              rcases h with rfl | hr
              · refine ⟨x, List.mem_cons_self, ?_⟩
                rw [hx]
                cases ent with
                | user _ uc =>
                  cases uc <;> simp [Entry.event?] at hev_eq
                  subst hev_eq; rfl
                | _ =>
                  simp [Entry.event?] at hev_eq
                  all_goals subst hev_eq; rfl
              · obtain ⟨y, hy, hyt⟩ := ih hr
                exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
            | dropped t s err =>
              simp only [List.map_cons, hx, entries] at h
              obtain ⟨y, hy, hyt⟩ := ih h
              exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
            | reset t s err =>
              simp only [List.map_cons, hx, entries, List.mem_cons] at h
              rcases h with rfl | hr
              · simp [Entry.event?] at hev_eq
              · obtain ⟨y, hy, hyt⟩ := ih hr
                exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
        exact hgo _ hent
      obtain ⟨x, hx_sub, hxt⟩ := hex_x
      have hx_mem : HostEv.conn nm x ∈ toHostLog ext := by
        have hgo : ∀ (K : List (HostEv Message)), x ∈ subLog nm K → HostEv.conn nm x ∈ K := by
          intro K
          induction K with
          | nil => intro h; cases h
          | cons e rest ih =>
            intro h
            cases e with
            | conn m y =>
              by_cases hm : m = nm
              · subst hm
                simp only [subLog, ↓reduceIte, List.mem_cons] at h
                rcases h with rfl | hr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih hr)
              · simp only [subLog, hm, ↓reduceIte] at h
                exact List.mem_cons_of_mem _ (ih h)
            | _ => exact List.mem_cons_of_mem _ (ih h)
        exact hgo _ hx_sub
      -- Every `Own` event in `ext` producing `HostEv.conn nm x` has `ce.time = x.ev.time`!
      have hfind : ∀ (es : List (CallsEv Message)), HostEv.conn nm x ∈ toHostLog es →
          (∀ e ∈ es, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e) →
          (∀ e ∈ es, ∀ ta, e.time = some ta → t' ≤ ta) →
          t' ≤ ev.time := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons ce rest ih =>
          intro h ho hfr
          have hsp : toHostLog (ce :: rest) = toHostLog [ce] ++ toHostLog rest := by
            rw [← List.singleton_append, toHostLog_append]
          rw [hsp, List.mem_append] at h
          rcases h with h1 | h2
          · have hce_own := ho ce List.mem_cons_self
            have hce_fr := hfr ce List.mem_cons_self
            cases ce with
            | host he =>
              simp only [toHostLog, List.mem_singleton] at h1
              subst h1
              exact hce_fr ev.time (by simpa [CallsEv.time, HostEv.time] using hxt)
            | connRstOwe _ _ _ _ _ _ _ =>
              have hb := hce_own.1; simp [HostCalls.form, CallsEv.below] at hb
            | abortOwe _ _ _ _ _ =>
              have ha := hce_own.2; simp [HostCalls.form, CallsEv.above] at ha
            | unsentSeg _ _ _ _ _ =>
              have hb := hce_own.1; simp [HostCalls.form, CallsEv.below] at hb
            | queueReport nm' t_q r_q =>
              simp only [toHostLog, List.mem_singleton] at h1
              cases h1
              simp [Ev.time, Entry.time] at hxt
              rw [← hxt]
              exact hce_fr t_q rfl
            | negativeAdvice nm' pair' t_q =>
              simp only [toHostLog, List.mem_singleton] at h1
              cases h1
              simp [Ev.time, Entry.time] at hxt
              rw [← hxt]
              exact hce_fr t_q rfl
            | _ => simp [toHostLog] at h1
          · exact ih h2 (fun e he => ho e (List.mem_cons_of_mem _ he))
              (fun e he => hfr e (List.mem_cons_of_mem _ he))
      exact hfind ext hx_mem hown hfrom
    intro i r hi hneeds
    have hilt : i < c₁.proto.length := (List.getElem?_eq_some_iff.mp hi).1
    have hne := needsAck_and_acksRx_eq hv1 hv2 hrel hws hi
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hfalse := (hne.1 hi0).1
      rw [hfalse] at hneeds; cases hneeds
    obtain ⟨hi2, hneeds_eq, hacks_eq⟩ := hne.2 hipos
    have hneeds2 : needsAck c₂.agreed ((p₂ ++ ext_p).take i) r = true := by
      rw [← hneeds_eq]; exact hneeds
    rcases hfinAck2 i r hi2 hneeds2 with
      ⟨k, tx, hik, htk2, htime2, hacks2⟩ | ⟨k, e, hik, hek2, htime2, hend2⟩
    · by_cases hkl : k < c₁.proto.length
      · -- Already acked in `c₁.proto`!
        have htk1 : c₁.proto[k]? = some (.sent tx) := by
          rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega)] at htk2
          exact htk2
        have htime1 : tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r := by
          rcases htime2 with hlt | hdef2
          · exact Or.inl hlt
          · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
            rcases List.mem_append.mp hmem with hm1 | hm2
            · exact Or.inr ⟨t_def, hm1, h1, h2⟩
            · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
              -- If `t' ≤ t_def < r.t + ackDelayMs`, then `tx.t ≤ t' < r.t + ackDelayMs`!
              have htx_le : tx.t ≤ t' :=
                proto_event_time_le hR1 ht' hnm hc₁ (List.mem_of_getElem? htk1)
              exact Or.inl (by omega)
        exact Or.inl ⟨k, tx, hik, htk1, htime1, by rw [hacks_eq hneeds tx]; exact hacks2⟩
      · -- Acked in `ext_p`!
        have htk_ext : ext_p[k - p₂.length]? = some (.sent tx) := by
          rw [List.getElem?_append_right (by omega)] at htk2; exact htk2
        have htx_ge : t' ≤ tx.t := hext_p_ge (.sent tx) (List.mem_of_getElem? htk_ext)
        rcases htime2 with hlt | hdef2
        · exact Or.inr (Or.inl (by omega))
        · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
          rcases List.mem_append.mp hmem with hm1 | hm2
          · exact Or.inr (Or.inr ⟨t_def, hm1, h1, h2⟩)
          · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
            exact Or.inr (Or.inl (by omega))
    · -- Ended at index `k`: since `ended c₁.proto = false`, `k ≥ c₁.proto.length`!
      have hkl : ¬ k < c₁.proto.length := by
        intro hlt
        have htk_eq : (p₂ ++ ext_p).take (k + 1) = p₂.take (k + 1) :=
          List.take_append_of_le_length (by omega)
        rw [htk_eq] at hend2
        have hpr_k : ProtoRel (c₁.proto.take (k + 1)) (p₂.take (k + 1)) := hrel.take (k + 1)
        have hend1_k : ended (c₁.proto.take (k + 1)) = true := by
          rw [ended_protoRel hpr_k]; exact hend2
        by_cases hke : k + 1 = c₁.proto.length
        · rw [hke, List.take_length] at hend1_k
          rw [hne_end] at hend1_k; cases hend1_k
        · have hsp : c₁.proto = c₁.proto.take (k + 1) ++ c₁.proto.drop (k + 1) :=
            (List.take_append_drop _ _).symm
          have hdrop_ne : c₁.proto.drop (k + 1) ≠ [] := by
            intro h0; have := congrArg List.length h0; simp at this; omega
          rw [hsp] at hv1
          have hf := ended_prefix_false hv1 hdrop_ne
          rw [hend1_k] at hf; cases hf
      have hek_ext : ext_p[k - p₂.length]? = some e := by
        rw [List.getElem?_append_right (by omega)] at hek2; exact hek2
      have he_ge : t' ≤ e.time := hext_p_ge e (List.mem_of_getElem? hek_ext)
      rcases htime2 with hlt | hdef2
      · exact Or.inr (Or.inl (by omega))
      · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
        rcases List.mem_append.mp hmem with hm1 | hm2
        · exact Or.inr (Or.inr ⟨t_def, hm1, h1, h2⟩)
        · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
          exact Or.inr (Or.inl (by omega))

#print axioms recReads_proto_align
#print axioms activeOpen_pair
#print axioms recReads_live_last_proto
#print axioms recReads_live_last_owned
#print axioms recordAt_single_activeOpen
#print axioms recordAt_no_protocol_eq
#print axioms recReads_own_protocol_tag
#print axioms projected_tag_index_unique
#print axioms recReads_last_segment_pair
#print axioms recReads_live_owned_segment_pair
#print axioms needsAck_and_acksRx_eq
#print axioms ackDeadlinesOkCalls_of_recoverable
#print axioms unacked_needsAck_deadline_of_recoverable

end Uniq
end HostCalls
end TcpProtoSpec

