import TlsProtoSpec

/-! # The protocol's connection rules, one event at a time

`Tls.TraceOk` and `Tls.RuntimeTraceOk` quantify over pairs of positions in a
whole event sequence. A refinement proof follows an engine one step at a time,
so this file restates both relations as conditions on each new event given the
events before it, and proves that the conditions build the relations. Nothing
here depends on the engine; the conditions are exactly the relation's own
clauses with the later position fixed at the end. -/

namespace Tls

theorem getElem?_snoc {α : Type} {xs : List α} {x y : α} {j : Nat}
    (h : (xs ++ [x])[j]? = some y) :
    (j < xs.length ∧ xs[j]? = some y) ∨ (j = xs.length ∧ y = x) := by
  by_cases lt : j < xs.length
  · left
    rw [List.getElem?_append_left lt] at h
    exact ⟨lt, h⟩
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have : j - xs.length = 0 := by
      rcases Nat.lt_or_ge j (xs.length + 1) with small | big
      · omega
      · have : (([x] : List α))[j - xs.length]? = none := by
          rw [List.getElem?_eq_none_iff]; simp; omega
        rw [this] at h; cases h
    rw [this] at h
    simp at h
    exact ⟨by omega, h.symm⟩

theorem getElem?_snoc_left {α : Type} {xs : List α} {x : α} {i : Nat} (lt : i < xs.length) :
    (xs ++ [x])[i]? = xs[i]? := List.getElem?_append_left lt

theorem getElem?_snoc_last {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by simp

/-- What `TraceOk` asks of one more wire event `w` after the events `ws`. -/
def WireAllowed (earlyDataOffered : Bool) (maxEarlyData : Option UInt32)
    (ws : List Ev) (w : Ev) : Prop :=
  (∀ (i : Nat) (a : AlertMsg), ws[i]? = some (.sendAlert a) → Alert.IsError a.description →
    w = .closeWrite) ∧
  (∀ (i : Nat) (a : AlertMsg), ws[i]? = some (.recvAlert a) → Alert.IsError a.description →
    w = .closeWrite) ∧
  (∀ (i : Nat) (a : AlertMsg), ws[i]? = some (.sendAlert a) → a.description = Alert.closeNotify →
    ¬ w.IsSend) ∧
  (w = .closeWrite →
    (∃ i, i < ws.length ∧ ws[i]? = some .fatalError) ∨
    ∃ i a, i < ws.length ∧
      ((ws[i]? = some (.sendAlert a) ∧
        (a.description = Alert.closeNotify ∨ Alert.IsError a.description)) ∨
       (ws[i]? = some (.recvAlert a) ∧ Alert.IsError a.description))) ∧
  (∀ i : Nat, ws[i]? = some .fatalError →
    w = .closeWrite ∨ ∃ a, w = .sendAlert a ∧ Alert.IsError a.description) ∧
  (∀ receivedAt : Nat, w = .deliver receivedAt →
    receivedAt < ws.length ∧ ws[receivedAt]? = some .recvApplicationData ∧
    ∀ (i : Nat) (a : AlertMsg), ws[i]? = some (.recvAlert a) → Alert.IsClosure a.description →
      receivedAt < i) ∧
  (∀ a : AlertMsg, w = .sendAlert a → AlertSendOk a) ∧
  (∀ len : Nat, w = .sendApplicationData len →
    (∃ i, i < ws.length ∧ ws[i]? = some (.sendHandshake HsType.finished none)) ∨
    (earlyDataOffered = true ∧
      (∃ i, i < ws.length ∧ ws[i]? = some (.sendHandshake HsType.clientHello none)) ∧
      (∀ i, i < ws.length → ws[i]? ≠ some (.sendHandshake HsType.endOfEarlyData none)) ∧
      (∀ i, i < ws.length → ws[i]? ≠ some .recvRetry))) ∧
  (∀ m : UInt32, maxEarlyData = some m → earlyAppDataBytes (ws ++ [w]) ≤ m.toNat) ∧
  (∀ r : Option UInt8, w = .sendHandshake HsType.keyUpdate r →
    ∃ i, i < ws.length ∧ ws[i]? = some (.sendHandshake HsType.finished none)) ∧
  (∀ len : Nat, w = .sendApplicationData len → ∀ i : Nat,
    ws[i]? = some (.recvHandshake HsType.keyUpdate (some KeyUpdateRequest.updateRequested)) →
    ∃ k, i < k ∧ k < ws.length ∧
      ws[k]? = some (.sendHandshake HsType.keyUpdate (some KeyUpdateRequest.updateNotRequested))) ∧
  (∀ t r : UInt8, w = .sendHandshake t (some r) → t = HsType.keyUpdate ∧
    (r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested)) ∧
  (w ≠ .sendHandshake HsType.keyUpdate none)

theorem TraceOk.nil (e : Bool) (l : Option UInt32) : TraceOk e l [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [earlyAppDataBytes]

/-- `TraceOk` is built one event at a time. -/
theorem TraceOk.snoc {e : Bool} {l : Option UInt32} {ws : List Ev} {w : Ev}
    (ok : TraceOk e l ws) (allowed : WireAllowed e l ws w) : TraceOk e l (ws ++ [w]) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := ok
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := allowed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a lt hi err ev hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, rfl⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      exact c1 i j a lt hi err ev hj
    · rw [getElem?_snoc_left lt] at hi
      exact a1 i a hi err
  · intro i j a lt hi err ev hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, rfl⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      exact c2 i j a lt hi err ev hj
    · rw [getElem?_snoc_left lt] at hi
      exact a2 i a hi err
  · intro i j a lt hi close ev hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, rfl⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      exact c3 i j a lt hi close ev hj
    · rw [getElem?_snoc_left lt] at hi
      exact a3 i a hi close
  · intro j hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · rcases c4 j hj with ⟨i, lt, hi⟩ | ⟨i, a, lt, hi⟩
      · exact Or.inl ⟨i, lt, by rw [getElem?_snoc_left (by omega)]; exact hi⟩
      · exact Or.inr ⟨i, a, lt, by rw [getElem?_snoc_left (by omega)]; exact hi⟩
    · rcases a4 eq.symm with ⟨i, lt, hi⟩ | ⟨i, a, lt, hi⟩
      · exact Or.inl ⟨i, lt, by rw [getElem?_snoc_left lt]; exact hi⟩
      · exact Or.inr ⟨i, a, lt, by rw [getElem?_snoc_left lt]; exact hi⟩
  · intro i j lt hi ev hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, rfl⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      exact c5 i j lt hi ev hj
    · rw [getElem?_snoc_left lt] at hi
      exact a5 i hi
  · intro i j r a lt hi close hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      exact c6 i j r a lt hi close hj
    · rw [getElem?_snoc_left lt] at hi
      exact (a6 r eq.symm).2.2 i a hi close
  · intro j r hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · obtain ⟨lt, hr⟩ := c7 j r hj
      exact ⟨lt, by rw [getElem?_snoc_left (by omega)]; exact hr⟩
    · obtain ⟨lt, hr, _⟩ := a6 r eq.symm
      exact ⟨lt, by rw [getElem?_snoc_left lt]; exact hr⟩
  · intro i a hi
    rcases getElem?_snoc hi with ⟨il, hi⟩ | ⟨rfl, eq⟩
    · exact c8 i a hi
    · exact a7 a eq.symm
  · intro j len hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · rcases c9 j len hj with ⟨i, lt, hi⟩ | ⟨early, ⟨i, lt, hi⟩, noEnd, noRetry⟩
      · exact Or.inl ⟨i, lt, by rw [getElem?_snoc_left (by omega)]; exact hi⟩
      · refine Or.inr ⟨early, ⟨i, lt, by rw [getElem?_snoc_left (by omega)]; exact hi⟩, ?_, ?_⟩
        · intro i' lt'
          rw [getElem?_snoc_left (by omega)]
          exact noEnd i' lt'
        · intro i' lt'
          rw [getElem?_snoc_left (by omega)]
          exact noRetry i' lt'
    · rcases a8 len eq.symm with ⟨i, lt, hi⟩ | ⟨early, ⟨i, lt, hi⟩, noEnd, noRetry⟩
      · exact Or.inl ⟨i, lt, by rw [getElem?_snoc_left lt]; exact hi⟩
      · refine Or.inr ⟨early, ⟨i, lt, by rw [getElem?_snoc_left lt]; exact hi⟩, ?_, ?_⟩
        · intro i' lt'
          rw [getElem?_snoc_left lt']
          exact noEnd i' lt'
        · intro i' lt'
          rw [getElem?_snoc_left lt']
          exact noRetry i' lt'
  · exact a9
  · intro j r hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · obtain ⟨i, lt, hi⟩ := c11 j r hj
      exact ⟨i, lt, by rw [getElem?_snoc_left (by omega)]; exact hi⟩
    · obtain ⟨i, lt, hi⟩ := a10 r eq.symm
      exact ⟨i, lt, by rw [getElem?_snoc_left lt]; exact hi⟩
  · intro i j lt hi len hj
    rcases getElem?_snoc hj with ⟨jl, hj⟩ | ⟨rfl, eq⟩
    · rw [getElem?_snoc_left (by omega)] at hi
      obtain ⟨k, ik, kj, hk⟩ := c12 i j lt hi len hj
      exact ⟨k, ik, kj, by rw [getElem?_snoc_left (by omega)]; exact hk⟩
    · rw [getElem?_snoc_left lt] at hi
      obtain ⟨k, ik, kl, hk⟩ := a11 len eq.symm i hi
      exact ⟨k, ik, kl, by rw [getElem?_snoc_left kl]; exact hk⟩
  · intro i t r hi
    rcases getElem?_snoc hi with ⟨il, hi⟩ | ⟨rfl, eq⟩
    · exact c13 i t r hi
    · exact a12 t r eq.symm
  · intro i hi
    rcases getElem?_snoc hi with ⟨il, hi⟩ | ⟨rfl, eq⟩
    · exact c14 i hi
    · exact a13 eq.symm

/-- The per-event part of `RuntimeTraceOk`, for the event `step` at position
`i` of `tr`. -/
def RuntimeLocal (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) (i : Nat) (step : RuntimeStep) : Prop :=
  let history := runtimeHistory (tr.take i)
  ((∃ prior ∈ tr.take (i + 1), prior.event.Fails) →
    step.retainedConnectionSecrets = []) ∧
  (step.event = .usePeerSupportedGroups → MainComplete history) ∧
  (∀ receivedAt, step.event = .deliverApplicationData receivedAt →
    receivedAt < i ∧
    (∃ prior, tr[receivedAt]? = some prior ∧ prior.event = .receiveApplicationData) ∧
    (MainComplete history ∨ (fromServer = true ∧ HistoryEarlyAccepted history))) ∧
  (∀ prior ∈ tr.take i, ∀ a, prior.event = .receiveAlert a → Alert.IsClosure a.description →
    ∀ e, step.event = .handshake e → e.fromServer = fromServer) ∧
  (step.event = .automaticallyResendEarlyData →
    fromServer = false ∧ MainComplete history ∧
    ∃ ch p suite alpn limit es,
      (historyClientHellos history).head? = some ch ∧
      client.pskOrigins.head? = some p ∧
      ClientEarlyDataOk client ch p.identity suite alpn limit ∧
      ⟨true, .encryptedExtensions es⟩ ∈ history ∧ NegotiatedAlpn es alpn) ∧
  (∀ reported, step.event = .reportServerName reported →
    (∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry ∧ HasExt sh.exts ExtType.preSharedKey) →
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧ ch.ServerName reported) ∧
  (step.event = .indicateEndOfData → transportContinues = true →
    ∃ prior ∈ tr.take i, ∃ a, prior.event = .receiveAlert a ∧ a.description = Alert.closeNotify) ∧
  (∀ ticket age, step.event = .cacheTicket ticket age →
    age ≤ 604800 * 1000) ∧
  (step.event = .handshake ⟨false, .endOfEarlyData⟩ →
    ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
  (fromServer = true → step.event = .handshake ⟨false, .endOfEarlyData⟩ →
    ∃ v, ⟨true, .finished v⟩ ∈ history) ∧
  (∀ ticket, step.event = .handshake ⟨true, .newSessionTicket ticket⟩ →
    (∃ v, ⟨true, .finished v⟩ ∈ history) ∧
    (MainComplete history ∨ historyRequests history = []))

/-- The second part of `RuntimeTraceOk`: the offered early data and its
limit, and the wire rules. -/
def RuntimeWire (fromServer : Bool) (client : ClientPolicy) (tr : List RuntimeStep) : Prop :=
  ∃ early limit,
    (early = true ↔ fromServer = false ∧
      ∃ ch, (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
        HasExt ch.exts ExtType.earlyData) ∧
    (early = false → limit = none) ∧
    (early = true → ∃ ch identity suite alpn,
      (historyClientHellos (runtimeHistory tr)).head? = some ch ∧
      ClientEarlyDataOk client ch identity suite alpn limit) ∧
    TraceOk early limit (runtimeWireEvents fromServer tr)

theorem runtimeTraceOk_iff (fromServer transportContinues : Bool) (client : ClientPolicy)
    (tr : List RuntimeStep) :
    RuntimeTraceOk fromServer transportContinues client tr ↔
      (∀ i step, tr[i]? = some step → RuntimeLocal fromServer transportContinues client tr i step) ∧
      RuntimeWire fromServer client tr := Iff.rfl

/-- `RuntimeLocal` reads only the events up to its own. -/
theorem RuntimeLocal.snoc {fromServer transportContinues : Bool} {client : ClientPolicy}
    {tr : List RuntimeStep} {x : RuntimeStep} {i : Nat} {step : RuntimeStep}
    (lt : i < tr.length) (local_ : RuntimeLocal fromServer transportContinues client tr i step) :
    RuntimeLocal fromServer transportContinues client (tr ++ [x]) i step := by
  have take_i : (tr ++ [x]).take i = tr.take i := List.take_append_of_le_length (by omega)
  have take_i1 : (tr ++ [x]).take (i + 1) = tr.take (i + 1) :=
    List.take_append_of_le_length (by omega)
  unfold RuntimeLocal at *
  rw [take_i, take_i1]
  obtain ⟨l1, l2, l3, rest⟩ := local_
  refine ⟨l1, l2, ?_, rest⟩
  intro receivedAt event
  obtain ⟨before, ⟨prior, hp, ev⟩, complete⟩ := l3 receivedAt event
  exact ⟨before, ⟨prior, by rw [getElem?_snoc_left (by omega)]; exact hp, ev⟩, complete⟩

/-- The first part of `RuntimeTraceOk` is built one event at a time. -/
theorem runtimeLocal_snoc {fromServer transportContinues : Bool} {client : ClientPolicy}
    {tr : List RuntimeStep} {x : RuntimeStep}
    (old : ∀ i step, tr[i]? = some step → RuntimeLocal fromServer transportContinues client tr i step)
    (new : RuntimeLocal fromServer transportContinues client (tr ++ [x]) tr.length x) :
    ∀ i step, (tr ++ [x])[i]? = some step →
      RuntimeLocal fromServer transportContinues client (tr ++ [x]) i step := by
  intro i step hi
  rcases getElem?_snoc hi with ⟨lt, hi⟩ | ⟨rfl, rfl⟩
  · exact (old i step hi).snoc lt
  · exact new

/-- Appending an event appends its wire projection, provided every delivery
already in the trace names an earlier position. -/
theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: rest, same => by
    have head := same a List.mem_cons_self
    have tail := filterMap_congr_mem (l := rest) fun b member => same b (List.mem_cons_of_mem _ member)
    simp only [List.filterMap_cons, head, tail]

/-- The wire projection of one event, in the context of the trace `tr` that
ends with it. -/
def wireOf (fromServer : Bool) (tr : List RuntimeStep) (x : RuntimeStep) : Option Ev :=
  match x.event with
  | .deliverApplicationData receivedAt =>
    some (.deliver ((tr.take receivedAt).filterMap
      fun prior => prior.event.wireEvent fromServer).length)
  | e => e.wireEvent fromServer

/-- Appending an event appends its wire projection, provided every delivery
already in the trace names an earlier position. -/
theorem runtimeWireEvents_snoc (fromServer : Bool) {tr : List RuntimeStep} (x : RuntimeStep)
    (ordered : ∀ (i : Nat) (step : RuntimeStep) (r : Nat), tr[i]? = some step →
      step.event = RuntimeEvent.deliverApplicationData r → r ≤ i) :
    runtimeWireEvents fromServer (tr ++ [x]) =
      runtimeWireEvents fromServer tr ++ (wireOf fromServer (tr ++ [x]) x).toList := by
  unfold runtimeWireEvents
  rw [List.filterMap_append]
  congr 1
  · apply filterMap_congr_mem
    intro step member
    obtain ⟨i, hi⟩ := List.getElem?_of_mem member
    have lt : i < tr.length := (List.getElem?_eq_some_iff.mp hi).1
    split
    · rename_i r ev
      have le := ordered i step r hi ev
      rw [List.take_append_of_le_length (by omega)]
    · rfl

/-! ## Facts that survive appending events -/

/-- The first ClientHello of a trace. -/
def headHello (tr : List RuntimeStep) : Option ClientHello :=
  (historyClientHellos (runtimeHistory tr)).head?

/-- Once the first ClientHello is in the trace, the early-data flag and limit
are those `RuntimeTraceOk` reads from it; before that, any value. -/
def Compat (early : Bool) (limit : Option UInt32) (fixed : ClientHello → Bool × Option UInt32)
    (tr : List RuntimeStep) : Prop :=
  ∀ ch, headHello tr = some ch → (early, limit) = fixed ch

/-- Everything `RuntimeTraceOk` asks that is known before the trace ends:
each event's own clause, for every value of the two parameters that only
an API event never emitted here reads, and the wire rules for every
early-data flag and limit compatible with the trace. -/
structure TraceFacts (fromServer : Bool) (fixed : ClientHello → Bool × Option UInt32)
    (tr : List RuntimeStep) : Prop where
  local_ : ∀ tc client i step, tr[i]? = some step → RuntimeLocal fromServer tc client tr i step
  ordered : ∀ (i : Nat) (step : RuntimeStep) (r : Nat), tr[i]? = some step →
    step.event = RuntimeEvent.deliverApplicationData r → r ≤ i
  wire : ∀ early limit, Compat early limit fixed tr →
    TraceOk early limit (runtimeWireEvents fromServer tr)

theorem runtimeHistory_snoc (tr : List RuntimeStep) (x : RuntimeStep) :
    runtimeHistory (tr ++ [x]) = runtimeHistory tr ++
      (match x.event with | .handshake m => [m] | _ => []) := by
  unfold runtimeHistory
  rw [List.filterMap_append]
  obtain ⟨ev, secrets⟩ := x
  cases ev <;> rfl

theorem headHello_snoc {tr : List RuntimeStep} {x : RuntimeStep} {ch : ClientHello}
    (head : headHello tr = some ch) : headHello (tr ++ [x]) = some ch := by
  unfold headHello at *
  rw [runtimeHistory_snoc]
  unfold historyClientHellos at *
  rw [List.filterMap_append, List.head?_append, head]
  rfl

theorem Compat.of_snoc {early : Bool} {limit : Option UInt32}
    {fixed : ClientHello → Bool × Option UInt32} {tr : List RuntimeStep} {x : RuntimeStep}
    (compat : Compat early limit fixed (tr ++ [x])) : Compat early limit fixed tr :=
  fun ch head => compat ch (headHello_snoc head)

theorem TraceFacts.nil (fromServer : Bool) (fixed : ClientHello → Bool × Option UInt32) :
    TraceFacts fromServer fixed [] :=
  ⟨fun _ _ i _ h => by simp at h, fun i _ _ h => by simp at h,
    fun e l _ => by simpa [runtimeWireEvents] using TraceOk.nil e l⟩

/-- One more event keeps the facts, given its own clause and its wire rule. -/
theorem TraceFacts.snoc {fromServer : Bool} {fixed : ClientHello → Bool × Option UInt32}
    {tr : List RuntimeStep} {x : RuntimeStep} (facts : TraceFacts fromServer fixed tr)
    (local_ : ∀ tc client, RuntimeLocal fromServer tc client (tr ++ [x]) tr.length x)
    (ordered : ∀ r, x.event = RuntimeEvent.deliverApplicationData r → r ≤ tr.length)
    (wire : ∀ early limit, Compat early limit fixed (tr ++ [x]) →
      ∀ ev, wireOf fromServer (tr ++ [x]) x = some ev →
        WireAllowed early limit (runtimeWireEvents fromServer tr) ev) :
    TraceFacts fromServer fixed (tr ++ [x]) := by
  refine ⟨fun tc client => runtimeLocal_snoc (facts.local_ tc client) (local_ tc client), ?_, ?_⟩
  · intro i step r hi ev
    rcases getElem?_snoc hi with ⟨lt, hi⟩ | ⟨rfl, rfl⟩
    · exact facts.ordered i step r hi ev
    · exact ordered r ev
  intro early limit compat
  rw [runtimeWireEvents_snoc fromServer x facts.ordered]
  have old := facts.wire early limit compat.of_snoc
  cases h : wireOf fromServer (tr ++ [x]) x with
  | none => simpa using old
  | some ev => simpa using old.snoc (wire early limit compat ev h)

end Tls
