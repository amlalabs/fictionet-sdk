import TcpProtoSpec.Endpoint.Mandatory

/-! # A report stays sound when its log grows

`append` is the step for every proof that appends entries to a log: a report already in the
log keeps what `ReportSoundOk` asks of it. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerReportSound

variable {Message : Type} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}

private theorem takeWhile_length_le {α : Type} (p : α → Bool) (xs more : List α) :
    (xs.takeWhile p).length ≤ ((xs ++ more).takeWhile p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split <;> simp [ih]

private theorem reactionEnd_le (more : List (Entry Message)) {j : Nat} (inside : j < tr.length) :
    reactionEnd tr j ≤ reactionEnd (tr ++ more) j := by
  unfold reactionEnd
  rw [List.drop_append_of_le_length (by omega)]
  exact Nat.add_le_add_left (takeWhile_length_le ..) _

/-- What `ReportSoundOk` asks of the report `r` at `i` (`reportSoundOk_iff`). -/
def SoundAt (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (i t : Nat) (r : Report) :
    Prop :=
  match r with
  | .closedNormally =>
    (∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
      (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff)) ∨
    (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
      timeWait a (proj (tr.take j)) = true)
  | .aborted =>
    (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
      timeWait a (proj (tr.take j)) = false) ∨
    (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
    (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
    (∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .abort)) ∨
    (∃ j trc, inResponse tr j i = true ∧ tr[j]? = some (.reclaimed trc))
  | .refused =>
    ∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
      phase a (proj (tr.take j)) = .synReceived
  | .closing =>
    ∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .close) ∧
      (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
      0 < queued a (tr.take j)
  | .urgent n =>
    ∃ j x m, j < i ∧ i < reactionEnd tr j ∧ tr[j]? = some (.received x m) ∧
      x.d.action = .process ∧
      let p := proj (tr.take j)
      phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
      let consumed := (receivedStream (tr.take j)).length
      ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a p with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed
  | .icmp ipv6 typ code =>
    ∃ j ti e, inResponse tr j i = true ∧ tr[j]? = some (.icmp ti e) ∧
      e.ipv6 = ipv6 ∧ e.type = typ ∧ e.code = code ∧
      e.sourceQuench = false ∧ e.seqInFlight a (proj (tr.take j)) = true
  | .excessiveRetransmission =>
    (∃ y, (outstanding (sndState a (proj (tr.take i))) y = true ∨
          earliestRtoPosition a (tr.take i) = some y) ∧
      reached a (tr.take i) y t (thresholds cfg a (tr.take i) y).1 = true ∧
      probesAnswered a (proj (tr.take i)) = false) ∨
    (windowWaits a (tr.take i) = true ∧ windowProbesAnswered a (tr.take i) = false ∧
      windowProbesReached a (tr.take i) t (windowThresholds cfg (tr.take i)).1 = true)
  | .userTimeout =>
    (∃ j te, inResponse tr j i = true ∧
      (tr[j]? = some (.timerExpired te) ∨ tr[j]? = some (.probeExpired te)) ∧
      userTimeoutExpiredAt a (tr.take j) te = true) ∨
    (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
      userTimeoutExpiredAt a (tr.take j) tc = true)
  | .abandoned n =>
    (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧
      x.d.action = .toListen ∧
      0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n) ∨
    (∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
      (c = .hardIcmp true ∨ c = .toListenTimeout) ∧
      0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n)

theorem reportSoundOk_iff :
    ReportSoundOk cfg a tr ↔
      ∀ i t r, tr[i]? = some (.report t r) → SoundAt cfg a tr i t r :=
  Iff.rfl

theorem append {more : List (Entry Message)} {i t : Nat} {r : Report} (sound : SoundAt cfg a tr i t r)
    (at_ : tr[i]? = some (.report t r)) : SoundAt cfg a (tr ++ more) i t r := by
  have inside : i < tr.length := (List.getElem?_eq_some_iff.mp at_).1
  have response (j : Nat) : inResponse (tr ++ more) j i = inResponse tr j i :=
    inResponse_append tr more j i (Nat.le_of_lt inside)
  have before {j : Nat} (h : inResponse tr j i = true) : j < i := lt_of_inResponse h
  have entry {j : Nat} (h : j < i) : (tr ++ more)[j]? = tr[j]? :=
    List.getElem?_append_left (by omega)
  have start {j : Nat} (h : j ≤ i) : (tr ++ more).take j = tr.take j :=
    List.take_append_of_le_length (by omega)
  have reaction {j : Nat} (h : j < i) := reactionEnd_le more (tr := tr) (j := j) (by omega)
  cases r <;> simp only [SoundAt, response, start (Nat.le_refl i)] at sound ⊢
  case excessiveRetransmission => exact sound
  all_goals grind

end TcpLayerReportSound
