import TcpProtoSpec.ResetProgress

/-!
# Every reply the RFC owes is sent, in an endless run

RFC 9293 §3.10.7 forms replies as it processes arriving segments ("form a
SYN,ACK segment ... and send it", "an acknowledgment should be sent in
reply", "send a reset"). `owedReplies` keeps them in order, `SendRules`
makes every segment sent while one is owed that reply (or this side's own
reset of §3.10.5, after which the connection must be deleted), and
`RepliesSent` says that while one is owed, a segment is sent.

* **Endless runs** (`never_ended`, `no_pendingAbort`, `no_awaiting`): in a
  run whose every prefix is a correct log, the connection never ends, so no
  own reset and no closing reset ever goes out.
* **Liveness** (`owed_answered`): in such a run with `RepliesSent` and a
  clock that grows without bound, every reply owed after any prefix is sent
  later as a segment of exactly that reply's form (`ReplyOk`); an owed ACK
  may instead be answered by an ACK sent for an earlier owed ACK, since one
  ACK answers them all (MUST-58, MUST-59, `owedStep`).
  `arrival_answered` is the same for the arrival that owes the reply.
* **The do-nothing listener** (`silentListener`): it takes a <SYN> in
  LISTEN and then never sends. Every prefix of its run is a correct log
  (`silentListener_valid`), so before `RepliesSent` the spec let an endless
  run owe the <SYN,ACK> for ever; `RepliesSent` rejects it
  (`silentListener_not_repliesSent`).
* **A run that sends its replies** (`idleRun_repliesSent`): the connection
  of `Satisfiable.conn`, up to FIN-WAIT-2, meets `RepliesSent`, with the ACK completing the
  open owed and sent.
-/

namespace TcpProtoSpec.Replies

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress

/-- The first `n` entries of a run. -/
abbrev pre (r : Nat → Event) (n : Nat) : List Event := (List.range n).map r

theorem pre_succ (r : Nat → Event) (n : Nat) : pre r (n + 1) = pre r n ++ [r n] := by
  simp [pre, List.range_succ]

theorem pre_take (r : Nat → Event) {m n : Nat} (h : m ≤ n) : (pre r n).take m = pre r m := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem pre_get (r : Nat → Event) {m n : Nat} (h : m < n) : (pre r n)[m]? = some (r m) := by
  simp [pre, h]

/-! ## Endless runs -/

section Run

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
include hv

/-- Each entry of the run is correct after the entries before it. -/
theorem eventOk_at (n : Nat) : EventOk net (cfgOf secret) a (pre r n, r n) := by
  have h := (hv (n + 1)).2.2.2.2.2.2.2.2.2.2.2
  apply h
  rw [pre_succ, withPrefix_append]
  simp

/-- The connection never ends: an entry follows every prefix. -/
theorem never_ended (n : Nat) : ended (pre r n) = false := (eventOk_at hv n).2.1

/-- No reset of this side's own goes out: the deletion that must follow it
would end the connection. -/
theorem no_pendingAbort (n : Nat) : pendingAbort a (pre r n) = false := by
  cases h : pendingAbort a (pre r n) with
  | false => rfl
  | true =>
    obtain ⟨t, ht⟩ := (eventOk_at hv n).2.2.2.1 h
    change r n = _ at ht
    have he := never_ended hv (n + 1)
    rw [pre_succ, ended_append, ht] at he
    simp at he

/-- No closing reset is owed: sending it would end the connection. -/
theorem no_awaiting (n : Nat) : awaitingRstClose (pre r n) = false := by
  cases h : awaitingRstClose (pre r n) with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := (eventOk_at hv n).2.2.1 h
    change r n = _ at hx
    have he := never_ended hv (n + 1)
    rw [pre_succ, ended_append, hx] at he
    simp [h] at he

/-- No arrival is taken with `rstClose`. -/
theorem not_rstClose (n : Nat) (x : Rx) (hx : r n = .received x) : x.d.action ≠ .rstClose := by
  intro hact
  have h := no_awaiting hv (n + 1)
  rw [pre_succ, hx] at h
  unfold awaitingRstClose at h
  rw [lastRxTx_append] at h
  simp [hact] at h

/-- No arrival ends the connection with `reset`, `toListen`, or `reopen`. -/
theorem not_ending_action (n : Nat) (x : Rx) (hx : r n = .received x) :
    (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = false := by
  have he := never_ended hv (n + 1)
  rw [pre_succ, ended_append, hx] at he
  cases hact : x.d.action <;> simp [hact] at he ⊢

/-- Until a segment is sent, the replies owed only grow at the end. -/
theorem owed_grow (n : Nat) : ∀ d, (∀ j, n ≤ j → j < n + d → ∀ x, r j ≠ .sent x) →
    ∃ extra, owedReplies a (pre r (n + d)) = owedReplies a (pre r n) ++ extra := by
  intro d
  induction d with
  | zero => intro _; exact ⟨[], by simp⟩
  | succ d ih =>
    intro hns
    obtain ⟨extra, he⟩ := ih (fun j h1 h2 x => hns j h1 (by omega) x)
    rw [show n + (d + 1) = (n + d) + 1 by omega, pre_succ, owedReplies_append, he]
    cases hr : r (n + d) with
    | sent x => exact absurd hr (hns (n + d) (by omega) (by omega) x)
    | received x =>
      simp only [owedStep, not_ending_action hv (n + d) x hr, Bool.false_eq_true, ↓reduceIte]
      cases hd : demandedReply a (pre r (n + d)) x with
      | none => exact ⟨extra, rfl⟩
      | some q =>
        have hne := not_rstClose hv (n + d) x hr
        simp only [beq_iff_eq, hne, ↓reduceIte]
        exact ⟨extra ++ [q], by simp⟩
    | closed t c =>
      have h := never_ended hv (n + d + 1)
      rw [pre_succ, ended_append, hr] at h
      simp at h
    | cwndReduced t => exact ⟨extra, rfl⟩
    | pathMtuReduced t m => exact ⟨extra, rfl⟩
    | pathMtuConfirmed t m => exact ⟨extra, rfl⟩
    | pathProbeRequested t y m => exact ⟨extra, rfl⟩
    | closeRequested t => exact ⟨extra, rfl⟩

/-- A segment sent while a reply is owed is that reply: `SendRules` allows
otherwise only this side's own reset, which no endless run sends. -/
theorem sent_is_reply (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) : ReplyOk a (pre r k) x.seg q := by
  have hev := eventOk_at hv k
  rw [hx] at hev
  have hsend := hev.2.2.2.2.2.2.2.1
  unfold SendRules at hsend
  have h3 := hsend.2.2.1
  rw [ho] at h3
  rcases h3 with h | ⟨hrst, -⟩
  · exact h
  · have hp := no_pendingAbort hv (k + 1)
    rw [pre_succ, hx] at hp
    unfold pendingAbort at hp
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, ho, hrst, Bool.true_and, Bool.not_eq_false'] at hp
    cases q with
    | rst o => simpa [ReplyOk] using hp
    | ack _ => simp at hp
    | ackData => simp at hp
    | synAck => simp at hp

omit hv in
/-- What a segment sent does to the replies owed: the oldest is answered;
an ACK answers every owed ACK (`owedStep`). -/
theorem owed_after_send (k : Nat) (x : Tx) (hx : r k = .sent x) (q : Reply) (rest : List Reply)
    (ho : owedReplies a (pre r k) = q :: rest) :
    owedReplies a (pre r (k + 1)) = if q.isAck then rest.filter (fun q => !q.isAck) else rest := by
  rw [pre_succ, owedReplies_append, ho, hx]
  rfl

variable (htime : ∀ t, ∃ n, t ≤ (r n).time) (hrep : RepliesSent a r)
include htime hrep

/-- While a reply is owed, a segment is sent later, and the first one is
reached with the replies owed only grown. -/
theorem first_send (n : Nat) (hne : owedReplies a (pre r n) ≠ []) :
    ∃ k x extra, n ≤ k ∧ r k = .sent x ∧
      owedReplies a (pre r k) = owedReplies a (pre r n) ++ extra := by
  have hex : ∃ d, ∃ x, r (n + d) = .sent x := by
    rcases hrep htime n hne with ⟨k, x, hk, hx⟩ | ⟨k, _, he⟩
    · exact ⟨k - n, x, by rw [show n + (k - n) = k by omega]; exact hx⟩
    · rw [never_ended hv k] at he; cases he
  classical
  let d := Nat.find hex
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ j, n ≤ j → j < n + d → ∀ y, r j ≠ .sent y := by
    intro j h1 h2 y hy
    exact Nat.find_min hex (show j - n < d by omega) ⟨y, by rw [show n + (j - n) = j by omega]; exact hy⟩
  obtain ⟨extra, he⟩ := owed_grow hv n d hmin
  exact ⟨n + d, x, extra, by omega, hx, he⟩

/-- **Liveness of the replies.** In an endless run whose every prefix is a
correct log, whose clock grows without bound and which meets `RepliesSent`,
every reply owed after a prefix is sent later as a segment of that reply's
form (`ReplyOk`), or, for an owed ACK, an ACK sent for an earlier owed ACK
answers it too (MUST-58, MUST-59). -/
theorem owed_answered : ∀ (L : Nat) (n : Nat) (l : List Reply) (q : Reply) (rest : List Reply),
    l.length ≤ L → owedReplies a (pre r n) = l ++ q :: rest →
    (∃ k x, n ≤ k ∧ r k = .sent x ∧ ReplyOk a (pre r k) x.seg q) ∨
    (q.isAck = true ∧ ∃ k x q', n ≤ k ∧ r k = .sent x ∧ q'.isAck = true ∧ ReplyOk a (pre r k) x.seg q') := by
  intro L
  induction L with
  | zero =>
    intro n l q rest hl ho
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨k, x, extra, hk, hx, he⟩ := first_send hv htime hrep n (by rw [ho]; simp)
    rw [ho] at he
    exact .inl ⟨k, x, hk, hx, sent_is_reply hv k x hx q (rest ++ extra) (by rw [he]; simp)⟩
  | succ L ih =>
    intro n l q rest hl ho
    cases l with
    | nil => exact ih n [] q rest (by simp) ho
    | cons h l =>
      obtain ⟨k, x, extra, hk, hx, he⟩ := first_send hv htime hrep n (by rw [ho]; simp)
      rw [ho] at he
      have hk' : owedReplies a (pre r k) = h :: (l ++ q :: (rest ++ extra)) := by rw [he]; simp
      have hreply := sent_is_reply hv k x hx h _ hk'
      have hafter := owed_after_send (a := a) (r := r) k x hx h _ hk'
      have hl' : l.length ≤ L := by simp at hl; omega
      cases hh : h.isAck with
      | false =>
        rw [hh] at hafter
        simp only [Bool.false_eq_true, ↓reduceIte] at hafter
        rcases ih (k + 1) l q (rest ++ extra) hl' hafter with ⟨k', x', hk', hx', hr'⟩ | ⟨hq, k', x', q', hk', hx', hq', hr'⟩
        · exact .inl ⟨k', x', by omega, hx', hr'⟩
        · exact .inr ⟨hq, k', x', q', by omega, hx', hq', hr'⟩
      | true =>
        rw [hh] at hafter
        simp only [↓reduceIte] at hafter
        cases hqa : q.isAck with
        | true => exact .inr ⟨rfl, k, x, h, hk, hx, hh, hreply⟩
        | false =>
          rw [List.filter_append, List.filter_cons, hqa] at hafter
          simp only [Bool.not_false, ↓reduceIte] at hafter
          have hl'' : (l.filter fun q => !q.isAck).length ≤ L :=
            Nat.le_trans (List.length_filter_le _ _) hl'
          rcases ih (k + 1) _ q _ hl'' hafter with ⟨k', x', hk', hx', hr'⟩ | ⟨hq, _⟩
          · exact .inl ⟨k', x', by omega, hx', hr'⟩
          · rw [hqa] at hq; cases hq

/-- **Every arrival that owes a reply is answered.** In such a run, an
arrival whose processing forms a reply (`demandedReply`, RFC 9293
§3.10.7.2–§3.10.7.4) is answered by a later segment of that reply's form,
or, for an ACK, by an ACK sent for an earlier owed ACK. -/
theorem arrival_answered (i : Nat) (x : Rx) (hi : r i = .received x) (q : Reply)
    (hq : demandedReply a (pre r i) x = some q) :
    (∃ k y, i < k ∧ r k = .sent y ∧ ReplyOk a (pre r k) y.seg q) ∨
    (q.isAck = true ∧ ∃ k y q', i < k ∧ r k = .sent y ∧ q'.isAck = true ∧ ReplyOk a (pre r k) y.seg q') := by
  have ho : owedReplies a (pre r (i + 1)) = owedReplies a (pre r i) ++ q :: [] := by
    rw [pre_succ, owedReplies_append, hi]
    simp only [owedStep, not_ending_action hv i x hi, Bool.false_eq_true, ↓reduceIte, hq,
      beq_iff_eq, not_rstClose hv i x hi]
  rcases owed_answered hv htime hrep _ (i + 1) _ q [] (Nat.le_refl _) ho with
    ⟨k, y, hk, hy, hr⟩ | ⟨hqa, k, y, q', hk, hy, hq', hr⟩
  · exact .inl ⟨k, y, by omega, hy, hr⟩
  · exact .inr ⟨hqa, k, y, q', by omega, hy, hq', hr⟩

end Run

/-! ## The do-nothing listener -/

open TcpProtoSpec.Satisfiable

/-- A listener takes the peer's <SYN> (`Satisfiable.listenSyn`, at 5 ms) and
then never sends: congestion window reductions every second for ever. -/
def silentListener (n : Nat) : Event :=
  if n = 0 then .received listenSyn else .cwndReduced (1000 * n)

theorem silentListener_pre (d : Nat) :
    pre silentListener (d + 1) = .received listenSyn :: (List.range d).map (fun j => .cwndReduced (1000 * (j + 1))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pre_succ, ih, List.range_succ, List.map_append]
    simp [silentListener]

theorem silentListener_quiet (d : Nat) :
    ended (pre silentListener (d + 1)) = false ∧ awaitingRstClose (pre silentListener (d + 1)) = false ∧
    pendingAbort listenAgreed (pre silentListener (d + 1)) = false ∧
    owedReplies listenAgreed (pre silentListener (d + 1)) = [.synAck] ∧
    lastAck listenAgreed (pre silentListener (d + 1)) = false ∧
    timeWait listenAgreed (pre silentListener (d + 1)) = false := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    obtain ⟨he, ha, hp, ho, hl, ht⟩ := ih
    rw [pre_succ]
    have hs : silentListener (d + 1) = .cwndReduced (1000 * (d + 1)) := by simp [silentListener]
    rw [hs]
    have hq : Quiet (.cwndReduced (1000 * (d + 1))) := ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, by rw [lastAck_quiet hq]; exact hl, by rw [timeWait_quiet hq]; exact ht⟩
    · rw [ended_append, he]; rfl
    · unfold awaitingRstClose at ha ⊢
      rw [lastRxTx_append]
      exact ha
    · simp [pendingAbort]
    · rw [owedReplies_append, ho]; rfl

/-- Every prefix of the silent listener's run is a correct log. -/
theorem silentListener_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 listenAgreed (pre silentListener n) := by
  cases n with
  | zero =>
    have := validTrace_take (tr := [.received listenSyn]) 0 listen_valid
    simpa [pre] using this
  | succ d =>
    induction d with
    | zero => exact listen_valid
    | succ d ih =>
      rw [pre_succ]
      have hs : silentListener (d + 1) = .cwndReduced (1000 * (d + 1)) := by simp [silentListener]
      rw [hs]
      have hq : Quiet (.cwndReduced (1000 * (d + 1))) := ⟨rfl, rfl⟩
      obtain ⟨hend, hrst, habort, _, hlast, htw⟩ := silentListener_quiet d
      refine validTrace_quiet hq ih ?_ ?_ ?_
      · intro x hx
        rw [silentListener_pre] at hx
        cases d with
        | zero =>
          simp at hx
          subst hx
          simp [Event.time, listenSyn, Satisfiable.rx]
        | succ d =>
          rw [List.getLast?_cons, List.range_succ, List.map_append] at hx
          simp at hx
          subst hx
          simp [Event.time]
      · intro i y hi hn _
        rw [silentListener_pre] at hi
        cases i with
        | zero =>
          simp at hi
          subst hi
          rw [List.take_zero] at hn
          exact absurd hn (by decide +kernel)
        | succ i =>
          simp at hi
      · refine ⟨(agreedOk_quiet hq _ _ _ listenAgreed).2 (agreedOk_of_valid ih), hend, ?_, ?_, ?_, ?_,
          trivial⟩
        · intro h'; rw [hrst] at h'; cases h'
        · intro h'; rw [habort] at h'; cases h'
        · intro h'; rw [hlast] at h'; cases h'
        · intro h'; rw [htw] at h'; cases h'

theorem silentListener_time (t : Nat) : ∃ n, t ≤ (silentListener n).time :=
  ⟨t + 1, by simp [silentListener, Event.time]; omega⟩

/-- **The do-nothing listener breaks `RepliesSent`.** It owes the
<SYN,ACK> from the first entry on (RFC 9293 §3.10.7.2: "ISS should be
selected and a SYN segment sent of the form: <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"), never sends, and its connection never ends, though every
prefix of its run is a correct log. -/
theorem silentListener_not_repliesSent : ¬RepliesSent listenAgreed silentListener := by
  intro h
  rcases h silentListener_time 1 (by rw [(silentListener_quiet 0).2.2.2.1]; simp) with
    ⟨k, x, _, hk⟩ | ⟨k, _, hk⟩
  · unfold silentListener at hk
    split at hk <;> cases hk
  · cases k with
    | zero => cases hk
    | succ k => rw [(silentListener_quiet k).1] at hk; cases hk

/-! ## A run that sends its replies -/

theorem idleRun_owed (d : Nat) : owedReplies agreed (pre idleRun (8 + d)) = [] := by
  rw [show pre idleRun (8 + d) = (List.range (8 + d)).map idleRun from rfl, idleRun_pre_ge]
  induction d with
  | zero => simp only [tail, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
  | succ d ih =>
    have hsplit : conn.take 8 ++ tail (d + 1) =
        (conn.take 8 ++ tail d) ++ [.cwndReduced (1000 * (8 + d))] := by
      simp [tail, List.range_succ, List.append_assoc]
    rw [hsplit, owedReplies_append, ih]
    rfl

/-- **`RepliesSent` is satisfiable by a run that does real work.** The run of
`Progress.idleRun` (the connection of `Satisfiable.conn` up to FIN-WAIT-2, then quiet)
meets it: the ACK completing the open, owed after the <SYN,ACK>, is the next
segment sent. -/
theorem idleRun_repliesSent : RepliesSent agreed idleRun := by
  intro _ n hne
  dsimp only at hne
  rcases Nat.lt_or_ge n 8 with h | h
  · have hall : ∀ n < 8, owedReplies agreed (conn.take n) ≠ [] →
        ∃ k < 8, n ≤ k ∧ (conn[k]?.bind Event.tx?).isSome = true := by decide +kernel
    rw [idleRun_pre_le n (by omega)] at hne
    obtain ⟨k, hk8, hnk, hx⟩ := hall n h hne
    have h1 : ((List.range 8).map idleRun)[k]? = some (idleRun k) := by simp [hk8]
    rw [idleRun_pre_le 8 (Nat.le_refl _), List.getElem?_take_of_lt hk8] at h1
    rw [h1] at hx
    cases hik : idleRun k <;> rw [hik] at hx <;> simp [Event.tx?] at hx
    exact .inl ⟨k, _, hnk, hik⟩
  · obtain ⟨d, rfl⟩ : ∃ d, n = 8 + d := ⟨n - 8, by omega⟩
    exact absurd (idleRun_owed d) hne

/-- The liveness theorem applies to the run: after the <SYN,ACK> (entry 1)
the ACK completing the open is owed, and it is sent. -/
theorem idleRun_answered :
    owedReplies agreed (pre idleRun 2) = [.ackData] ∧
    ((∃ k x, 2 ≤ k ∧ idleRun k = .sent x ∧ ReplyOk agreed (pre idleRun k) x.seg .ackData) ∨
     (Reply.ackData.isAck = true ∧ ∃ k x q', 2 ≤ k ∧ idleRun k = .sent x ∧ q'.isAck = true ∧
       ReplyOk agreed (pre idleRun k) x.seg q')) := by
  have ho : owedReplies agreed (pre idleRun 2) = [.ackData] := by
    rw [show pre idleRun 2 = (List.range 2).map idleRun from rfl, idleRun_pre_le 2 (by omega)]
    decide +kernel
  exact ⟨ho, owed_answered idleRun_valid idleRun_time idleRun_repliesSent 0 2 [] .ackData []
    (Nat.le_refl _) (by simpa using ho)⟩

#print axioms owed_answered
#print axioms arrival_answered
#print axioms silentListener_valid
#print axioms silentListener_not_repliesSent
#print axioms idleRun_repliesSent
#print axioms idleRun_answered

end TcpProtoSpec.Replies
