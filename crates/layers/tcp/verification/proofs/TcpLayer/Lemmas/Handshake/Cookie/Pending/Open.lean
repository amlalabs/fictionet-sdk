import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.NoPending

/-!
# A cookie open owes nothing at the end of its log

A record that opens from a SYN cookie (RFC 4987 §3.6) logs, after its log
in LISTEN `tr`, the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s`, the <ACK>
`y` and the <ACK>'s reaction entries `es` (reports and congestion records).
`cookie_open_noPending`: with the cookie flag (`cookie := true`) the log
leaves no endpoint obligation pending (`NoPendingEndpointObligations`):

* `tr` holds only listener entries (`ListenEntry`): no segment, timer,
  CLOSE, ICMP or wire entry;
* `r` and `y` were taken (`action = .process`), so neither owes a reset;
  `r` does not synchronize the connection, so it owes no urgent report;
* no loss was detected, so nothing owes a congestion step;
* the only segment sent is the rebuilt <SYN,ACK>, a <SYN>: with the cookie
  flag it owes no RTT sample (`PendingRttSamplesOkWith`, RFC 6298 §3,
  rfc/tcp/DEVIATIONS.md entry 5);
* the urgent report `y` owes (RFC 9293 §3.10.7.4, sixth check) is among
  `es` (`urgent`), and `es`, all reactions, is `y`'s reaction burst.

The obligation reads no ACK reply and no received FIN, so text the
zero-window <ACK> carried (not taken) and its FIN owe nothing here.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookiePending

open TcpLayerCookieTrace

variable {Message : Type}

section Index

variable {α : Type}

/-- An index of `tr ++ [a, b, c] ++ es`: in `tr ++ [a, b, c]`, or in `es`. -/
theorem get_open {tr es : List α} {a b c e : α} {i : Nat}
    (h : (tr ++ [a, b, c] ++ es)[i]? = some e) :
    (i < tr.length + 3 ∧ (tr ++ [a, b, c])[i]? = some e) ∨ (tr.length + 3 ≤ i ∧ e ∈ es) := by
  by_cases hi : i < tr.length + 3
  · left
    rw [List.getElem?_append_left (by simpa using hi)] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (by simp; omega)] at h
    exact ⟨by omega, List.mem_of_getElem? h⟩

theorem take_open (tr es : List α) (a b c : α) {i : Nat} (hi : i ≤ tr.length + 3) :
    (tr ++ [a, b, c] ++ es).take i = (tr ++ [a, b, c]).take i :=
  List.take_append_of_le_length (by simpa using hi)

end Index

/-- An entry of the open's log: a listener entry of `tr`, one of `r`, `s`,
`y`, or a reaction entry of `es`. -/
theorem get_openE {tr es : List (Entry Message)} {a b c e : Entry Message} {i : Nat}
    (react : ∀ e ∈ es, (∃ t rep, e = .report t rep) ∨ ∃ t cv, e = .congestion t cv)
    (h : (tr ++ [a, b, c] ++ es)[i]? = some e) :
    (i < tr.length ∧ tr[i]? = some e) ∨ (i = tr.length ∧ e = a) ∨
      (i = tr.length + 1 ∧ e = b) ∨ (i = tr.length + 2 ∧ e = c) ∨
      (tr.length + 3 ≤ i ∧ ((∃ t rep, e = .report t rep) ∨ ∃ t cv, e = .congestion t cv)) := by
  rcases get_open h with ⟨_, h3⟩ | ⟨hi, hm⟩
  · rcases get3 h3 with h0 | h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, react e hm⟩)))

/-- A list of reaction entries is its own reaction burst. -/
theorem takeWhile_reaction (es : List (Entry Message)) (all : ∀ e ∈ es, e.isReaction = true) :
    es.takeWhile Entry.isReaction = es := by
  induction es with
  | nil => rfl
  | cons e l ih =>
    rw [List.takeWhile_cons_of_pos (all e List.mem_cons_self),
      ih (fun e he => all e (List.mem_cons_of_mem _ he))]

/-- **A cookie open owes nothing pending**, at the cookie flag. See the
module comment. -/
theorem cookie_open_noPending (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)
    (es : List (Entry Message)) (reopened : Bool)
    (clean : ∀ e ∈ tr, ListenEntry e)
    (synTaken : r.d.action = .process) (ackTaken : y.d.action = .process)
    (synAckSyn : s.seg.header.flags.syn = true)
    (react : ∀ e ∈ es, (∃ t rep, e = .report t rep) ∨ ∃ t cv, e = .congestion t cv)
    (urgent : phase a (proj (tr ++ [.received r rm, .sent s sm]) ++ [.received y]) = .synchronized →
      (peerFinSeq a (proj (tr ++ [.received r rm, .sent s sm]))).isNone = true →
      ∀ uOff, rxUrgentOffset a (proj (tr ++ [.received r rm, .sent s sm])) y = some uOff →
      (receivedStream (tr ++ [.received r rm, .sent s sm])).length < uOff →
      (match rcvUpOffset a (proj (tr ++ [.received r rm, .sent s sm])) with
       | none => true
       | some v => decide (v ≤ (receivedStream (tr ++ [.received r rm, .sent s sm])).length) ||
           decide (v < uOff)) = true →
      ∃ t n, Entry.report t (.urgent n) ∈ es ∧
        n = uOff - (receivedStream (tr ++ [.received r rm, .sent s sm])).length) :
    NoPendingEndpointObligations cfg a
      (tr ++ [.received r rm, .sent s sm] ++ Entry.received y ym :: es) reopened true := by
  have hT : tr ++ [Entry.received r rm, .sent s sm] ++ Entry.received y ym :: es =
      tr ++ [Entry.received r rm, Entry.sent s sm, Entry.received y ym] ++ es := by simp
  rw [hT]
  -- No loss is detected anywhere in the log.
  have noLoss : ∀ (i t : Nat) (z : UInt32),
      Entry.lossDetected t z ∉ (tr ++ [Entry.received r rm, Entry.sent s sm, Entry.received y ym] ++ es).take i := by
    intro i t z h
    rcases List.mem_append.mp (List.mem_of_mem_take h) with h | h
    · rcases mem3.mp h with h | h | h | h
      · exact clean _ h
      all_goals cases h
    · rcases react _ h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have noLossAt : ∀ (i t : Nat) (z : UInt32),
      (tr ++ [Entry.received r rm, Entry.sent s sm, Entry.received y ym] ++ es)[i]? ≠ some (Entry.lossDetected t z) := by
    intro i t z h
    have hm := List.mem_of_getElem? h
    refine noLoss ((tr ++ [Entry.received r rm, Entry.sent s sm, Entry.received y ym] ++ es).length) t z ?_
    rw [List.take_length]
    exact hm
  refine ⟨fun i x m h hreset => ?_, fun i t c h => ?_, fun i x m h hact => ?_,
    fun i t e h => ?_, fun i t h => ?_, fun i t h => ?_, fun i t h => ?_, fun i t z h => ?_,
    fun i x m h hrep => ?_, fun i t z h => ?_, fun i j s' n x m hij hs hx hck => ?_,
    fun i t h => ?_, fun i t h => ?_⟩
  · -- A reset owed: `r` and `y` were taken.
    rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · rw [synTaken] at hreset; cases hreset
    · rw [ackTaken] at hreset; cases hreset
  · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · -- The urgent report: none for `r`, `urgent` for `y`.
    rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · rw [take_open _ _ _ _ _ (by omega), take3_a]
      intro p hph
      simp only [p, proj_listen clean, List.nil_append] at hph
      exact absurd hph (phase_r_ne_synchronized a _)
    · rw [take_open _ _ _ _ _ (by omega), take3_c]
      intro p hph hfin consumed uOff hu hlt hmatch
      obtain ⟨t, n, hmem, hn⟩ := urgent hph hfin uOff hu hlt hmatch
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
      have hjlt : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨tr.length + 3 + j, t, n, by omega, ?_, ?_, hn⟩
      · have hreact : (es.takeWhile Entry.isReaction) = es := by
          refine takeWhile_reaction es fun e he => ?_
          rcases react e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        have hdrop : (tr ++ [Entry.received r rm, .sent s sm, .received y ym] ++ es).drop
            (tr.length + 2 + 1) = es := by
          rw [List.drop_append_of_le_length (by simp), show tr.length + 2 + 1 = tr.length + 3 by omega]
          simp
        unfold reactionEnd
        simp only [hdrop, hreact]
        omega
      · rw [List.getElem?_append_right (by simp)]
        simpa using hj
  · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    exact absurd (listen_get clean hp) (by simp [ListenEntry, UserCall.isSetting])
  · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;>
    · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
            ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
      exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · exact absurd h (noLossAt i t z)
  · -- No loss detected: no repair owed.
    rw [repairs_false a _ x (noLoss i)] at hrep
    cases hrep
  · exact absurd h (noLossAt i t z)
  · -- The only segment sent is the rebuilt <SYN,ACK>, exempt at the cookie flag.
    rcases get_openE react hs with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · rcases hck with hck | hck
      · cases hck
      · rw [synAckSyn] at hck; cases hck
  · rcases h with h | h <;>
    · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
          ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
      exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · rcases get_openE react h with ⟨_, hp⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ | ⟨rfl, ⟨⟩⟩ |
        ⟨_, ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩⟩
    exact absurd (listen_get clean hp) (by simp [ListenEntry])

end TcpLayerCookiePending

#print axioms TcpLayerCookiePending.cookie_open_noPending
