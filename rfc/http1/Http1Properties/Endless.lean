import Http1Properties.Witness
import Http1Properties.PeerClose

/-! # Runs that never stop

`ServerTraceOk` judges finite runs: after the server's close only the client's
close of the connection may follow, once.
`FinalAfterContinue` (RFC 9110 10.1.1, "MUST ultimately send a final status
code") judges a run as an endless sequence of events. The two meet on endless
runs whose every finite prefix meets `ServerTraceOk` (`EndlessTraceOk`). Such a
run never closes (`endless_never_closes`): a run that closes stops, and a run
that stops is judged by `ServerStopOk`, whose `ServerEvent.owes` carries the
same duty (`server_final_after_continue`, Liveness.lean). So the two rules
cover the two kinds of run, and a run that closes is never judged by
`FinalAfterContinue` with a tail after its close.

The witness `endlessRun` meets both on a run that never stops and does the
work: it receives request after request, each a PUT that waits for
100 (Continue); it answers each with 100, receives its content, processes it
and sends its final response (`endlessRun_traceOk`,
`endlessRun_finalAfterContinue`, `endlessRun_answers_all`).
-/

namespace Http1Spec.Properties

/-- An endless run meets the connection rules when every finite prefix does. -/
def EndlessTraceOk (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (run : Nat → ServerEvent) : Prop :=
  ∀ n, ServerTraceOk ch persistent safe ((List.range n).map run)

/-- A split of a prefix of an endless run is a shorter prefix, the next event,
and the rest. -/
theorem range_map_split {α : Type} {run : Nat → α} {n : Nat} {pre post : List α} {e : α}
    (h : (List.range n).map run = pre ++ e :: post) :
    ∃ k, pre = (List.range k).map run ∧ e = run k ∧ k < n := by
  have hlen := congrArg List.length h
  simp only [List.length_map, List.length_range, List.length_append, List.length_cons] at hlen
  refine ⟨pre.length, ?_, ?_, by omega⟩
  · have ht := congrArg (List.take pre.length) h
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, ← List.map_take,
      List.take_range] at ht
    rw [Nat.min_eq_left (by omega : pre.length ≤ n)] at ht
    exact ht.symm
  · have hg := congrArg (fun l => l[pre.length]?) h
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_map, List.getElem?_range (show pre.length < n by omega),
      Option.map_some, Option.some.injEq] at hg
    exact hg.symm

/-- RFC 9112 9.6: an endless run that meets the rules never closes, since after
a close only the client's close of the connection follows, once. -/
theorem endless_never_closes {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {run : Nat → ServerEvent} (h : EndlessTraceOk ch persistent safe run) (n : Nat) :
    run n ≠ .close := by
  intro hc
  have split : ∀ k, (List.range (k + 1)).map run = (List.range k).map run ++ run k :: [] := by
    intro k
    rw [List.range_succ, List.map_append]
    rfl
  have h1 := (h (n + 2) _ _ _ (split (n + 1))).1
    (by simp only [List.mem_map, List.mem_range]; exact ⟨n, by omega, hc⟩)
  have h2 := (h (n + 3) _ _ _ (split (n + 2))).1
    (by simp only [List.mem_map, List.mem_range]; exact ⟨n, by omega, hc⟩)
  apply h2.2
  simp only [List.mem_map, List.mem_range]
  exact ⟨n + 1, by omega, h1.1⟩

/-! ## The witness -/

/-- Request `i` takes events `6 i` to `6 i + 5`: received (a PUT with
100-continue, `putFields`), 100 (Continue), its content, processing started
and finished, 200. -/
def endlessRun (n : Nat) : ServerEvent :=
  match n % 6 with
  | 0 => .recvRequest (n / 6) (str "PUT") http11 putFields
  | 1 => .sendResponse (n / 6) 100 false
  | 2 => .recvContent (n / 6)
  | 3 => .process (n / 6)
  | 4 => .finishProcessing (n / 6)
  | _ => .sendResponse (n / 6) 200 false

theorem endlessRun_cases (j : Nat) :
    (j = 6 * (j / 6) ∧ endlessRun j = .recvRequest (j / 6) (str "PUT") http11 putFields) ∨
    (j = 6 * (j / 6) + 1 ∧ endlessRun j = .sendResponse (j / 6) 100 false) ∨
    (j = 6 * (j / 6) + 2 ∧ endlessRun j = .recvContent (j / 6)) ∨
    (j = 6 * (j / 6) + 3 ∧ endlessRun j = .process (j / 6)) ∨
    (j = 6 * (j / 6) + 4 ∧ endlessRun j = .finishProcessing (j / 6)) ∨
    (j = 6 * (j / 6) + 5 ∧ endlessRun j = .sendResponse (j / 6) 200 false) := by
  have h : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨by omega, by simp only [endlessRun, h]⟩
  · exact Or.inr (Or.inl ⟨by omega, by simp only [endlessRun, h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by simp only [endlessRun, h]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simp only [endlessRun, h]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simp only [endlessRun, h]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by simp only [endlessRun, h]⟩))))

theorem run_recv {j i : Nat} {m : Bytes} {v : Version} {fs : List Field}
    (h : endlessRun j = .recvRequest i m v fs) :
    j = 6 * i ∧ m = str "PUT" ∧ v = http11 ∧ fs = putFields := by
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h
  exact ⟨hj, rfl, rfl, rfl⟩

theorem run_send {j i s : Nat} {c : Bool} (h : endlessRun j = .sendResponse i s c) :
    c = false ∧ ((j = 6 * i + 1 ∧ s = 100) ∨ (j = 6 * i + 5 ∧ s = 200)) := by
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h
  · exact ⟨rfl, Or.inl ⟨hj, rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨hj, rfl⟩⟩

theorem run_content {j i : Nat} (h : endlessRun j = .recvContent i) : j = 6 * i + 2 := by
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h
  exact hj

theorem run_process {j i : Nat} (h : endlessRun j = .process i) : j = 6 * i + 3 := by
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h
  exact hj

theorem run_finish {j i : Nat} (h : endlessRun j = .finishProcessing i) : j = 6 * i + 4 := by
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h
  exact hj

theorem run_ne_close (j : Nat) : endlessRun j ≠ .close := by
  intro h
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h

theorem run_ne_peerClosed (j : Nat) : endlessRun j ≠ .peerClosed := by
  intro h
  rcases endlessRun_cases j with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ <;>
    rw [he] at h <;> cases h

theorem run_recv_at (i : Nat) :
    endlessRun (6 * i) = .recvRequest i (str "PUT") http11 putFields := by
  have h1 : 6 * i % 6 = 0 := by omega
  have h2 : 6 * i / 6 = i := by omega
  simp only [endlessRun, h1, h2]

theorem run_100_at (i : Nat) : endlessRun (6 * i + 1) = .sendResponse i 100 false := by
  have h1 : (6 * i + 1) % 6 = 1 := by omega
  have h2 : (6 * i + 1) / 6 = i := by omega
  simp only [endlessRun, h1, h2]

theorem run_process_at (i : Nat) : endlessRun (6 * i + 3) = .process i := by
  have h1 : (6 * i + 3) % 6 = 3 := by omega
  have h2 : (6 * i + 3) / 6 = i := by omega
  simp only [endlessRun, h1, h2]

theorem run_finish_at (i : Nat) : endlessRun (6 * i + 4) = .finishProcessing i := by
  have h1 : (6 * i + 4) % 6 = 4 := by omega
  have h2 : (6 * i + 4) / 6 = i := by omega
  simp only [endlessRun, h1, h2]

theorem run_final_at (i : Nat) : endlessRun (6 * i + 5) = .sendResponse i 200 false := by
  have h1 : (6 * i + 5) % 6 = 5 := by omega
  have h2 : (6 * i + 5) / 6 = i := by omega
  simp only [endlessRun, h1, h2]

/-- The first `k` events. -/
abbrev runPre (k : Nat) : List ServerEvent := (List.range k).map endlessRun

theorem mem_runPre {k : Nat} {x : ServerEvent} : x ∈ runPre k ↔ ∃ j, j < k ∧ endlessRun j = x := by
  simp [runPre, List.mem_map, List.mem_range]

theorem answered_iff (k i : Nat) : ServerEvent.answered (runPre k) i ↔ 6 * i + 5 < k := by
  constructor
  · rintro ⟨s, c, hm, hi⟩
    obtain ⟨j, hj, he⟩ := mem_runPre.mp hm
    obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := run_send he
    · exact absurd hi (by decide)
    · exact hj
  · intro h
    exact ⟨200, false, mem_runPre.mpr ⟨_, h, run_final_at i⟩, by decide⟩

theorem recv_mem_iff (k i : Nat) :
    (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ runPre k) ↔ 6 * i < k := by
  constructor
  · rintro ⟨m, v, fs, hm⟩
    obtain ⟨j, hj, he⟩ := mem_runPre.mp hm
    obtain ⟨rfl, -⟩ := run_recv he
    exact hj
  · intro h
    exact ⟨_, _, _, mem_runPre.mpr ⟨_, h, run_recv_at i⟩⟩

theorem recv_mem_inv {k i : Nat} {m : Bytes} {v : Version} {fs : List Field}
    (h : ServerEvent.recvRequest i m v fs ∈ runPre k) :
    m = str "PUT" ∧ v = http11 ∧ fs = putFields := by
  obtain ⟨j, -, he⟩ := mem_runPre.mp h
  exact (run_recv he).2

theorem not_switchesAt {k i s : Nat} {c : Bool} (h : ServerEvent.sendResponse i s c ∈ runPre k) :
    ¬ ServerEvent.switchesAt (runPre k) i s := by
  obtain ⟨j, -, he⟩ := mem_runPre.mp h
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := run_send he
  all_goals
    rintro (h | ⟨-, v, fs, hm⟩)
    · cases h
    · exact put_ne_connect (recv_mem_inv hm).1.symm

theorem not_switchedBefore (k j : Nat) : ¬ ServerEvent.switchedBefore (runPre k) j := by
  rintro ⟨i, s, c, -, hm, hs⟩
  exact not_switchesAt hm hs

theorem not_reqCloses (k j : Nat) : ¬ ServerEvent.reqCloses (runPre k) j := by
  rintro ⟨m, v, fs, hm, hc⟩
  rw [(recv_mem_inv hm).2.2] at hc
  exact no_connection_option _ putFields_noConnection hc

theorem not_reqMustClose (k j : Nat) : ¬ ServerEvent.reqMustClose strictChoices (runPre k) j := by
  rintro ⟨m, v, fs, hm, hc⟩
  obtain ⟨-, rfl, rfl⟩ := recv_mem_inv hm
  exact putFields_persist hc

theorem isRecv_count (p : ServerEvent → Bool)
    (h1 : ∀ i m v fs, p (.recvRequest i m v fs) = true)
    (h2 : ∀ ev, (∀ i m v fs, ev ≠ .recvRequest i m v fs) → p ev = false) (k : Nat) :
    ((runPre k).filter p).length = (k + 5) / 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runPre, List.range_succ, List.map_append, List.filter_append, List.length_append]
    rw [runPre] at ih
    rw [ih]
    rcases endlessRun_cases k with ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩ | ⟨hj, he⟩
    · rw [List.map_singleton, he, List.filter_cons, List.filter_nil, h1]
      simp only [ite_true, List.length_singleton]
      omega
    all_goals
      rw [List.map_singleton, he, List.filter_cons, List.filter_nil, h2 _ (fun _ _ _ _ h => by cases h)]
      simp only [Bool.false_eq_true, ite_false, List.length_nil]
      omega

/-- RFC 9112 9.2, 9.3, 9.3.2; RFC 9110 10.1.1, 15.2: every finite prefix of the
endless run meets the server connection rules. -/
theorem endlessRun_traceOk : EndlessTraceOk strictChoices true (fun _ => false) endlessRun := by
  intro n pre e post hs
  obtain ⟨k, rfl, rfl, -⟩ := range_map_split hs
  change (ServerEvent.close ∈ runPre k → _) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, -, he⟩ := mem_runPre.mp h
    exact absurd he (run_ne_close j)
  · rintro ⟨i, s, c, hm, hs⟩
    exact absurd hs (not_switchesAt hm)
  · intro i s c he
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := run_send he
    all_goals
      refine ⟨(recv_mem_iff _ i).mpr (by omega), fun h => by have := (answered_iff _ i).mp h; omega,
        fun j hj => ⟨200, false, mem_runPre.mpr ⟨6 * j + 5, by omega, run_final_at j⟩, by decide⟩,
        fun _ m v fs hm => by rw [(recv_mem_inv hm).2.1]; exact http11_ne_http10,
        fun _ h => by have := (answered_iff _ i).mp h; omega,
        fun h => absurd h (by decide), fun h => absurd h (by decide), not_switchedBefore _ i⟩
  · intro j m v fs he
    obtain ⟨rfl, -⟩ := run_recv he
    refine ⟨?_, not_switchedBefore _ j⟩
    rw [isRecv_count (k := 6 * j)]
    · omega
    · intros
      rfl
    · intro ev h
      cases ev <;> first | rfl | exact absurd rfl (h _ _ _ _)
  · intro i he
    have hk := run_process he
    subst hk
    refine ⟨(recv_mem_iff _ i).mpr (by omega), ?_, fun h => by have := (answered_iff _ i).mp h; omega,
      fun j _ => not_reqCloses _ j, ?_, not_switchedBefore _ i, ?_⟩
    · intro h
      obtain ⟨j, hj, he'⟩ := mem_runPre.mp h
      have := run_process he'
      omega
    · intro j s h
      obtain ⟨j', -, he'⟩ := mem_runPre.mp h
      exact absurd (run_send he').1 (by decide)
    · rintro j ⟨hp, hf, -⟩
      obtain ⟨j', hj', he'⟩ := mem_runPre.mp hp
      have := run_process he'
      exact absurd (mem_runPre.mpr ⟨6 * j + 4, by omega, run_finish_at j⟩) hf
  · intro i he
    have hk := run_finish he
    subst hk
    refine ⟨mem_runPre.mpr ⟨6 * i + 3, by omega, run_process_at i⟩, ?_⟩
    intro h
    obtain ⟨j, hj, he'⟩ := mem_runPre.mp h
    have := run_finish he'
    omega
  · rintro ⟨i, s, c, hm, hc⟩
    obtain ⟨j, -, he⟩ := mem_runPre.mp hm
    obtain ⟨rfl, -⟩ := run_send he
    rcases hc with hc | ⟨-, hc | hc⟩
    · cases hc
    · exact absurd hc (not_reqCloses _ i)
    · exact absurd hc (not_reqMustClose _ i)
  · rintro i ⟨⟨m, v, fs, kd, hm, -⟩, -, h100, -, -⟩
    have h1 := (recv_mem_iff k i).mp ⟨m, v, fs, hm⟩
    have h2 : ¬ 6 * i + 1 < k := fun h => h100 false (mem_runPre.mpr ⟨_, h, run_100_at i⟩)
    have hk : k = 6 * i + 1 := by omega
    subst hk
    exact Or.inl ⟨100, false, run_100_at i, Or.inl rfl⟩

/-- RFC 9110 10.1.1 on a run that never stops: each 100 (Continue) is
followed, once the content is processed, by a final response. -/
theorem endlessRun_finalAfterContinue : FinalAfterContinue endlessRun := by
  intro n i c hn p _ _
  obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, h⟩⟩ := run_send hn
  · exact ⟨6 * i + 5, by omega, Or.inl ⟨200, false, run_final_at i, by decide⟩⟩
  · cases h

/-- The witness does the work: every request is received and gets its final
response. -/
theorem endlessRun_answers_all (i : Nat) :
    endlessRun (6 * i) = .recvRequest i (str "PUT") http11 putFields ∧
      ∃ n, endlessRun n = .sendResponse i 200 false :=
  ⟨run_recv_at i, 6 * i + 5, run_final_at i⟩

end Http1Spec.Properties
