import TlsEncryptedExtensions

/-! # One server policy per ClientHello

`Tls.ConnectionRunOk` takes one `serverFor : ClientHello → ServerPolicy`:
the policy the server answered each ClientHello under. An engine server's
policy is `answerPolicy` in the state that answered, so `serverFor` is read
off the run: for a ClientHello `ch`, the policy at the step that logged a
ServerHello (or HelloRetryRequest) while `ch` was the last ClientHello.

That is one policy per hello only if no two answering steps share a last
ClientHello. A ServerHello that is not a retry ends the hello stages of the
protocol order, and after a HelloRetryRequest the next ClientHello differs
from the first (RFC 8446 sections 4.1.2 and 4.1.4): the retry asks for a
group the first hello gave no share for, or carries a cookie the first
hello did not carry, and the second hello takes both.
-/

namespace TlsEngine

/-! ## The second ClientHello differs from the first -/

theorem mem_of_findExt {es : List Extension} {t : UInt16} {d : Bytes}
    (found : findExt es t = some d) : ∃ x ∈ es, x.etype = t ∧ x.data = d := by
  obtain ⟨x, hx, xd⟩ := Option.map_eq_some_iff.mp found
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, xd⟩

/-- RFC 8446 sections 4.1.2 and 4.1.4: a ClientHello that passed
`RetryHello` against the first ClientHello `ch1` and a HelloRetryRequest
`hrr` whose checks held against `ch1` (`RetryFacts`) is not `ch1`, when
`hrr` asks for a change itself (`RetryAsks`, which every HelloRetryRequest
a server engine sends meets) or `ch1` offered early data. If `hrr` selects
a group, `ch1` gave no share for it and the second hello gives one; if it
carries a cookie `ch1` did not, the second hello echoes it; and the second
hello drops early_data. A pre_shared_key alone is not enough: section
4.1.2 has the client recompute its binders, but an external PSK's binder
and age may come out the same. -/
theorem RetryFacts.changes {w : Codec} {k : Crypto} {cfg : Config} {ch1 ch2 : ClientHello}
    {hrr : ServerHello} (ext : CodecExtensions w) (facts : RetryFacts w k ch1 hrr)
    (asks : RetryAsks hrr ch1 ∨ Has ch1.exts 42)
    (rh : RetryHello w k cfg ch1 hrr ch2) : ch2 ≠ ch1 := by
  intro same
  subst same
  obtain ⟨_, extsOk, _, groupsNew, _⟩ := facts
  obtain ⟨_, _, _, _, _, noEarly, cookie, _, groupShare, _⟩ := rh
  rcases asks with (h51 | ⟨e, he, e44, notIn⟩) | early
  rotate_left 2
  · exact noEarly early
  · have decHrr : ∀ e ∈ hrr.exts, interpreted e.etype = true →
        (w.extension .hrr e.etype e.data).isSome :=
      extsOk.fact (a := 50) (by simp [extChecks])
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h51
    obtain ⟨val, ev, pv⟩ := decoded ext decHrr rfl (t := 51) (by rw [← findExt_eq]; exact hd)
    cases val <;> simp [ExtValue.Parses] at pv
    rename_i g
    obtain ⟨share, es, grp⟩ := groupShare g ev
    exact (groupsNew g ev).2 ⟨[share], es, share, List.mem_cons_self, grp⟩
  · have nodup : (extTypes hrr.exts).Nodup := extsOk.fact (a := 47) (by simp [extChecks])
    have found : findExt ch2.exts 44 = some e.data := by
      rw [cookie, findExt_eq, ← e44]; exact findExt_of_mem nodup he
    obtain ⟨x, hx, x44, xd⟩ := mem_of_findExt found
    have : x = e := by
      cases x; cases e
      simp only at x44 xd e44
      rw [x44, e44, xd]
    exact notIn (this ▸ hx)

/-- The ClientHello a running state holds after its retry was answered is
not the first one, when the retry asked for a change itself or the first
hello offered early data (`RetryFacts.changes`). -/
theorem Running.retriedChanges {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (run : Running w k cfg c tr) (ext : CodecExtensions w)
    {hrr : ServerHello} {ch : ClientHello} (retry : c.retry = some hrr)
    (asks : ∀ ch1, c.firstHello = some ch1 → RetryAsks hrr ch1 ∨ Has ch1.exts 42)
    (phase : c.phase ≠ .retryHello) (hello : c.hello = some ch) :
    c.firstHello ≠ some ch := by
  obtain ⟨_, ch1, first, facts⟩ := run.retryOk hrr retry
  rw [first]
  intro same
  have e : ch1 = ch := Option.some.inj same
  subst e
  exact facts.changes ext (asks ch1 first) (run.retriedHello hrr ch1 ch1 retry first phase hello) rfl

/-- The first HelloRetryRequest of a log that had none before `sh`. -/
theorem find_retry_after {w : Codec} {pre post : List Tls.HandshakeEvent} {sh : ServerHello}
    (none_ : ∀ x, (⟨true, .serverHello x⟩ : Tls.HandshakeEvent) ∈ pre → x.random ≠ w.retryRandom)
    (hr : sh.random = w.retryRandom) :
    (Tls.historyServerHellos (pre ++ ⟨true, .serverHello sh⟩ :: post)).find?
      (fun x => x.random == w.retryRandom) = some sh := by
  have first : (Tls.historyServerHellos pre).find? (fun x => x.random == w.retryRandom) = none := by
    rw [List.find?_eq_none]
    intro x mem
    have inPre : (⟨true, .serverHello x⟩ : Tls.HandshakeEvent) ∈ pre := by
      unfold Tls.historyServerHellos at mem
      obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp mem
      obtain ⟨fs, body⟩ := e
      cases fs <;> cases body <;> simp at ex
      subst ex; exact he
    simpa using none_ x inPre
  have split : Tls.historyServerHellos (pre ++ ⟨true, .serverHello sh⟩ :: post) =
      Tls.historyServerHellos pre ++ sh :: Tls.historyServerHellos post := by
    unfold Tls.historyServerHellos
    rw [List.filterMap_append, List.filterMap_cons]
  rw [split, List.find?_append, first]
  simp [hr]

/-! ## The protocol's hello stages end at a ServerHello -/

/-- RFC 8446 section 4: once past the hello stages, the protocol order
never returns to them. -/
theorem _root_.Tls.HandshakeProgress.Next.pastHello {s next : Tls.HandshakeProgress}
    {e : Tls.HandshakeEvent} (step : s.Next e next)
    (past : s.stage ≠ .clientHello ∧ s.stage ≠ .serverHello) :
    next.stage ≠ .clientHello ∧ next.stage ≠ .serverHello := by
  cases step <;>
    (try simp only [Tls.HandshakeProgress.afterServerFinished]) <;> (repeat' split) <;> simp_all

/-- RFC 8446 sections 4 and 4.1.3: a history that holds a ServerHello that
is not a HelloRetryRequest is past the hello stages. -/
theorem _root_.Tls.HandshakeHistory.answered {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) {sh : ServerHello}
    (mem : (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∈ history) (notRetry : ¬ sh.IsRetry) :
    s.stage ≠ .clientHello ∧ s.stage ≠ .serverHello := by
  induction replay with
  | start => cases mem
  | step history s next e _ step ih =>
    rcases List.mem_append.mp mem with old | new
    · exact step.pastHello (ih old)
    · rw [List.mem_singleton] at new
      subst new
      cases step with
      | retry =>
        rename_i isRetry
        exact absurd isRetry notRetry
      | serverHello => simp

/-! ## The step that answered each ClientHello -/

/-- A run's log only grows. -/
theorem LabeledRun.hist_prefix {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    {m : Nat} : ∀ {n : Nat}, m ≤ n → hist (r.trace m) <+: hist (r.trace n)
  | 0, le => by
    have : m = 0 := by omega
    subst this
    exact List.prefix_refl _
  | n + 1, le => by
    rcases Nat.lt_or_ge m (n + 1) with lt | ge
    · rw [r.trace_succ, hist_pushAll]
      exact (r.hist_prefix (by omega)).trans (List.prefix_append _ _)
    · have : m = n + 1 := by omega
      subst this
      exact List.prefix_refl _

/-- Step `m` logged the ServerHello (or HelloRetryRequest) `sh`. -/
def LabeledRun.Answers {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (m : Nat) (sh : ServerHello) : Prop :=
  (⟨true, .serverHello sh⟩ : Tls.HandshakeEvent) ∈ obsEvents (r.labels m)

/-- The first ClientHello is stable once the log holds one. -/
theorem headHello_prefix {tr tr' : List Tls.RuntimeStep} (pre : hist tr <+: hist tr')
    {ch : ClientHello} (head : Tls.headHello tr = some ch) : Tls.headHello tr' = some ch := by
  unfold Tls.headHello at head ⊢
  obtain ⟨t, ht⟩ := pre
  have : hist tr' = hist tr ++ t := ht.symm
  show (Tls.historyClientHellos (hist tr')).head? = some ch
  rw [this]
  unfold Tls.historyClientHellos at head ⊢
  rw [List.filterMap_append, List.head?_append, head]
  rfl

/-- RFC 8446 sections 4, 4.1.2, 4.1.3 and 4.1.4: in a server run, no two
steps answer the same last ClientHello. A ServerHello that is not a retry
ends the hello stages, and after a HelloRetryRequest the held hello is the
second one, which differs from the first. -/
theorem LabeledRun.answer_unique {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) (server : cfg.side = .server)
    {m1 m2 : Nat} {sh1 sh2 : ServerHello} {ch : ClientHello}
    (a1 : r.Answers m1 sh1) (a2 : r.Answers m2 sh2)
    (l1 : (Tls.historyClientHellos (hist (r.trace m1))).getLast? = some ch)
    (l2 : (Tls.historyClientHellos (hist (r.trace m2))).getLast? = some ch) :
    m1 = m2 ∧ sh1 = sh2 := by
  have shapeAt : ∀ j, (r.states j).failed = false → Shape (r.states j) :=
    fun j f => ((r.replays j).2 f).2.1
  have before : ∀ {m1 m2 : Nat} {sh1 sh2 : ServerHello}, r.Answers m1 sh1 → r.Answers m2 sh2 →
      (Tls.historyClientHellos (hist (r.trace m1))).getLast? = some ch →
      (Tls.historyClientHellos (hist (r.trace m2))).getLast? = some ch → ¬ m1 < m2 := by
    intro m1 m2 sh1 sh2 a1 a2 l1 l2 lt
    obtain ⟨_, only1, running1, ⟨_, order1⟩, checked1, ⟨sent1, _⟩, _⟩ :=
      (r.labeled m1).serverHelloSent server (shapeAt m1) a1
    obtain ⟨_, _, running2, ⟨_, order2⟩, _, _, _⟩ :=
      (r.labeled m2).serverHelloSent server (shapeAt m2) a2
    have answer2 := (nextPhase_serverHello order2).2.1
    have succ1 : hist (r.trace (m1 + 1)) = hist (r.trace m1) ++ [⟨true, .serverHello sh1⟩] := by
      rw [r.trace_succ, hist_pushAll, only1]
    have pre : hist (r.trace (m1 + 1)) <+: hist (r.trace m2) := r.hist_prefix (by omega)
    have mem2 : (⟨true, .serverHello sh1⟩ : Tls.HandshakeEvent) ∈ hist (r.trace m2) :=
      pre.subset (by rw [succ1]; simp)
    by_cases hr : sh1.random = w.retryRandom
    · -- a retry: the hello held at `m2` is the second one
      have run1 := (r.agree pskLimits m1).running running1
      have run2 := (r.agree pskLimits m2).running running2
      have none1 : (r.states m1).retry = none :=
        checked_of checked1 (p := (r.states m1).retry = none) (a := 10)
          (by simp [messageChecks, RetryChecks, hr])
      have first1 : (r.states m1).firstHello = some ch :=
        (run1.sameHello none1).symm.trans (run1.hello.trans l1)
      have head2 : (r.states m2).firstHello = some ch := by
        rw [run2.firstHello]
        exact headHello_prefix ((r.hist_prefix (Nat.le_succ m1)).trans pre)
          (run1.firstHello ▸ first1)
      -- the server asked for a change itself (`SentServerHello`)
      have helloIs : helloOf (r.states m1) = ch := by
        simp [helloOf, (run1.sameHello none1).trans first1]
      have asks1 : RetryAsks sh1 ch := by
        have := sent1.2.2.1
        simp only [hr, ↓reduceIte] at this
        exact helloIs ▸ this.2.2
      cases hret : (r.states m2).retry with
      | none => exact run2.noRetry hret sh1 mem2 hr
      | some hrr =>
        -- the saved retry is `sh1`, the first in the log
        have isSh1 : hrr = sh1 := by
          obtain ⟨found, _⟩ := run2.retryOk hrr hret
          obtain ⟨t, ht⟩ := pre
          rw [← ht, succ1, List.append_assoc, List.singleton_append,
            find_retry_after (fun x mem => run1.noRetry none1 x mem) hr] at found
          exact (Option.some.inj found).symm
        subst isSh1
        exact run2.retriedChanges r.supported.codecExtensions hret
          (fun ch1 f => by
            rw [head2] at f
            cases Option.some.inj f
            exact Or.inl asks1)
          (by rw [answer2]; exact fun h => by cases h) (run2.hello.trans l2) head2
    · -- not a retry: the hello stages are over by `m2`
      have replay := r.historyProgress m2 running2
      have stage : (progressOf (r.states m2)).stage = .serverHello := by
        simp [progressOf, stageOf, answer2]
      have notRetry : ¬ sh1.IsRetry := by
        rw [Tls.ServerHello.IsRetry, ← r.supported.retryRandom]; exact hr
      exact (replay.answered mem2 notRetry).2 stage
  have same : m1 = m2 := by
    rcases Nat.lt_trichotomy m1 m2 with lt | eq | gt
    · exact absurd lt (before a1 a2 l1 l2)
    · exact eq
    · exact absurd gt (before a2 a1 l2 l1)
  subst same
  obtain ⟨_, only1, _⟩ := (r.labeled m1).serverHelloSent server (shapeAt m1) a1
  have := a2
  unfold LabeledRun.Answers at this
  rw [only1, List.mem_singleton] at this
  cases this
  exact ⟨rfl, rfl⟩

#print axioms LabeledRun.answer_unique

/-- The PSK a server's answer selects: none for a HelloRetryRequest. -/
def answerSel (w : Codec) (sh : ServerHello) : Option Nat :=
  if sh.random = w.retryRandom then none else selectedIndex w sh

open Classical in
/-- The server policy of a run for each ClientHello: `answerPolicy` at the
step that answered it, selecting what that answer selects. A ClientHello no
step answered gets the policy of the initial state; `Tls.ConnectionRunOk`
reads `serverFor` only at answered hellos. -/
noncomputable def LabeledRun.serverFor {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (ch : ClientHello) : Tls.ServerPolicy :=
  if h : ∃ m sh, r.Answers m sh ∧ (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch
  then answerPolicy w k cfg r.supported.records (r.states h.choose) (answerSel w h.choose_spec.choose)
  else answerPolicy w k cfg r.supported.records (r.states 0) none

/-- `serverFor` at an answered ClientHello is the policy of the step that
answered it. -/
theorem LabeledRun.serverFor_eq {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) (server : cfg.side = .server)
    {m : Nat} {sh : ServerHello} {ch : ClientHello} (a : r.Answers m sh)
    (last : (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch) :
    r.serverFor ch = answerPolicy w k cfg r.supported.records (r.states m) (answerSel w sh) := by
  have h : ∃ m sh, r.Answers m sh ∧
      (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch := ⟨m, sh, a, last⟩
  unfold LabeledRun.serverFor
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨eqm, eqsh⟩ := r.answer_unique pskLimits server h.choose_spec.choose_spec.1 a
    h.choose_spec.choose_spec.2 last
  exact congrArg₂ (fun a b => answerPolicy w k cfg r.supported.records (r.states a) (answerSel w b))
    eqm eqsh

#print axioms LabeledRun.serverFor_eq

/-! ## The two server hello events with one policy per ClientHello -/

/-- Spec done check 2, the ServerHello case of `Tls.SentHandshakeEventOk`
with `serverFor := r.serverFor` (RFC 8446 sections 4.1.1 to 4.1.4, 4.2,
4.2.8, 4.2.10 and 4.2.11): when step `m` of a server run logs the
ServerHello `sh`, the history's last ClientHello `ch` has a policy
`r.serverFor ch` that is bound to the history in every handshake
environment that agrees with the engine, and `sh` is a reply
`Tls.ServerReplyOk` allows: a HelloRetryRequest, or a ServerHello with some
EncryptedExtensions. Nothing about the state is assumed. -/
theorem LabeledRun.serverHelloEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) (server : cfg.side = .server)
    {m : Nat} {sh : ServerHello} (a : r.Answers m sh) :
    ∃ ch, (Tls.historyClientHellos (hist (r.trace m))).getLast? = some ch ∧
      (∀ env, EngineEnvironment w k cfg env → (r.serverFor ch).Bound env (hist (r.trace m)) ch) ∧
      ((sh.IsRetry ∧
          Tls.ServerReplyOk (r.serverFor ch) (Tls.historyRetry (hist (r.trace m))) ch (.retry sh)) ∨
        (¬ sh.IsRetry ∧ ∃ ee,
          Tls.ServerReplyOk (r.serverFor ch) (Tls.historyRetry (hist (r.trace m))) ch
            (.hello sh ee))) := by
  have shape : (r.states m).failed = false → Shape (r.states m) := fun f => ((r.replays m).2 f).2.1
  obtain ⟨sends, _, _, _, checked, _, _⟩ := (r.labeled m).serverHelloSent server shape a
  obtain ⟨ch, last, bound⟩ := r.serverHelloBound pskLimits sends (answerSel w sh)
  have eq := r.serverFor_eq pskLimits server a last
  refine ⟨ch, last, fun env agrees => eq ▸ bound env agrees, ?_⟩
  by_cases hr : sh.random = w.retryRandom
  · obtain ⟨ch', last', reply⟩ := r.retryReplyOk pskLimits sends hr
    rw [last] at last'
    cases last'
    refine Or.inl ⟨by rw [Tls.ServerHello.IsRetry, ← r.supported.retryRandom]; exact hr, ?_⟩
    rw [eq]
    simpa [answerSel, hr] using reply
  · have sb : SelectedBinder w k cfg (r.states m).nowMs (r.states m) (helloOf (r.states m)) sh :=
      checked_of checked (a := 51) (by simp [messageChecks, server, hr])
    obtain ⟨ch', last', reply⟩ := r.helloReplyOk pskLimits sends hr sb
    rw [last] at last'
    cases last'
    refine Or.inr ⟨by rw [Tls.ServerHello.IsRetry, ← r.supported.retryRandom]; exact hr,
      minimalEncryptedExtensions cfg, ?_⟩
    rw [eq]
    simpa [answerSel, hr] using reply

#print axioms LabeledRun.serverHelloEventOk

/-- Spec done check 2, the EncryptedExtensions case of
`Tls.SentHandshakeEventOk` with `serverFor := r.serverFor` (RFC 8446
sections 4.1.3, 4.2, 4.2.10, 4.2.11 and 4.3.1, RFC 6066 section 3, RFC 7250
section 4.2, RFC 7301 sections 3.1 and 3.2): when step `n` of a run sends
EncryptedExtensions `ee`, the history's last ClientHello `ch` and last
ServerHello `sh` (not a retry) are those the protocol pairs it with,
`r.serverFor ch` is bound to the history in every handshake environment that
agrees with the engine, and `sh` with `ee` is a reply `Tls.ServerReplyOk`
allows under `r.serverFor ch`: the same policy
`LabeledRun.serverHelloEventOk` gives the ServerHello. -/
theorem LabeledRun.encryptedExtensionsEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {ee : List Extension}
    (input : SendsEncryptedExtensions (r.inputs n) ee) :
    ∃ ch sh, (Tls.historyClientHellos (hist (r.trace n))).getLast? = some ch ∧
      (Tls.historyServerHellos (hist (r.trace n))).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      (∀ env, EngineEnvironment w k cfg env → (r.serverFor ch).Bound env (hist (r.trace n)) ch) ∧
      Tls.ServerReplyOk (r.serverFor ch) (Tls.historyRetry (hist (r.trace n))) ch
        (.hello sh ee) := by
  have shape : (r.states n).failed = false → Shape (r.states n) := fun f => ((r.replays n).2 f).2.1
  obtain ⟨_, ⟨_, order⟩, _⟩ := (r.step n).encryptedExtensionsChecked input shape
  have server := (nextPhase_encryptedExtensions order).1
  obtain ⟨m, sh, ch, _, _, a, lastM, last, lastSh, notRetry, bound, reply⟩ :=
    r.encryptedExtensionsReplyOk pskLimits input
  have hr : sh.random ≠ w.retryRandom := by
    rw [r.supported.retryRandom]; exact notRetry
  have eq := r.serverFor_eq pskLimits server a lastM
  simp only [answerSel, hr, ite_false] at eq
  exact ⟨ch, sh, last, lastSh, notRetry, fun env agrees => eq ▸ bound env agrees, eq ▸ reply⟩

#print axioms LabeledRun.encryptedExtensionsEventOk

end TlsEngine
