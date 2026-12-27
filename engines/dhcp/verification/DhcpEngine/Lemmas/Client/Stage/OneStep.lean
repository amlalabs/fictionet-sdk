import DhcpEngine.Lemmas.Client.Run.Top

/-! # A stage that is one step

Most own stages of a call (a probe result, a command) and most pump rounds
are one step of the run: the stage's event, from the client's state before
read through `stateOf`, to its state after. This module proves, once, the
parts of `StageConcl` and `StepOk` such a step meets whatever the code did:

* `stepsOf_one`: the steps of the stage are that one step (`oneStep`);
* `lastXid_one`, `retryContext_one` and its cases: the run-level 'xid' and
  retransmission context after the step, from those before;
* `stepOk_one`: `StepOk` of the step at the end of the run, from the step's
  own facts (`ClientStepOk`, the session facts, `XidMust`) and the part of
  `ClientRetryDeadlineMust` that is about the event; the link to the step
  before and the deadlines come from `Inv`;
* `stageConcl_one`: `StageConcl` from `Inv` after the step and `stepOk_one`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

/-! ## Run-level reading of one more step -/

/-- The last picked 'xid' after one more step. -/
theorem lastXid_one (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.lastXid (pre ++ [r]) =
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else Dhcp.lastXid pre) := by
  simp only [Dhcp.lastXid, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- One step that picks no 'xid' and is no start keeps the last picked
'xid'. -/
theorem lastXid_one_keep (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hs : r.e.isStart = false) (ho : ∀ x ∈ r.out, x.1.picksXid = false) :
    Dhcp.lastXid (pre ++ [r]) = Dhcp.lastXid pre := by
  rw [lastXid_one, List.filter_eq_nil_iff.2 (fun x hx => by simp [ho x hx]), hs]
  rfl

/-- One step whose only message picks an 'xid' leaves that 'xid' last. -/
theorem lastXid_one_send (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (x : Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) (hout : r.out = [x])
    (hp : x.1.picksXid = true) :
    Dhcp.lastXid (pre ++ [r]) = some x.2.1.xid := by
  rw [lastXid_one, hout]
  simp [hp]

/-- A start that sends nothing leaves no picked 'xid'. -/
theorem lastXid_one_start (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hs : r.e.isStart = true) (hout : r.out = []) :
    Dhcp.lastXid (pre ++ [r]) = none := by
  rw [lastXid_one, hout, hs]
  rfl

/-- The retransmission context after one more step. -/
theorem retryContext_one (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.clientRetryContext (pre ++ [r]) =
      if !r.s'.retryWaiting then none
      else if r.out.isEmpty then Dhcp.clientRetryContext pre
      else if r.e.isRetransmit then
        match Dhcp.clientRetryContext pre with
        | some (start, count, _) => some (start, count + 1, r.e.time)
        | none => some (pre.length, 0, r.e.time)
      else some (pre.length, 0, r.e.time) := by
  conv_lhs => rw [Dhcp.clientRetryContext, List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

/-- A step into a state that waits for nothing leaves no context. -/
theorem retryContext_one_idle (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (h : r.s'.retryWaiting = false) : Dhcp.clientRetryContext (pre ++ [r]) = none := by
  rw [retryContext_one, h]
  rfl

/-- A first send of an exchange, into a waiting state, starts its context at
the step. -/
theorem retryContext_one_fresh (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hw : r.s'.retryWaiting = true) (ho : r.out ≠ []) (hr : r.e.isRetransmit = false) :
    Dhcp.clientRetryContext (pre ++ [r]) = some (pre.length, 0, r.e.time) := by
  rw [retryContext_one, hw, hr]
  have : r.out.isEmpty = false := by
    cases h : r.out with
    | nil => exact absurd h ho
    | cons _ _ => rfl
  simp [this]

/-- The start index of an outstanding exchange is a step of the run. -/
theorem retryContext_start_lt (pre : List Dhcp.ClientRunStep) (start count sent : Nat)
    (h : Dhcp.clientRetryContext pre = some (start, count, sent)) : start < pre.length := by
  induction pre using List.reverseRecOn generalizing start count sent with
  | nil => simp [Dhcp.clientRetryContext] at h
  | append_singleton pre r ih =>
    rw [retryContext_one] at h
    rw [List.length_append, List.length_singleton]
    split at h
    · cases h
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · split at h
      · rename_i st ct _ hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact Nat.lt_succ_of_lt (ih _ _ _ hc)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

section One

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The step a stage with event `e` is, and the ghost after it
(`stepsOf` on that stage alone). -/
noncomputable def oneStep (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT)) (e : Dhcp.ClientEvent) :
    Dhcp.ClientRunStep × Ghost :=
  let s := stateOf asRef inst st.before g
  let out := outsOf st.before.config (valsOf inst st.before) s e (sendsIn st.before st.after)
  let g' := ghostNext g s e st.after out
  (⟨s, e, stateOf asRef inst st.after g', out⟩, g')

/-- The steps of a stage with event `e` are its one step. -/
theorem stepsOf_one (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (e : Dhcp.ClientEvent) (h : st.event = some e) :
    stepsOf asRef inst g [st] =
      ([((oneStep asRef inst g st e).1, st)], (oneStep asRef inst g st e).2) := by
  simp [stepsOf, h, oneStep]

/-- The 'xid' word of the step just added is the entropy word at the index
the stage started from. -/
theorem srcOf_xid_last (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT)) :
    (srcOf EInst entropy (T ++ [(r, st)])).xid T.length =
      wordAt EInst entropy st.before.entropy_index := by
  simp [srcOf]

/-- The last step of a nonempty run. -/
theorem getLast_map_eq {X : Type} (T : List (Dhcp.ClientRunStep × X)) (j : Nat)
    (hj : j < T.length) (hjT : j + 1 = T.length) :
    (T.map (·.1)).getLast? = some T[j].1 := by
  rw [List.getLast?_eq_getElem?, List.length_map]
  have : T.length - 1 = j := by omega
  rw [this, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- `StepOk` of a step added at the end of the run, from the client `c`
the stage started from (with `Inv`): the step starts in `c`'s state at
`c`'s clock; the facts about the step itself are hypotheses, and the rest
(`ClientRetryDeadlineMust` up to the event's own part, the first step, the
link to the step before with its deadlines) follows from `Inv`. -/
theorem stepOk_one (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hs : r.s = stateOf asRef inst c g) (ht : r.e.time = c.now.val)
    (hbefore : st.before = c)
    (hstep : Dhcp.ClientStepOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
      (config.known_server.map ofU32) r.s r.e r.s' r.out)
    (hsess : ∀ x ∈ r.out, SessionFacts (sessionCid config vals) (sessionPrl config vals) x.2.1)
    (hxid : Dhcp.XidMust id (wordAt EInst entropy c.entropy_index) (Dhcp.lastXid (T.map (·.1))) r)
    (hstart : T = [] → r.e.isStart = true)
    (hrt : r.e.isRetransmit = false) (hgu : ∀ t, r.e ≠ .giveUp t)
    (hend : r.e.isStart = true ∨ r.s.retryWaiting = false ∨ r.s'.retryWaiting = false ∨
      r.s'.phase ≠ r.s.phase) :
    StepOk EInst config vals entropy (T ++ [(r, st)]) T.length (by simp) := by
  have hget : (T ++ [(r, st)])[T.length]'(by simp) = (r, st) := by simp
  have htake : ((T ++ [(r, st)]).map (·.1)).take T.length = T.map (·.1) := by
    rw [take_map_append T [(r, st)] T.length le_rfl,
      List.take_of_length_le (by rw [List.length_map])]
  refine { step := ?_, session := ?_, xid := ?_, retry := ?_, head := ?_, link := ?_ }
  · rw [hget]; exact hstep
  · rw [hget]; exact hsess
  · rw [hget, htake, srcOf_xid_last EInst entropy T r st, hbefore]; exact hxid
  · rw [hget, htake]
    unfold Dhcp.ClientRetryDeadlineMust
    cases hctx : Dhcp.clientRetryContext (T.map (·.1)) with
    | none => trivial
    | some x =>
      obtain ⟨start, count, sent⟩ := x
      dsimp only
      intro hw
      have hctx' : Dhcp.clientRetryContext ((T.map (·.1)).take T.length) =
          some (start, count, sent) := by
        rw [List.take_of_length_le (by rw [List.length_map])]; exact hctx
      rw [srcOf_jitter_ctx EInst entropy T [(r, st)] T.length le_rfl start count sent hctx']
      have hne : T ≠ [] := by
        intro h; subst h; simp [Dhcp.clientRetryContext] at hctx
      obtain ⟨j, hj, hjT⟩ : ∃ j, j < T.length ∧ j + 1 = T.length :=
        ⟨T.length - 1, by
          have := List.length_pos_of_ne_nil hne; omega, by
          have := List.length_pos_of_ne_nil hne; omega⟩
      have hlast := getLast_map_eq T j hj hjT
      obtain ⟨hs', -⟩ := hinv.last_state T[j].1 hlast
      obtain ⟨-, -, hdw⟩ := hinv.due T[j].1 hlast
      have hw' : T[j].1.s'.retryWaiting = true := by rw [hs', ← hs]; exact hw
      have hle := hdw hw' start count sent hctx
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ht]; exact hle
      · intro h; rw [hrt] at h; cases h
      · intro h; exact absurd h (hgu _)
      intro _
      rcases hend with h | h | h | h
      · exact Or.inr (Or.inl h)
      · rw [hw] at h; cases h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · intro h0
    have hT : T = [] := List.eq_nil_of_length_eq_zero h0
    obtain ⟨hph, hl, -, -⟩ := hinv.start hT
    rw [hget]
    refine ⟨hstart hT, ?_, ?_⟩
    · rw [hs]; simp [stateOf, hl]
    · rw [hs]; left; simp [stateOf, hph, phaseOf]
  · intro j hj hjT
    rw [hget]
    have hjT' : j < T.length := by simp at hj; omega
    rw [List.getElem_append_left hjT']
    have hlast := getLast_map_eq T j hjT' hjT
    obtain ⟨hs', hle⟩ := hinv.last_state T[j].1 hlast
    obtain ⟨hdl, -, -⟩ := hinv.due T[j].1 hlast
    refine ⟨by rw [hs', hs], ?_, by rw [ht]; exact hle⟩
    intro l hl
    rw [hs, ← hs'] at hl
    obtain ⟨h1, h2, h3⟩ := hdl l hl
    refine ⟨fun t hp ht1 => ?_, fun t hp ht2 => ?_, fun t hp ht3 => ?_⟩
    · rw [hs, ← hs'] at hp; rw [ht]; exact h1 hp t ht1
    · rw [hs, ← hs'] at hp; rw [ht]; exact h2 hp t ht2
    · rw [hs, ← hs'] at hp; rw [ht]; exact h3 hp t ht3

/-- `StageConcl` of a stage that is one step, from `Inv` after the step and
`StepOk` of the step. -/
theorem stageConcl_one (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (st : Stage (Client B M V D W S OFFERS OUT)) (e : Dhcp.ClientEvent) (h : st.event = some e)
    (hinv : Inv asRef inst EInst config vals entropy st.after (oneStep asRef inst g st e).2
      (T ++ [((oneStep asRef inst g st e).1, st)]))
    (hok : StepOk EInst config vals entropy (T ++ [((oneStep asRef inst g st e).1, st)])
      T.length (by simp)) :
    StageConcl asRef inst EInst config vals entropy g T st := by
  unfold StageConcl
  rw [stepsOf_one asRef inst g st e h]
  refine ⟨hinv, fun i hi hle => ?_⟩
  have : i = T.length := by simp at hi; omega
  subst this
  exact hok

/-- The queue holds the items `itemsOf` reads. -/
theorem itemsOf_of_holds {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N)
    (xs : List T) (h : QueueProofs.Holds q xs) : itemsOf q = xs := by
  obtain ⟨hlen, -, -, hslot⟩ := h
  unfold itemsOf
  rw [hlen]
  have hk : ∀ k ∈ List.range xs.length,
      (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join = xs[k]? := by
    intro k hk
    have hk' := List.mem_range.1 hk
    rw [hslot k hk', List.getElem?_eq_getElem hk']
    rfl
  rw [List.filterMap_congr hk]
  clear hk hlen hslot
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Function.comp_def]
    rw [ih]

/-- The sends of a stage that queued `new` after the items `xs` already
queued. -/
theorem sendsIn_of (c c₁ : Client B M V D W S OFFERS OUT) (xs new : List (Output B))
    (h : QueueProofs.Holds c.outputs xs) (h₁ : QueueProofs.Holds c₁.outputs (xs ++ new)) :
    sendsIn c c₁ = new.filterMap fun o => match o with
      | .Send s => some s
      | _ => none := by
  unfold sendsIn
  rw [itemsOf_of_holds _ _ h, itemsOf_of_holds _ _ h₁, List.drop_left]
  congr 1

end One

end DhcpClientView
