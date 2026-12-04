import DhcpEngine.Lemmas.Client.Stage.Start.Code

/-! # One more step of a client run

The run-level facts a stage that is one RFC step needs: the queue's items
read back from `QueueProofs.Holds`, the outstanding exchange
(`Dhcp.clientRetryContext`) and the last picked 'xid' (`Dhcp.lastXid`)
after one more step, the draw `srcOf` names for an exchange that step
starts, and `stepsOf` of a stage with and without an RFC event. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

/-! ## The output queue -/

theorem filterMap_range_take {T : Type} (ys : List T) :
    ∀ n, n ≤ ys.length → (List.range n).filterMap (fun k => ys[k]?) = ys.take n
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.filterMap_append, filterMap_range_take ys n (by omega),
      List.take_add_one]
    simp [List.getElem?_eq_getElem (by omega : n < ys.length)]

/-- The items of a queue holding `ys` are `ys`. -/
theorem itemsOf_of_holds {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N)
    (ys : List T) (h : QueueProofs.Holds q ys) : itemsOf q = ys := by
  obtain ⟨hlen, _, _, hslot⟩ := h
  unfold itemsOf
  rw [hlen]
  have hc : ∀ k ∈ List.range ys.length,
      (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join = ys[k]? := by
    intro k hk
    have hk' := List.mem_range.1 hk
    rw [hslot k hk', List.getElem?_eq_getElem hk']
    rfl
  rw [List.filterMap_congr hc, filterMap_range_take ys ys.length le_rfl, List.take_length]

/-! ## The outstanding exchange and the last 'xid' after one more step -/

/-- The step `Dhcp.clientRetryContext` takes on the step `r` at index `i`. -/
def ctxStep (ctx : Option (Nat × Nat × Nat)) (r : Dhcp.ClientRunStep) (i : Nat) :
    Option (Nat × Nat × Nat) :=
  if !r.s'.retryWaiting then none
  else if r.out.isEmpty then ctx
  else if r.e.isRetransmit then
    match ctx with
    | some (start, count, _) => some (start, count + 1, r.e.time)
    | none => some (i, 0, r.e.time)
  else some (i, 0, r.e.time)

theorem ctx_append (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.clientRetryContext (pre ++ [r]) =
      ctxStep (Dhcp.clientRetryContext pre) r pre.length := by
  unfold Dhcp.clientRetryContext
  rw [List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

/-- An exchange's start is a step of the run so far. -/
theorem ctx_start_lt (pre : List Dhcp.ClientRunStep) :
    ∀ s k t, Dhcp.clientRetryContext pre = some (s, k, t) → s < pre.length := by
  induction pre using List.reverseRecOn with
  | nil => intro s k t h; cases h
  | append_singleton pre r ih =>
    intro s k t h
    rw [ctx_append] at h
    rw [List.length_append, List.length_singleton]
    unfold ctxStep at h
    split at h
    · cases h
    · split at h
      · have := ih s k t h; omega
      · split at h
        · split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            have := ih _ _ _ hc; omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega

/-- A step a client waits after, that sends and is no retransmission,
starts an exchange. -/
theorem ctx_new (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hw : r.s'.retryWaiting = true) (ho : r.out.isEmpty = false)
    (hr : r.e.isRetransmit = false) :
    Dhcp.clientRetryContext (pre ++ [r]) = some (pre.length, 0, r.e.time) := by
  rw [ctx_append]; unfold ctxStep; simp [hw, ho, hr]

/-- A step a client does not wait after ends the exchange. -/
theorem ctx_none (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hw : r.s'.retryWaiting = false) :
    Dhcp.clientRetryContext (pre ++ [r]) = none := by
  rw [ctx_append]; unfold ctxStep; simp [hw]

/-- A step a client waits after, sending nothing, keeps the exchange. -/
theorem ctx_keep (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hw : r.s'.retryWaiting = true) (ho : r.out = []) :
    Dhcp.clientRetryContext (pre ++ [r]) = Dhcp.clientRetryContext pre := by
  rw [ctx_append]; unfold ctxStep; simp [hw, ho]

theorem lastXid_append (pre : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.lastXid (pre ++ [r]) =
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else Dhcp.lastXid pre) := by
  unfold Dhcp.lastXid
  rw [List.foldl_append]
  rfl

/-! ## The draw of an exchange a step starts -/

section Src

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The context after the first `j + 1` steps names a start at most `j`. -/
theorem contextAt_start_le {X : Type} (T : List (Dhcp.ClientRunStep × X)) (j s k : Nat)
    (h : contextAt (T.map (·.1)) j = some (s, k)) : s ≤ j := by
  unfold contextAt at h
  cases hc : Dhcp.clientRetryContext ((T.map (·.1)).take (j + 1)) with
  | none => rw [hc] at h; cases h
  | some x =>
    obtain ⟨s', k', t'⟩ := x
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := ctx_start_lt _ s' k' t' hc
    rw [List.length_take] at this
    omega

/-- The exchange the last step of `T ++ [x]` starts is timed by that step's
last draw. -/
theorem jitter_new (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (x : Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)) (t : Nat)
    (hctx : Dhcp.clientRetryContext ((T ++ [x]).map (·.1)) = some (T.length, 0, t)) :
    (srcOf EInst entropy (T ++ [x])).jitter T.length 0 =
      drawAt EInst entropy (x.2.after.entropy_index.val - 1) := by
  have hfind : (List.range (T ++ [x]).length).find?
      (fun j => contextAt ((T ++ [x]).map (·.1)) j == some (T.length, 0)) = some T.length := by
    rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
    have hnone : (List.range T.length).find?
        (fun j => contextAt ((T ++ [x]).map (·.1)) j == some (T.length, 0)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      have hj' := List.mem_range.1 hj
      intro hc
      have hc' : contextAt ((T ++ [x]).map (·.1)) j = some (T.length, 0) := by
        simpa using hc
      have := contextAt_start_le (T ++ [x]) j T.length 0 hc'
      omega
    rw [hnone]
    have hlast : contextAt ((T ++ [x]).map (·.1)) T.length = some (T.length, 0) := by
      unfold contextAt
      rw [List.take_of_length_le (by simp), hctx]
      rfl
    simp [-List.map_append, hlast]
  simp only [srcOf]
  rw [hfind]
  simp

/-- The first `T.length` steps of `T ++ U` are `T`'s. -/
theorem take_map_snoc {X : Type} (T U : List (Dhcp.ClientRunStep × X)) :
    ((T ++ U).map (·.1)).take T.length = T.map (·.1) := by
  rw [List.map_append, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- `StepOk` of the last step `r` of `T ++ [(r, st)]`, from the step's own
facts. -/
theorem stepOk_snoc (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hi : T.length < (T ++ [(r, st)]).length)
    (hstep : Dhcp.ClientStepOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
      (config.known_server.map ofU32) r.s r.e r.s' r.out)
    (hses : ∀ x ∈ r.out, SessionFacts (sessionCid config vals) (sessionPrl config vals) x.2.1)
    (hxid : Dhcp.XidMust id ((srcOf EInst entropy (T ++ [(r, st)])).xid T.length)
      (Dhcp.lastXid (T.map (·.1))) r)
    (hretry : Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ [(r, st)])) pol
      (T.map (·.1)) r)
    (hhead : T.length = 0 → r.e.isStart = true ∧ r.s.lease = none ∧
      (r.s.phase = .init ∨ r.s.phase = .initReboot))
    (hlink : ∀ j (hj : j < T.length), j + 1 = T.length →
      T[j].1.s' = r.s ∧ Dhcp.ClientDeadlineMust T[j].1.e.time r ∧ T[j].1.e.time ≤ r.e.time) :
    StepOk EInst config vals entropy (T ++ [(r, st)]) T.length hi := by
  have hget : (T ++ [(r, st)])[T.length]'hi = (r, st) := by simp
  refine { step := ?_, session := ?_, xid := ?_, retry := ?_, head := ?_, link := ?_ }
  · rw [hget]; exact hstep
  · rw [hget]; exact hses
  · rw [hget, take_map_snoc]; exact hxid
  · rw [hget, take_map_snoc]; exact hretry
  · rw [hget]; exact hhead
  · intro j hj hji
    have hjT : j < T.length := by omega
    rw [hget, List.getElem_append_left hjT]
    exact hlink j hjT hji

end Src

/-! ## `stepsOf` of one stage -/

section Steps

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (inst : Memory M V D W S)

/-- A stage with an RFC event is one step. -/
theorem stepsOf_some (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (e : Dhcp.ClientEvent) (he : st.event = some e) :
    stepsOf asRef inst g [st] =
      ([(⟨stateOf asRef inst st.before g, e,
          stateOf asRef inst st.after
            (ghostNext g (stateOf asRef inst st.before g) e st.after
              (outsOf st.before.config (valsOf inst st.before) (stateOf asRef inst st.before g) e
                (sendsIn st.before st.after))),
          outsOf st.before.config (valsOf inst st.before) (stateOf asRef inst st.before g) e
            (sendsIn st.before st.after)⟩, st)],
        ghostNext g (stateOf asRef inst st.before g) e st.after
          (outsOf st.before.config (valsOf inst st.before) (stateOf asRef inst st.before g) e
            (sendsIn st.before st.after))) := by
  simp only [stepsOf, he]

/-- A stage from `c` to `c₁` with the RFC event `e` is one step. -/
theorem stepsOf_mk (g : Ghost) (c c₁ : Client B M V D W S OFFERS OUT) (e : Dhcp.ClientEvent) :
    stepsOf asRef inst g [⟨c, some e, c₁⟩] =
      ([(⟨stateOf asRef inst c g, e,
          stateOf asRef inst c₁
            (ghostNext g (stateOf asRef inst c g) e c₁
              (outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c c₁))),
          outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c c₁)⟩,
          ⟨c, some e, c₁⟩)],
        ghostNext g (stateOf asRef inst c g) e c₁
          (outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c c₁))) := rfl

/-- A stage with no RFC event is no step. -/
theorem stepsOf_none (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (he : st.event = none) : stepsOf asRef inst g [st] = ([], g) := by
  simp only [stepsOf, he]

end Steps

end DhcpClientStart
