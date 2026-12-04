import DhcpEngine.Lemmas.Client.Run.Top

/-! # A run grown by one step

The stages of the lease timers and of a retransmission each add one step to
the run. This module reads the run-level quantities of a run grown by one
step from the run before and the step: the queue's items (`itemsOf_of_holds`),
the last picked 'xid' (`lastXid_concat`), the outstanding exchange
(`clientRetryContext_concat`), and the draw that times a retransmission whose
context the new step creates (`jitter_last`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

/-- A queue that holds `xs` has `xs` as its items. -/
theorem itemsOf_of_holds {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N)
    (xs : List T) (h : QueueProofs.Holds q xs) : itemsOf q = xs := by
  have hlen : q.len.val = xs.length := h.1
  have hall : ∀ m, m ≤ xs.length →
      (List.range m).filterMap (fun k => (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join) =
        xs.take m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.filterMap_append, ih (by omega), List.take_add_one]
      have hk := h.2.2.2 m (by omega)
      simp [hk, List.getElem?_eq_getElem (show m < xs.length by omega)]
  unfold itemsOf
  rw [hlen, hall xs.length (Nat.le_refl _), List.take_length]

/-- The last picked 'xid' after one more step. -/
theorem lastXid_concat (L : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.lastXid (L ++ [r]) =
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else Dhcp.lastXid L) := by
  simp only [Dhcp.lastXid, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- How one step at index `i` moves the outstanding exchange
(`Dhcp.clientRetryContext`). -/
def ctxStep (ctx : Option (Nat × Nat × Nat)) (r : Dhcp.ClientRunStep) (i : Nat) :
    Option (Nat × Nat × Nat) :=
  if !r.s'.retryWaiting then none
  else if r.out.isEmpty then ctx
  else if r.e.isRetransmit then
    match ctx with
    | some (start, count, _) => some (start, count + 1, r.e.time)
    | none => some (i, 0, r.e.time)
  else some (i, 0, r.e.time)

/-- The outstanding exchange after one more step. -/
theorem clientRetryContext_concat (L : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep) :
    Dhcp.clientRetryContext (L ++ [r]) = ctxStep (Dhcp.clientRetryContext L) r L.length := by
  unfold Dhcp.clientRetryContext
  rw [List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rfl

/-- An exchange starts at a step of the run. -/
theorem ctx_start_lt (L : List Dhcp.ClientRunStep) (start count sent : Nat)
    (h : Dhcp.clientRetryContext L = some (start, count, sent)) : start < L.length := by
  induction L using List.reverseRecOn generalizing start count sent with
  | nil => cases h
  | append_singleton L r ih =>
    rw [clientRetryContext_concat] at h
    rw [List.length_append, List.length_singleton]
    unfold ctxStep at h
    split at h
    · cases h
    · split at h
      · exact Nat.lt_succ_of_lt (ih _ _ _ h)
      · split at h
        · split at h
          · rename_i x st c t hx
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact Nat.lt_succ_of_lt (ih _ _ _ hx)
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega

/-- The context after a prefix of the run, of the exchange still
outstanding at the end, has counted no more retransmissions than at the
end. -/
theorem ctx_count_le (L : List Dhcp.ClientRunStep) (j start k count sent sent' : Nat)
    (hj : j < L.length)
    (hpre : Dhcp.clientRetryContext (L.take (j + 1)) = some (start, k, sent'))
    (h : Dhcp.clientRetryContext L = some (start, count, sent)) : k ≤ count := by
  induction L using List.reverseRecOn generalizing count sent with
  | nil => cases hj
  | append_singleton L r ih =>
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjL : j = L.length
    · subst hjL
      rw [List.take_of_length_le (by simp)] at hpre
      rw [hpre] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · have hjL' : j < L.length := by omega
      rw [List.take_append_of_le_length (by omega)] at hpre
      have hst : start ≤ j := by
        have := ctx_start_lt _ _ _ _ hpre
        rw [List.length_take] at this
        omega
      rw [clientRetryContext_concat] at h
      unfold ctxStep at h
      split at h
      · cases h
      · split at h
        · exact ih count sent hjL' hpre h
        · split at h
          · split at h
            · rename_i x st c t hx
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              have := ih c t hjL' hpre hx
              omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            omega

section Src

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The draw of an exchange context that the last step of the run first
reaches is the last draw that step takes. -/
theorem jitter_last (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (start count sent : Nat)
    (hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) = some (start, count, sent))
    (hnew : ∀ j < T.length, contextAt (T.map (·.1)) j ≠ some (start, count)) :
    (srcOf EInst entropy (T ++ [(r, st)])).jitter start count =
      drawAt EInst entropy (st.after.entropy_index.val - 1) := by
  have hfind : (List.range (T ++ [(r, st)]).length).find?
      (fun j => contextAt ((T ++ [(r, st)]).map (·.1)) j == some (start, count)) =
        some T.length := by
    rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
    have hnone : (List.range T.length).find?
        (fun j => contextAt ((T ++ [(r, st)]).map (·.1)) j == some (start, count)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      have hjT := List.mem_range.1 hj
      rw [contextAt_append T [(r, st)] j hjT]
      simpa using hnew j hjT
    rw [hnone]
    have hlast : contextAt ((T ++ [(r, st)]).map (·.1)) T.length = some (start, count) := by
      unfold contextAt
      rw [List.take_of_length_le (by simp), hctx]
      rfl
    simp only [List.map_append, List.map_cons, List.map_nil] at hlast
    simp [hlast]
  simp only [srcOf]
  rw [hfind]
  simp

/-- A context the last step creates afresh (its start is that step) was
reached by no earlier step. -/
theorem fresh_ctx (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (count : Nat) : ∀ j < T.length, contextAt (T.map (·.1)) j ≠ some (T.length, count) := by
  intro j hj h
  unfold contextAt at h
  cases hc : Dhcp.clientRetryContext ((T.map (·.1)).take (j + 1)) with
  | none => rw [hc] at h; cases h
  | some x =>
    rw [hc] at h
    obtain ⟨a, b, t⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := ctx_start_lt _ _ _ _ hc
    simp only [List.length_take, List.length_map] at this
    omega

/-- A context one retransmission past the one outstanding at the end of the
run was reached by no earlier step. -/
theorem next_ctx (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (start count sent : Nat)
    (h : Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent)) :
    ∀ j < T.length, contextAt (T.map (·.1)) j ≠ some (start, count + 1) := by
  intro j hj hc
  unfold contextAt at hc
  cases hx : Dhcp.clientRetryContext ((T.map (·.1)).take (j + 1)) with
  | none => rw [hx] at hc; cases hc
  | some x =>
    rw [hx] at hc
    obtain ⟨a, b, t⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have := ctx_count_le (T.map (·.1)) j a (count + 1) count sent t (by simpa using hj) hx h
    omega

/-- A stage that queued one send after the outputs held before sent that
send. -/
theorem sendsIn_one (c c₁ : Client B M V D W S OFFERS OUT) (xs : List (Output B)) (send : Send)
    (h0 : QueueProofs.Holds c.outputs xs) (h1 : QueueProofs.Holds c₁.outputs (xs ++ [.Send send])) :
    sendsIn c c₁ = [send] := by
  unfold sendsIn
  rw [itemsOf_of_holds _ _ h0, itemsOf_of_holds _ _ h1, List.drop_left]
  rfl

/-- The values arena read through `valsOf`. -/
theorem valsOf_eq (c : Client B M V D W S OFFERS OUT) (vals : Slice U8)
    (h : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok vals) :
    valsOf inst c = vals := by
  unfold valsOf
  rw [h, Result.match.ok]

/-- The steps of one stage that is an RFC event. -/
theorem stepsOf_one (g : Ghost) (c c₁ : Client B M V D W S OFFERS OUT) (e : Dhcp.ClientEvent) :
    stepsOf asRef inst g [⟨c, some e, c₁⟩] =
      let s := stateOf asRef inst c g
      let out := outsOf c.config (valsOf inst c) s e (sendsIn c c₁)
      let g' := ghostNext g s e c₁ out
      ([(⟨s, e, stateOf asRef inst c₁ g', out⟩, ⟨c, some e, c₁⟩)], g') := by
  simp [stepsOf]

end Src

end DhcpClientStageRenew
