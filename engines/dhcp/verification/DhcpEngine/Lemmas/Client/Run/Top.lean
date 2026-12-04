import DhcpEngine.Effect.Client.Fire
import DhcpEngine.Lemmas.Client.Run.Step
import DhcpEngine.Lemmas.Client.Random
import DhcpEngine.Lemmas.Client.Encode.Send

/-! # A DHCP client run read whole

The random words of a run (`srcOf`) are read from the run itself, so each
stage proves its steps against the words of the run so far. This module
shows that the words a step uses do not change when the run grows: the
'xid' word of an earlier step, and the draw of an exchange that has already
started (`srcOf_xid_append`, `srcOf_jitter_append`). So `StepOk` and
`DueBy` carry over to every longer run (`stepOk_append`, `dueBy_prefix`),
and a run whose every step meets `StepOk` is one `Dhcp.ClientRunOk` allows
(`runOk_of_stepOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

/-- `List.find?` reads its predicate only on the members of the list. -/
theorem find?_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The exchange context after the first `j + 1` steps is read from those
steps alone. -/
theorem contextAt_append {X : Type} (T U : List (Dhcp.ClientRunStep × X)) (j : Nat)
    (hj : j < T.length) :
    contextAt ((T ++ U).map (·.1)) j = contextAt (T.map (·.1)) j := by
  unfold contextAt
  rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]

/-- No exchange is outstanding before the first step. -/
theorem clientRetryContext_nil : Dhcp.clientRetryContext [] = none := rfl

section Src

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The 'xid' word of a step of the run so far stays as the run grows. -/
theorem srcOf_xid_append (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : Nat)
    (hi : i < T.length) :
    (srcOf EInst entropy (T ++ U)).xid i = (srcOf EInst entropy T).xid i := by
  simp only [srcOf, List.getElem?_append_left hi]

/-- The draw of an exchange whose context the run so far has reached stays
as the run grows. -/
theorem srcOf_jitter_append (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (start count j : Nat) (hj : j < T.length)
    (hc : contextAt (T.map (·.1)) j = some (start, count)) :
    (srcOf EInst entropy (T ++ U)).jitter start count =
      (srcOf EInst entropy T).jitter start count := by
  obtain ⟨k, hk⟩ : ∃ k, (List.range T.length).find?
      (fun j => contextAt (T.map (·.1)) j == some (start, count)) = some k := by
    cases h : (List.range T.length).find?
        (fun j => contextAt (T.map (·.1)) j == some (start, count)) with
    | none =>
      have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
      simp [hc] at this
    | some k => exact ⟨k, rfl⟩
  have hkT : k < T.length := List.mem_range.1 (List.mem_of_find?_eq_some hk)
  have hk' : (List.range (T ++ U).length).find?
      (fun j => contextAt ((T ++ U).map (·.1)) j == some (start, count)) = some k := by
    rw [List.length_append, List.range_add, List.find?_append,
      find?_congr_mem (List.range T.length) _
        (fun j => contextAt (T.map (·.1)) j == some (start, count))
        (fun x hx => by rw [contextAt_append T U x (List.mem_range.1 hx)]), hk]
    rfl
  simp only [srcOf]
  rw [hk', hk]
  dsimp only
  rw [List.getElem?_append_left hkT]

/-- The draw of the exchange outstanding after the first `i` steps stays as
the run grows. -/
theorem srcOf_jitter_ctx (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (i : Nat) (hi : i ≤ T.length) (start count sent : Nat)
    (hctx : Dhcp.clientRetryContext ((T.map (·.1)).take i) = some (start, count, sent)) :
    (srcOf EInst entropy (T ++ U)).jitter start count =
      (srcOf EInst entropy T).jitter start count := by
  cases i with
  | zero => rw [List.take_zero, clientRetryContext_nil] at hctx; cases hctx
  | succ j =>
    apply srcOf_jitter_append EInst entropy T U start count j (by omega)
    unfold contextAt
    rw [hctx]
    rfl

/-- `Dhcp.ClientRetryDeadlineMust` of a step stays as the run grows. -/
theorem retry_must_append (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (i : Nat) (hi : i ≤ T.length) (r : Dhcp.ClientRunStep)
    (h : Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy T) pol ((T.map (·.1)).take i) r) :
    Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ U)) pol ((T.map (·.1)).take i) r := by
  unfold Dhcp.ClientRetryDeadlineMust at h ⊢
  cases hctx : Dhcp.clientRetryContext ((T.map (·.1)).take i) with
  | none => trivial
  | some x =>
    obtain ⟨start, count, sent⟩ := x
    rw [hctx] at h
    dsimp only at h ⊢
    rw [srcOf_jitter_ctx EInst entropy T U i hi start count sent hctx]
    exact h

/-- The first `i` steps of a longer run are the first `i` of the run so far. -/
theorem take_map_append {X : Type} (T U : List (Dhcp.ClientRunStep × X)) (i : Nat)
    (hi : i ≤ T.length) :
    ((T ++ U).map (·.1)).take i = (T.map (·.1)).take i := by
  rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]

/-- `DueBy` after a part `P` of the run so far stays as the run grows. -/
theorem dueBy_prefix (entropy : E)
    (P Q U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (now : Nat)
    (h : DueBy (srcOf EInst entropy (P ++ Q)) (P.map (·.1)) now) :
    DueBy (srcOf EInst entropy (P ++ Q ++ U)) (P.map (·.1)) now := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := h r hr
  refine ⟨h1, h2, fun hw start count sent hctx => ?_⟩
  have hctx' : Dhcp.clientRetryContext (((P ++ Q).map (·.1)).take P.length) =
      some (start, count, sent) := by
    rw [take_map_append P Q P.length le_rfl, List.take_of_length_le (by rw [List.length_map])]
    exact hctx
  rw [srcOf_jitter_ctx EInst entropy (P ++ Q) U P.length (by rw [List.length_append]; omega)
    start count sent hctx']
  exact h3 hw start count sent hctx

/-- `StepOk` of a step stays as the run grows. -/
theorem stepOk_append (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : Nat)
    (hi : i < T.length) (h : StepOk EInst config vals entropy T i hi) :
    StepOk EInst config vals entropy (T ++ U) i
      (by rw [List.length_append]; omega) := by
  have he : (T ++ U)[i]'(by rw [List.length_append]; omega) = T[i] :=
    List.getElem_append_left hi
  have htake := take_map_append T U i (Nat.le_of_lt hi)
  refine { step := ?_, session := ?_, xid := ?_, retry := ?_, head := ?_, link := ?_ }
  · rw [he]; exact h.step
  · rw [he]; exact h.session
  · rw [he, htake, srcOf_xid_append EInst entropy T U i hi]; exact h.xid
  · rw [he, htake]
    exact retry_must_append EInst entropy T U i (Nat.le_of_lt hi) _ h.retry
  · rw [he]; exact h.head
  · intro j hj hji
    have hjT : j < T.length := by omega
    rw [he, List.getElem_append_left hjT]
    exact h.link j hjT hji

/-- A run whose every step meets `StepOk` is one `Dhcp.ClientRunOk` allows,
with the run's own random words. -/
theorem runOk_of_stepOk (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (F : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (h : ∀ i (hi : i < F.length), StepOk EInst config vals entropy F i hi) :
    Dhcp.ClientRunOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
      (config.known_server.map ofU32) (srcOf EInst entropy F) pol id (F.map (·.1)) := by
  have hstep : ∀ r ∈ F.map (·.1), ∃ i, ∃ hi : i < F.length, F[i].1 = r := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact ⟨i, hi, rfl⟩
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    cases F with
    | nil => cases hr
    | cons a F' =>
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hr
      subst hr
      exact (h 0 (by simp)).head rfl
  · intro i hi
    rw [List.length_map] at hi
    have hl := (h (i + 1) hi).link i (by omega) rfl
    simp only [List.getElem_map]
    exact ⟨hl.1, hl.2.1⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := hstep r hr
    exact (h i hi).step
  · apply session_must_of (sessionCid config vals) (sessionPrl config vals)
    intro m hm
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    obtain ⟨i, hi, rfl⟩ := hstep r hr
    exact (h i hi).session x hx
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    exact ((h (i + 1) hi).link i (by omega) rfl).2.2
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    exact (h i hi).xid
  · intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    exact (h i hi).retry

end Src

/-! # The DHCP client's top theorem from its stage contracts

`meets_rfc_of` proves `DhcpClientView.MeetsRfc` from `StageContracts`: a
run of `Client.step` from `Client.new` keeps `Inv` at every stage boundary,
every step of its trace meets `StepOk`, so the trace is one
`Dhcp.ClientRunOk` allows (`runOk_of_stepOk`); after every call the pump
has nothing left to fire, so no deadline is overdue (`IdleOk`). The pieces:
`step_spec` (every call has a `CallSpec` cut), `new_spec` (`Client.new`
gives `Inv` before the first step), `pumped_ok` (the pump's rounds),
`call_ok` (one call) and `run_ok` (the first `m` calls). -/


section Top

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.within` passed: every counter is at most `LIMIT`. -/
theorem within_fresh (c : Client B M V D W S OFFERS OUT)
    (h : Client.within asRef cl inst c = ok true) :
    c.now.val ≤ 2 ^ 62 ∧ c.entropy_index.val ≤ 2 ^ 62 ∧ c.tries.val ≤ 2 ^ 62 := by
  rw [DhcpEngineClient.within_spec] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := (UScalar.le_equiv _ _).1 h1
  have e2 := (UScalar.le_equiv _ _).1 h2
  have e3 := (UScalar.le_equiv _ _).1 h3
  rw [DhcpEngineClient.limit_val] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- The steps of a stage list are the steps of its first stage, then the
steps of the rest from the ghost after it. -/
theorem stepsOf_cons (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (rest : List (Stage (Client B M V D W S OFFERS OUT))) :
    stepsOf asRef inst g (st :: rest) =
      ((stepsOf asRef inst g [st]).1 ++ (stepsOf asRef inst (stepsOf asRef inst g [st]).2 rest).1,
        (stepsOf asRef inst (stepsOf asRef inst g [st]).2 rest).2) := by
  cases h : st.event <;> simp [stepsOf, h]

/-- A stage that is no step leaves the run and the ghost as they were. -/
theorem stepsOf_none (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (h : st.event = none) : stepsOf asRef inst g [st] = ([], g) := by
  simp [stepsOf, h]

/-- `StepOk` of every step of a run carries over to a longer run whose new
steps meet it. -/
theorem stepOk_all_append (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hT : ∀ i (hi : i < T.length), StepOk EInst config vals entropy T i hi)
    (hU : ∀ i (hi : i < (T ++ U).length), T.length ≤ i →
      StepOk EInst config vals entropy (T ++ U) i hi) :
    ∀ i (hi : i < (T ++ U).length), StepOk EInst config vals entropy (T ++ U) i hi := by
  intro i hi
  by_cases hlt : i < T.length
  · exact stepOk_append EInst config vals entropy T U i hlt (hT i hlt)
  · exact hU i hi (by omega)

/-- The round contract for the timer `t`. -/
theorem round_of (hc : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (t : Timer) :
    RoundOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst t := by
  cases t with
  | Expire => exact hc.expire
  | CandidateExpire => exact hc.candidateExpire
  | Rebind => exact hc.rebind
  | Renew => exact hc.renew
  | Choose => exact hc.choose hclone
  | Start => exact hc.start
  | Retry => exact hc.retry
  | GiveUp => exact hc.giveUp

/-- The pump's rounds keep `Inv` and `StepOk`, and the pump ends with no
timer to fire when the client it starts from settles within its rounds. -/
theorem pumped_ok (hc : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E) :
    ∀ (fuel : Nat) (c c' : Client B M V D W S OFFERS OUT)
      (rest : List (Stage (Client B M V D W S OFFERS OUT))),
      Pumped asRef cl inst EInst entropy fuel c c' rest →
      ∀ (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))),
        Inv asRef inst EInst config vals entropy c g T →
        (∀ i (hi : i < T.length), StepOk EInst config vals entropy T i hi) →
        Settles asRef cl inst EInst entropy fuel c →
        c.now.val ≤ 2 ^ 62 → c.entropy_index.val + 4 * fuel ≤ 2 ^ 62 + 16 →
        c.tries.val + 4 * fuel ≤ 2 ^ 62 + 16 →
        Inv asRef inst EInst config vals entropy c' (stepsOf asRef inst g rest).2
            (T ++ (stepsOf asRef inst g rest).1) ∧
          (∀ i (hi : i < (T ++ (stepsOf asRef inst g rest).1).length),
            StepOk EInst config vals entropy (T ++ (stepsOf asRef inst g rest).1) i hi) ∧
          Quiet asRef cl inst EInst entropy c' := by
  intro fuel c c' rest hp
  induction hp with
  | spent c =>
    intro g T hinv hT hs _ _ _
    simp only [stepsOf, List.append_nil]
    exact ⟨hinv, hT, hs⟩
  | idle fuel c hf =>
    intro g T hinv hT _ _ _ _
    simp only [stepsOf, List.append_nil]
    exact ⟨hinv, hT, hf⟩
  | fired fuel c c₁ c' rest t ht hf _ ih =>
    intro g T hinv hT hs hnow hei htr
    have hfresh : Fresh c := ⟨hnow, by omega, by omega⟩
    obtain ⟨⟨hinv₁, hnew⟩, hgrow⟩ :=
      round_of asRef cl inst EInst hc hclone t hlaw config vals entropy c c₁ g T hinv hfresh ht hf
    have hs₁ : Settles asRef cl inst EInst entropy fuel c₁ := by
      rcases hs with hq | hall
      · unfold Quiet at hq
        rw [hf] at hq
        simp at hq
      · exact hall t c₁ ht hf
    obtain ⟨hn₁, he₁, ht₁⟩ := hgrow
    have := ih _ _ hinv₁
      (stepOk_all_append EInst config vals entropy T _ hT hnew) hs₁
      (by rw [hn₁]; exact hnow) (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact this

/-- Initial state invariants of a freshly constructed client from `Client.new`. -/
structure NewSpec (config : ClientConfig) (arenas : Arenas M V D W S)
    (c0 : Client B M V D W S OFFERS OUT) : Prop where
  offers_pos : 0 < OFFERS.val
  sound : sound config OUT = ok true
  config_eq : c0.config = config
  arenas_eq : c0.arenas = arenas
  phase : c0.phase = .Stopped
  lease : c0.lease = none
  candidate : c0.candidate = none
  remembered : c0.remembered = none
  offer_count : c0.offer_count = 0#usize
  last_xid : c0.last_xid = none
  queue : QueueProofs.Holds c0.outputs []
  next_at : c0.next_at = none
  chosen : c0.chosen = none
  inform_address : c0.inform_address = none
  known_tried : c0.known_tried = false
  reboot_rejected : c0.reboot_rejected = false
  now : c0.now = 0#u64
  started_at : c0.started_at = 0#u64
  request_at : c0.request_at = 0#u64
  scratch_room : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c0.arenas.scratch = ok sc →
    65507 ≤ sc.val.length

/-- `Client.new` gives a stopped client with an empty queue, the
configuration it checked and the memory it was given. -/
theorem new_spec (config : ClientConfig) (arenas : Arenas M V D W S)
    (c0 : Client B M V D W S OFFERS OUT)
    (h : Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0)) :
    NewSpec inst config arenas c0 := by
  unfold Client.new at h
  split at h
  · simp [Result.ok.injEq] at h
  rename_i hoff
  have hpos : 0 < OFFERS.val := by
    have : OFFERS.val ≠ 0 := fun h0 => hoff (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    omega
  obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
  cases b with
  | false => simp [Result.ok.injEq] at h
  | true =>
  rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
  obtain ⟨defaults, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b1, -, h⟩ := bind_eq_ok _ _ _ h
  cases b1 with
  | false => simp [Result.ok.injEq] at h
  | true =>
  rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
  obtain ⟨s, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨s1, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b2, -, h⟩ := bind_eq_ok _ _ _ h
  cases b2 with
  | false => simp [Result.ok.injEq] at h
  | true =>
  rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
  obtain ⟨b3, -, h⟩ := bind_eq_ok _ _ _ h
  cases b3 with
  | false => simp [Result.ok.injEq] at h
  | true =>
  rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
  obtain ⟨need, hneed, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok _ _ _ h
  by_cases hlt : s2.len < need.scratch_bytes
  · simp [hlt, Result.ok.injEq] at h
  simp only [hlt, ↓reduceIte] at h
  have hroom : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref arenas.scratch = ok sc →
      65507 ≤ sc.val.length := by
    intro sc hsc
    rw [hs2, Result.ok.injEq] at hsc
    subst hsc
    unfold layout at hneed
    rw [Result.ok.injEq] at hneed
    subst hneed
    have h1 : ¬ (s2.len.val < fictionet_proto_dhcp.dhcp.MAX_MESSAGE.val) :=
      fun h' => hlt ((UScalar.lt_equiv _ _).2 h')
    have h2 : fictionet_proto_dhcp.dhcp.MAX_MESSAGE.val = 65507 := by
      simp [fictionet_proto_dhcp.dhcp.MAX_MESSAGE]
    rw [Slice.len_val] at h1
    have h3 : s2.length = s2.val.length := rfl
    omega
  obtain ⟨host_rows, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨i1, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨fallback_mask, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨a, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨q, hq, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨i3, -, h⟩ := bind_eq_ok _ _ _ h
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  obtain ⟨q', hq', hholds⟩ := QueueProofs.new_spec (Output B) OUT
  rw [hq'] at hq
  rw [Result.ok.injEq] at hq; subst hq
  exact {
    offers_pos := hpos
    sound := hb
    config_eq := rfl
    arenas_eq := rfl
    phase := rfl
    lease := rfl
    candidate := rfl
    remembered := rfl
    offer_count := rfl
    last_xid := rfl
    queue := hholds
    next_at := rfl
    chosen := rfl
    inform_address := rfl
    known_tried := rfl
    reboot_rejected := rfl
    now := rfl
    started_at := rfl
    request_at := rfl
    scratch_room := hroom
  }


/-- A stopped client with no lease, no lease under check and nothing to
retransmit has no timer due. -/
theorem stopped_timer_none (c : Client B M V D W S OFFERS OUT) (hp : c.phase = .Stopped)
    (hl : c.lease = none) (hc : c.candidate = none) (hn : c.next_at = none) :
    Client.timer asRef cl inst c = ok none := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [DhcpEngineClient.reached_spec, hn]
  simp

/-- A queue that holds nothing has no items. -/
theorem itemsOf_empty {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N)
    (h : QueueProofs.Holds q []) : itemsOf q = [] := by
  unfold itemsOf
  rw [h.1]
  rfl

/-- `Client.new` gives `Inv` before the first step, with the values arena's
octets. -/
theorem new_contract (config : ClientConfig) (arenas : Arenas M V D W S)
    (c0 : Client B M V D W S OFFERS OUT)
    (hnew : Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0)) (entropy : E) :
    ∃ vals, Inv asRef inst EInst config vals entropy c0 ghost0 [] ∧
      Quiet asRef cl inst EInst entropy c0 := by
  have hn := new_spec asRef cl inst config arenas c0 hnew
  obtain ⟨vals, hv, hacc, ⟨-, -⟩⟩ := DhcpClientEncode.new_accepted asRef cl inst config arenas c0 hnew
  have hit : itemsOf c0.outputs = [] := itemsOf_empty _ hn.queue
  have hquiet : Quiet asRef cl inst EInst entropy c0 :=
    DhcpEngineClient.fire_none asRef cl inst EInst c0 entropy
      (stopped_timer_none asRef cl inst c0 hn.phase hn.lease hn.candidate hn.next_at)
  refine ⟨vals, {
    config_eq := hn.config_eq
    values := by rw [hn.arenas_eq]; exact hv
    sound := hn.sound
    offers_pos := hn.offers_pos
    queue := by rw [hit]; exact hn.queue
    queue_room := by rw [hit]; simp [unchecked, hn.lease]
    shape := {
      lease_phase := by simp [hn.lease]
      candidate_phase := by simp [hn.candidate]
      offer_count_le := by rw [hn.offer_count]; simp
      lease_times := by simp [hn.lease]
      candidate_times := by simp [hn.candidate]
      remembered_times := by simp [hn.remembered]
      started_le := by rw [hn.started_at]; simp
      request_le := by rw [hn.request_at]; simp
      init_clean := by intro h; rw [hn.phase] at h; rcases h with h | h <;> cases h
      reboot_offers := by intro h; rw [hn.phase] at h; cases h
      lease_clean := by intro h; rw [hn.phase] at h; simp [usesLease] at h
      stopped_clean := fun _ => {
        lease := hn.lease
        remembered := hn.remembered
        candidate := hn.candidate
        offer_count := hn.offer_count
        chosen := hn.chosen
      }
      requesting_chosen := by intro h; rw [hn.phase] at h; cases h
      rebooting_remembered := by intro h; rw [hn.phase] at h; cases h
      renewing_lease := by intro h; rw [hn.phase] at h; rcases h with h | h <;> cases h
      informing_address := by intro h; rw [hn.phase] at h; cases h
      inform_phase := by simp [hn.inform_address]
      reboot_ok := fun _ => hn.reboot_rejected
      known_dst := by intro h; rw [hn.phase] at h; cases h
      server_host := by intro l h; rw [hn.lease, hn.remembered, hn.candidate] at h; simp at h
      xid_last := by
        intro h; rw [hn.phase] at h
        rcases h with h | h | h | h | h | h <;> cases h
      offer_rows := by intro h; rw [hn.phase] at h; cases h
      chosen_ok := by intro o h; rw [hn.chosen] at h; cases h }
    accepted := hacc
    start := fun _ => ⟨hn.phase, hn.lease, hn.candidate, rfl⟩
    last_state := by intro r hr; simp at hr
    last_xid := by rw [hn.last_xid]; rfl
    retry := by intro _ _ _ h; simp [Dhcp.clientRetryContext] at h
    due := by intro r hr; simp at hr
    no_reuse := fun _ => rfl
    scratch_room := hn.scratch_room
    tried := by
      intro h; rw [hn.phase] at h
      rcases h with h | h | h | h <;> cases h
    ctx_some := by
      intro h
      simp [stateOf, hn.phase, phaseOf, Dhcp.ClientState.retryWaiting] at h
    now_le := by rw [hn.now]; simp }, hquiet⟩

/-- A stage that is no step adds nothing to the run. -/
theorem stepsOf_cons_none (g : Ghost) (st : Stage (Client B M V D W S OFFERS OUT))
    (rest : List (Stage (Client B M V D W S OFFERS OUT))) (h : st.event = none) :
    stepsOf asRef inst g (st :: rest) = stepsOf asRef inst g rest := by
  simp [stepsOf, h]

/-- One call keeps `Inv` and `StepOk`; it did nothing, or it ends with no
timer to fire. -/
theorem call_ok (hc : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c' : Client B M V D W S OFFERS OUT) (a : Action B) (o : Observation B)
    (ss : List (Stage (Client B M V D W S OFFERS OUT))) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hT : ∀ i (hi : i < T.length), StepOk EInst config vals entropy T i hi)
    (htime : Timely asRef cl inst c a)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hbuilt : ∀ m, a = .Receive m → Built asRef m)
    (hcall : CallSpec asRef cl inst EInst entropy c a o c' ss) :
    Inv asRef inst EInst config vals entropy c' (stepsOf asRef inst g ss).2
        (T ++ (stepsOf asRef inst g ss).1) ∧
      (∀ i (hi : i < (T ++ (stepsOf asRef inst g ss).1).length),
        StepOk EInst config vals entropy (T ++ (stepsOf asRef inst g ss).1) i hi) ∧
      ((ss = [] ∧ c' = c) ∨ Quiet asRef cl inst EInst entropy c') := by
  rcases hcall with ⟨-, hss, hc'⟩ | hcall
  · subst ss
    subst c'
    refine ⟨?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · simpa only [stepsOf, List.append_nil] using hinv
    · simpa only [stepsOf, List.append_nil] using hT
  cases a with
  | Tick ms =>
    obtain ⟨-, hw, n, ⟨rest, hn, hle, ⟨hp, rfl⟩⟩⟩ := hcall
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hinv₁, hs⟩ := hc.tick hlaw config vals entropy c g T ms n hinv
      ⟨hn0, by omega, by omega⟩ hn hle htime
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 _ c' rest hp g T hinv₁ hT
      hs hle (by show c.entropy_index.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
      (by show c.tries.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
    rw [stepsOf_cons_none asRef inst g _ rest rfl]
    exact ⟨this.1, this.2.1, Or.inr this.2.2⟩
  | Receive m =>
    obtain ⟨-, hw, hroom, ⟨c₁, rest, hi, ⟨hp, rfl⟩⟩⟩ := hcall
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨⟨hinv₁, hnew⟩, ⟨hn1, he1, ht1⟩, hs⟩ := hc.receive hlaw config vals entropy c c₁ g T m
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet (hbuilt m rfl) hi
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ c' rest hp _ _ hinv₁
      (stepOk_all_append EInst config vals entropy T _ hT hnew) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact ⟨this.1, this.2.1, Or.inr this.2.2⟩
  | Probe addr r =>
    obtain ⟨-, hw, hroom, ⟨⟨l, hl, -⟩, c₁, rest, ⟨hr, hp, rfl⟩⟩⟩ := hcall
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨⟨hinv₁, hnew⟩, ⟨hn1, he1, ht1⟩, hs⟩ := hc.probe hlaw config vals entropy c c₁ g T l r
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet hl hr
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ c' rest hp _ _ hinv₁
      (stepOk_all_append EInst config vals entropy T _ hT hnew) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact ⟨this.1, this.2.1, Or.inr this.2.2⟩
  | Command cmd =>
    obtain ⟨-, hw, hroom, ⟨c₁, rest, happ, ⟨hp, rfl⟩⟩⟩ := hcall
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨⟨hinv₁, hnew⟩, ⟨hn1, he1, ht1⟩, hs⟩ := hc.command hlaw config vals entropy c c₁ g T cmd
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet happ
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ c' rest hp _ _ hinv₁
      (stepOk_all_append EInst config vals entropy T _ hT hnew) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact ⟨this.1, this.2.1, Or.inr this.2.2⟩
  | Drain =>
    obtain ⟨-, hw, q, ⟨x, ra, rest, ⟨hpop, hra, hp, rfl⟩⟩⟩ := hcall
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hinv₁, hs⟩ := hc.drain hlaw config vals entropy c g T x q ra hinv
      ⟨hn0, by omega, by omega⟩ hw hpop hra
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 _ c' rest hp g T hinv₁ hT
      hs hn0 (by show c.entropy_index.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
      (by show c.tries.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
    rw [stepsOf_cons_none asRef inst g _ rest rfl]
    exact ⟨this.1, this.2.1, Or.inr this.2.2⟩

open Classical in
/-- The stages of call `i`: a `CallSpec` cut of it when there is one. -/
noncomputable def chosenStages (entropy : E) (st : Nat → Client B M V D W S OFFERS OUT)
    (act : Nat → Action B) (obs : Nat → Observation B) (i : Nat) :
    List (Stage (Client B M V D W S OFFERS OUT)) :=
  if h : ∃ ss, CallSpec asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1)) ss then
    Classical.choose h
  else []

/-- The trace after `m + 1` calls is the trace after `m` and the steps of
call `m`. -/
theorem traceOf_succ (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (m : Nat) :
    traceOf asRef inst stages (m + 1) =
      ((traceOf asRef inst stages m).1 ++
          (stepsOf asRef inst (traceOf asRef inst stages m).2 (stages m)).1,
        (stepsOf asRef inst (traceOf asRef inst stages m).2 (stages m)).2) := rfl

/-- The trace after `k` calls begins the trace after `m ≥ k`. -/
theorem traceOf_prefix (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (k : Nat) :
    ∀ m, k ≤ m → ∃ U, (traceOf asRef inst stages m).1 = (traceOf asRef inst stages k).1 ++ U := by
  intro m hkm
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact ⟨[], (List.append_nil _).symm⟩
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with h | h
    · obtain ⟨U, hU⟩ := ih (by omega)
      exact ⟨U ++ (stepsOf asRef inst (traceOf asRef inst stages m).2 (stages m)).1, by
        rw [traceOf_succ, hU, List.append_assoc]⟩
    · subst h
      exact ⟨[], (List.append_nil _).symm⟩

/-- Prefix invariant over the first `m` calls of a client run. -/
structure RunOk (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (st : Nat → Client B M V D W S OFFERS OUT) (act : Nat → Action B) (obs : Nat → Observation B)
    (m : Nat) : Prop where
  call_spec : ∀ i < m, CallSpec asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1))
    (chosenStages asRef cl inst EInst entropy st act obs i)
  inv : Inv asRef inst EInst config vals entropy (st m)
    (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).2
    (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1
  quiet : Quiet asRef cl inst EInst entropy (st m)
  step_ok : ∀ i (hi : i < (traceOf asRef inst
      (chosenStages asRef cl inst EInst entropy st act obs) m).1.length),
    StepOk EInst config vals entropy
      (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1 i hi
  due_by : ∀ k ≤ m, DueBy (srcOf EInst entropy
      (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1)
    ((traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) k).1.map (·.1))
    (st k).now.val

/-- The first `m` calls of a run: each has its chosen `CallSpec` cut, `Inv`
holds after them, every step meets `StepOk`, and no deadline was overdue
after any of them. -/
theorem run_ok (hc : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E) (n : Nat)
    (st : Nat → Client B M V D W S OFFERS OUT) (act : Nat → Action B) (obs : Nat → Observation B)
    (hinv0 : Inv asRef inst EInst config vals entropy (st 0) ghost0 [])
    (hquiet0 : Quiet asRef cl inst EInst entropy (st 0))
    (hstep : ∀ i < n, Client.step asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1)))
    (htime : ∀ i < n, Timely asRef cl inst (st i) (act i))
    (hbuilt : ∀ i < n, ∀ m, act i = .Receive m → Built asRef m) :
    ∀ m ≤ n, RunOk asRef cl inst EInst config vals entropy st act obs m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact {
      call_spec := fun i hi => absurd hi (Nat.not_lt_zero i)
      inv := hinv0
      quiet := hquiet0
      step_ok := fun i hi => absurd hi (by simp [traceOf])
      due_by := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        intro r hr
        simp [traceOf] at hr
    }
  | succ m ih =>
    intro hm
    have hr := ih (by omega)
    have hex := step_spec asRef cl inst EInst entropy (st m) (st (m + 1)) (act m) (obs m)
      hr.inv.queue (hstep m (by omega))
    have hcm : CallSpec asRef cl inst EInst entropy (st m) (act m) (obs m) (st (m + 1))
        (chosenStages asRef cl inst EInst entropy st act obs m) := by
      unfold chosenStages
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex
    obtain ⟨hinv', hT', hq⟩ := call_ok asRef cl inst EInst hc hclone hlaw config vals entropy
      (st m) (st (m + 1)) (act m) (obs m) _ _ _ hr.inv hr.step_ok (htime m (by omega)) hr.quiet
      (hbuilt m (by omega)) hcm
    exact {
      call_spec := fun i hi => by
        rcases Nat.lt_or_ge i m with h | h
        · exact hr.call_spec i h
        · have : i = m := by omega
          subst this
          exact hcm
      inv := by rw [traceOf_succ asRef inst _ m]; exact hinv'
      quiet := by
        rcases hq with ⟨-, hc'⟩ | hq
        · rw [hc']; exact hr.quiet
        · exact hq
      step_ok := by rw [traceOf_succ asRef inst _ m]; exact hT'
      due_by := fun k hk => by
        rw [traceOf_succ asRef inst _ m]
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨U, hU⟩ := traceOf_prefix asRef inst
            (chosenStages asRef cl inst EInst entropy st act obs) k m (by omega)
          have h' := hr.due_by k (by omega)
          rw [hU] at h' ⊢
          exact dueBy_prefix EInst entropy _ U _ _ h'
        · rw [traceOf_succ asRef inst _ m]
          rcases hq with ⟨hss, hc'⟩ | hquiet
          · rw [hss, hc']
            simp only [stepsOf, List.append_nil]
            exact hr.due_by m le_rfl
          · exact hc.idle hlaw config vals entropy _ _ _ hinv' hquiet
    }

/-- The top theorem of the DHCP client from its stage contracts. -/
theorem meets_rfc_of (hc : StageContracts (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst) :
    MeetsRfc (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro hs hv hclone
  have hlaw : Lawful inst := ⟨hs, hv⟩
  refine ⟨pol_random_must, ?_⟩
  intro config arenas c0 hnew entropy n st act obs h0 hstep htime hbuilt
  obtain ⟨vals, hinv0, hquiet0⟩ := new_contract asRef cl inst EInst config arenas c0 hnew entropy
  have hrun := run_ok asRef cl inst EInst hc hclone hlaw config vals entropy n st
    act obs (by rw [h0]; exact hinv0) (by rw [h0]; exact hquiet0) hstep htime hbuilt n le_rfl
  refine ⟨chosenStages asRef cl inst EInst entropy st act obs,
    fun i hi => callSpec_stagesOf asRef cl inst EInst entropy _ _ _ _ _ (hrun.call_spec i hi), ?_⟩
  dsimp only
  exact ⟨runOk_of_stepOk EInst config vals entropy _ hrun.step_ok, hrun.due_by⟩

end Top

end DhcpClientView
