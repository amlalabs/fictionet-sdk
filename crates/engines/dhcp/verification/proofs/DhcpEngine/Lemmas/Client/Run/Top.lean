import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Lemmas.Client.Run.Ports
import DhcpEngine.Lemmas.Client.Random
import DhcpEngine.Effect.Builder.BuildIn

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

open DhcpEngineRfc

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

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The 'xid' word of a step of the run so far stays as the run grows. -/
theorem srcOf_xid_append (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (i : Nat)
    (hi : i < T.length) :
    (srcOf EInst entropy (T ++ U)).xid i = (srcOf EInst entropy T).xid i := by
  simp only [srcOf, List.getElem?_append_left hi]

/-- The draw of an exchange whose context the run so far has reached stays
as the run grows. -/
theorem srcOf_jitter_append (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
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
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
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
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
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
    (P R U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (now : Nat)
    (h : DueBy (srcOf EInst entropy (P ++ R)) (P.map (·.1)) now) :
    DueBy (srcOf EInst entropy (P ++ R ++ U)) (P.map (·.1)) now := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := h r hr
  refine ⟨h1, h2, fun hw start count sent hctx => ?_⟩
  have hctx' : Dhcp.clientRetryContext (((P ++ R).map (·.1)).take P.length) =
      some (start, count, sent) := by
    rw [take_map_append P R P.length le_rfl, List.take_of_length_le (by rw [List.length_map])]
    exact hctx
  rw [srcOf_jitter_ctx EInst entropy (P ++ R) U P.length (by rw [List.length_append]; omega)
    start count sent hctx']
  exact h3 hw start count sent hctx

/-- `StepOk` of a step stays as the run grows. -/
theorem stepOk_append (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T U : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (i : Nat)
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
    (F : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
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

`run_meets` proves it from `StageContracts`: a run of the public calls from the
client the builder makes keeps `Inv` at every stage boundary, every step of its
trace meets `StepOk`, so the trace is one `Dhcp.ClientRunOk` allows
(`runOk_of_stepOk`); after every call the pump has nothing left to fire, so no
deadline is overdue (`IdleOk`). The pieces: `port_spec` (every public call has a
`PortSpec` cut), `made_ok` (`Inv` before the first step), `pumped_ok` (the
pump's rounds),
`call_ok` (one call) and `run_ok` (the first `m` calls). -/


section Top

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.within` passed: every counter is at most `LIMIT`. -/
theorem within_fresh (c : Client B M O Q V W S)
    (h : Client.within asRef cl inst c = ok true) :
    c.now.val ≤ 2 ^ 62 ∧ c.entropy_index.val ≤ 2 ^ 62 ∧ c.tries.val ≤ 2 ^ 62 := by
  rw [DhcpEngineClient.within_eq] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 := (UScalar.le_equiv _ _).1 h1
  have e2 := (UScalar.le_equiv _ _).1 h2
  have e3 := (UScalar.le_equiv _ _).1 h3
  rw [DhcpEngineClient.limit_val] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- The steps of a stage list are the steps of its first stage, then the
steps of the rest from the ghost after it. -/
theorem stepsOf_cons (g : Ghost) (st : Stage (Client B M O Q V W S))
    (rest : List (Stage (Client B M O Q V W S))) :
    stepsOf asRef inst g (st :: rest) =
      ((stepsOf asRef inst g [st]).1 ++ (stepsOf asRef inst (stepsOf asRef inst g [st]).2 rest).1,
        (stepsOf asRef inst (stepsOf asRef inst g [st]).2 rest).2) := by
  cases h : st.event <;> simp [stepsOf, h]

/-- A stage that is no step leaves the run and the ghost as they were. -/
theorem stepsOf_none (g : Ghost) (st : Stage (Client B M O Q V W S))
    (h : st.event = none) : stepsOf asRef inst g [st] = ([], g) := by
  simp [stepsOf, h]

/-- The client has the settings `config` and `vals`. -/
def Reads (config : ClientConfig) (vals : Slice U8) (c : Client B M O Q V W S) : Prop :=
  c.config = config ∧ inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals

/-- Every step of a run meets `StepOk`, and the settings are the same before
and after it. -/
structure StepsOk (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) : Prop where
  step : ∀ i (hi : i < T.length), StepOk EInst config vals entropy T i hi
  reads : ∀ p ∈ T, Reads inst config vals p.2.before ∧ Reads inst config vals p.2.after

/-- `StepsOk` carries over to the run after one more stage. -/
theorem StepsOk.stage {config : ClientConfig} {vals : Slice U8} {entropy : E} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    {st : Stage (Client B M O Q V W S)} (hT : StepsOk inst EInst config vals entropy T)
    (before : Inv asRef inst OUT EInst config vals entropy st.before g T)
    (concl : StageConcl asRef inst OUT EInst config vals entropy g T st) :
    StepsOk inst EInst config vals entropy (T ++ (stepsOf asRef inst g [st]).1) where
  step i hi := by
    by_cases hlt : i < T.length
    · exact stepOk_append EInst config vals entropy T _ i hlt (hT.step i hlt)
    · exact concl.2 i hi (by omega)
  reads p hp := by
    rcases List.mem_append.1 hp with hp | hp
    · exact hT.reads p hp
    · have hst : p.2 = st := by
        cases h : st.event with
        | none => simp [stepsOf, h] at hp
        | some e => simp only [stepsOf, h, List.mem_singleton] at hp; rw [hp]
      rw [hst]
      exact ⟨⟨before.config_eq, before.values⟩, concl.1.config_eq, concl.1.values⟩

/-- The round contract for the timer `t`. -/
theorem round_of (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (t : Timer) :
    RoundOk (OUT := OUT) asRef cl inst EInst t := by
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
theorem pumped_ok (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E) :
    ∀ (fuel : Nat) (c c' : Client B M O Q V W S)
      (rest : List (Stage (Client B M O Q V W S))),
      Pumped asRef cl inst EInst entropy fuel c c' rest →
      ∀ (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))),
        Inv asRef inst OUT EInst config vals entropy c g T →
        StepsOk inst EInst config vals entropy T →
        Settles asRef cl inst EInst entropy fuel c →
        c.now.val ≤ 2 ^ 62 → c.entropy_index.val + 4 * fuel ≤ 2 ^ 62 + 16 →
        c.tries.val + 4 * fuel ≤ 2 ^ 62 + 16 →
        Inv asRef inst OUT EInst config vals entropy c' (stepsOf asRef inst g rest).2
            (T ++ (stepsOf asRef inst g rest).1) ∧
          StepsOk inst EInst config vals entropy (T ++ (stepsOf asRef inst g rest).1) ∧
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
    obtain ⟨hconcl, hgrow⟩ :=
      round_of asRef cl inst EInst hc hclone t hlaw config vals entropy c c₁ g T hinv hfresh ht hf
    have hs₁ : Settles asRef cl inst EInst entropy fuel c₁ := by
      rcases hs with hq | hall
      · unfold Quiet at hq
        rw [hf] at hq
        simp at hq
      · exact hall t c₁ ht hf
    obtain ⟨hn₁, he₁, ht₁⟩ := hgrow
    have := ih _ _ hconcl.1 (hT.stage asRef inst EInst hinv hconcl) hs₁
      (by rw [hn₁]; exact hnow) (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact this

/-- The client the builder makes meets `Inv` before the first step, and has no
timer to fire. -/
theorem made_ok {s : setup.Settings} {vals : Slice U8} {c0 : Client B M O Q V W S}
    (hn : DhcpEffect.Made inst s OUT vals c0) (entropy : E) :
    Inv asRef inst OUT EInst c0.config vals entropy c0 ghost0 [] ∧
      Quiet asRef cl inst EInst entropy c0 := by
  obtain ⟨waits, copied, checked⟩ := hn.settings
  have hit : itemsOf inst c0.outputs = [] := itemsOf_of_queued hn.queue
  have hquiet : Quiet asRef cl inst EInst entropy c0 :=
    DhcpEngineClient.fire_none asRef cl inst EInst c0 entropy
      (stopped_timer_none asRef cl inst c0 hn.phase hn.lease hn.candidate hn.next_at)
  exact ⟨{
    config_eq := rfl
    values := hn.values
    known := fun a ha => checked.known_server a (copied.known_server ▸ ha)
    queue := by rw [hit]; exact hn.queue
    queue_room := by rw [hit]; simp [unchecked, hn.lease]
    shape := {
      lease_phase := by simp [hn.lease]
      candidate_phase := by simp [hn.candidate]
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
    accepted := copied.accepted checked
    start := fun _ => ⟨hn.phase, hn.lease, hn.candidate, rfl⟩
    last_state := by intro r hr; simp at hr
    last_xid := by rw [hn.last_xid]; rfl
    retry := by intro _ _ _ h; simp [Dhcp.clientRetryContext] at h
    due := by intro r hr; simp at hr
    no_reuse := fun _ => rfl
    scratch_room := fun sc view => (hn.scratch_room sc view).ge
    tried := by
      intro h; rw [hn.phase] at h
      rcases h with h | h | h | h <;> cases h
    collected := by intro h; rw [hn.phase] at h; cases h
    ctx_some := by
      intro h
      simp [stateOf, hn.phase, phaseOf, Dhcp.ClientState.retryWaiting] at h
    now_le := by rw [hn.now]; simp }, hquiet⟩

/-- A stage that is no step adds nothing to the run. -/
theorem stepsOf_cons_none (g : Ghost) (st : Stage (Client B M O Q V W S))
    (rest : List (Stage (Client B M O Q V W S))) (h : st.event = none) :
    stepsOf asRef inst g (st :: rest) = stepsOf asRef inst g rest := by
  simp [stepsOf, h]

/-- One operation keeps `Inv` and `StepOk` and ends with no timer to fire. -/
theorem call_ok (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c' : Client B M O Q V W S) (a : Action B) (o : Observation B)
    (ss : List (Stage (Client B M O Q V W S))) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hT : StepsOk inst EInst config vals entropy T)
    (htime : Timely c a)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hbuilt : ∀ m, a = .Receive m → Built asRef m)
    (hcall : CallSpec asRef cl inst EInst entropy c a o c' ss) :
    Inv asRef inst OUT EInst config vals entropy c' (stepsOf asRef inst g ss).2
        (T ++ (stepsOf asRef inst g ss).1) ∧
      StepsOk inst EInst config vals entropy (T ++ (stepsOf asRef inst g ss).1) ∧
      Quiet asRef cl inst EInst entropy c' := by
  cases hcall with
  | idle _ =>
    refine ⟨?_, ?_, hquiet⟩
    · simpa only [stepsOf, List.append_nil] using hinv
    · simpa only [stepsOf, List.append_nil] using hT
  | @tick ms n rest last hw hn hle hp =>
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hinv₁, hs⟩ := hc.tick hlaw config vals entropy c g T ms n hinv
      ⟨hn0, by omega, by omega⟩ hn hle htime
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 _ _ rest hp g T hinv₁ hT
      hs hle (by show c.entropy_index.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
      (by show c.tries.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
    rw [stepsOf_cons_none asRef inst g _ rest rfl]
    exact this
  | @receive m c₁ rest last hw hroom hi hp =>
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hconcl, ⟨hn1, he1, ht1⟩, hs⟩ := hc.receive hlaw config vals entropy c c₁ g T m
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet (hbuilt m rfl) hi
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ _ rest hp _ _ hconcl.1
      (hT.stage asRef inst EInst hinv hconcl) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact this
  | @probe addr r c₁ rest last hw hroom checks hr hp =>
    obtain ⟨l, hl, -⟩ := checks
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hconcl, ⟨hn1, he1, ht1⟩, hs⟩ := hc.probe hlaw config vals entropy c c₁ g T l r
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet hl hr
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ _ rest hp _ _ hconcl.1
      (hT.stage asRef inst EInst hinv hconcl) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    cases r <;> exact this
  | @command cmd c₁ rest last hw hroom happ hp =>
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hconcl, ⟨hn1, he1, ht1⟩, hs⟩ := hc.command hlaw config vals entropy c c₁ g T cmd
      hinv ⟨hn0, by omega, by omega⟩ hw hroom hquiet happ
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 c₁ _ rest hp _ _ hconcl.1
      (hT.stage asRef inst EInst hinv hconcl) hs (by rw [hn1]; exact hn0)
      (by omega) (by omega)
    rw [stepsOf_cons asRef inst g, ← List.append_assoc]
    exact this
  | @give x q ra rest last hw hpop hra hp =>
    obtain ⟨hn0, he0, ht0⟩ := within_fresh asRef cl inst c hw
    obtain ⟨hinv₁, hs⟩ := hc.drain hlaw config vals entropy c g T x q ra hinv
      ⟨hn0, by omega, by omega⟩ hw hpop hra
    have := pumped_ok asRef cl inst EInst hc hclone hlaw config vals entropy 3 _ _ rest hp g T hinv₁ hT
      hs hn0 (by show c.entropy_index.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
      (by show c.tries.val + 4 * 3 ≤ 2 ^ 62 + 16; omega)
    rw [stepsOf_cons_none asRef inst g _ rest rfl]
    exact this


/-- The second list starts with the ghost fields left by the first. -/
theorem stepsOf_append (g : Ghost) (xs ys : List (Stage (Client B M O Q V W S))) :
    stepsOf asRef inst g (xs ++ ys) =
      ((stepsOf asRef inst g xs).1 ++ (stepsOf asRef inst (stepsOf asRef inst g xs).2 ys).1,
        (stepsOf asRef inst (stepsOf asRef inst g xs).2 ys).2) := by
  induction xs generalizing g with
  | nil => simp [stepsOf]
  | cons x xs ih =>
    rw [List.cons_append, stepsOf_cons asRef inst g x (xs ++ ys), ih,
      stepsOf_cons asRef inst g x xs, List.append_assoc]

/-- A timed receipt joins the timer stages to the receipt stages. -/
theorem port_ok (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c' : Client B M O Q V W S) (a : Port B) (o : Observation B)
    (ss : List (Stage (Client B M O Q V W S))) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hT : StepsOk inst EInst config vals entropy T)
    (htime : clTimely asRef cl inst c a)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hbuilt : ∀ t m, a = .Receive t m → Built asRef m)
    (hcall : PortSpec asRef cl inst EInst entropy c a o c' ss) :
    Inv asRef inst OUT EInst config vals entropy c' (stepsOf asRef inst g ss).2
        (T ++ (stepsOf asRef inst g ss).1) ∧
      StepsOk inst EInst config vals entropy (T ++ (stepsOf asRef inst g ss).1) ∧
      Quiet asRef cl inst EInst entropy c' := by
  have one := call_ok asRef cl inst EInst hc hclone hlaw config vals entropy
  cases hcall with
  | refused | returned =>
    exact ⟨by simpa only [stepsOf, List.append_nil] using hinv,
      by simpa only [stepsOf, List.append_nil] using hT, hquiet⟩
  | step ht run =>
    exact one _ _ _ _ _ _ _ hinv hT (timely_of_wake asRef cl inst _ _ _ ht htime)
      hquiet (by intro m h; cases h) run
  | receive ht run =>
    exact one _ _ _ _ _ _ _ hinv hT (by trivial) hquiet
      (by intro m h; cases h; exact hbuilt _ _ rfl) run
  | timed ht _ advance run =>
    obtain ⟨inv, steps, quiet⟩ := one _ _ _ _ _ _ _ hinv hT
      (timely_of_wake asRef cl inst _ _ _ ht htime) hquiet (by intro m h; cases h) advance
    have both := one _ _ _ _ _ _ _ inv steps (by trivial) quiet
      (by intro m h; cases h; exact hbuilt _ _ rfl) run
    rw [stepsOf_append]
    simp only [List.append_assoc] at both
    exact both
  | probe run | command run | give run =>
    exact one _ _ _ _ _ _ _ hinv hT (by trivial) hquiet (by intro m h; cases h) run

open Classical in
/-- The stages of call `i`: a `PortSpec` cut of it when there is one. -/
noncomputable def chosenStages (entropy : E) (st : Nat → Client B M O Q V W S)
    (act : Nat → Port B) (obs : Nat → Observation B) (i : Nat) :
    List (Stage (Client B M O Q V W S)) :=
  if h : ∃ ss, PortSpec asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1)) ss then
    Classical.choose h
  else []

/-- The trace after `m + 1` calls is the trace after `m` and the steps of
call `m`. -/
theorem traceOf_succ (stages : Nat → List (Stage (Client B M O Q V W S))) (m : Nat) :
    traceOf asRef inst stages (m + 1) =
      ((traceOf asRef inst stages m).1 ++
          (stepsOf asRef inst (traceOf asRef inst stages m).2 (stages m)).1,
        (stepsOf asRef inst (traceOf asRef inst stages m).2 (stages m)).2) := rfl

/-- The trace after `k` calls begins the trace after `m ≥ k`. -/
theorem traceOf_prefix (stages : Nat → List (Stage (Client B M O Q V W S))) (k : Nat) :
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
    (st : Nat → Client B M O Q V W S) (act : Nat → Port B) (obs : Nat → Observation B)
    (m : Nat) : Prop where
  call_spec : ∀ i < m, PortSpec asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1))
    (chosenStages asRef cl inst EInst entropy st act obs i)
  inv : Inv asRef inst OUT EInst config vals entropy (st m)
    (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).2
    (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1
  quiet : Quiet asRef cl inst EInst entropy (st m)
  steps_ok : StepsOk inst EInst config vals entropy
    (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1
  due_by : ∀ k ≤ m, DueBy (srcOf EInst entropy
      (traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) m).1)
    ((traceOf asRef inst (chosenStages asRef cl inst EInst entropy st act obs) k).1.map (·.1))
    (st k).now.val

/-- The first `m` calls of a run: each has its chosen `PortSpec` cut, `Inv`
holds after them, every step meets `StepOk`, and no deadline was overdue
after any of them. -/
theorem run_ok (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E) (n : Nat)
    (st : Nat → Client B M O Q V W S) (act : Nat → Port B) (obs : Nat → Observation B)
    (hinv0 : Inv asRef inst OUT EInst config vals entropy (st 0) ghost0 [])
    (hquiet0 : Quiet asRef cl inst EInst entropy (st 0))
    (hstep : ∀ i < n, clPublic asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1)))
    (htime : ∀ i < n, clTimely asRef cl inst (st i) (act i))
    (hbuilt : ∀ i < n, ∀ t m, act i = .Receive t m → Built asRef m) :
    ∀ m ≤ n, RunOk (OUT := OUT) asRef cl inst EInst config vals entropy st act obs m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact {
      call_spec := fun i hi => absurd hi (Nat.not_lt_zero i)
      inv := hinv0
      quiet := hquiet0
      steps_ok := ⟨fun i hi => absurd hi (by simp [traceOf]), fun p hp => by simp [traceOf] at hp⟩
      due_by := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        intro r hr
        simp [traceOf] at hr
    }
  | succ m ih =>
    intro hm
    have hr := ih (by omega)
    have hex := port_spec asRef cl inst EInst entropy (st m) (st (m + 1)) (act m) (obs m)
      hr.inv.queue (hstep m (by omega))
    have hcm : PortSpec asRef cl inst EInst entropy (st m) (act m) (obs m) (st (m + 1))
        (chosenStages asRef cl inst EInst entropy st act obs m) := by
      unfold chosenStages
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex
    obtain ⟨hinv', hT', hq⟩ := port_ok asRef cl inst EInst hc hclone hlaw config vals entropy
      (st m) (st (m + 1)) (act m) (obs m) _ _ _ hr.inv hr.steps_ok (htime m (by omega)) hr.quiet
      (hbuilt m (by omega)) hcm
    exact {
      call_spec := fun i hi => by
        rcases Nat.lt_or_ge i m with h | h
        · exact hr.call_spec i h
        · have : i = m := by omega
          subst this
          exact hcm
      inv := by rw [traceOf_succ asRef inst _ m]; exact hinv'
      quiet := hq
      steps_ok := by rw [traceOf_succ asRef inst _ m]; exact hT'
      due_by := fun k hk => by
        rw [traceOf_succ asRef inst _ m]
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨U, hU⟩ := traceOf_prefix asRef inst
            (chosenStages asRef cl inst EInst entropy st act obs) k m (by omega)
          have h' := hr.due_by k (by omega)
          rw [hU] at h' ⊢
          exact dueBy_prefix EInst entropy _ U _ _ h'
        · rw [traceOf_succ asRef inst _ m]
          exact hc.idle hlaw config vals entropy _ _ _ hinv' hq
    }

/-- The protocol trace, the cut of each public call, and the original
configuration at the stage boundaries. -/
structure RunTrace (config : ClientConfig) (vals : Slice U8) (entropy : E) (n : Nat)
    (st : Nat → Client B M O Q V W S) (act : Nat → Port B) (obs : Nat → Observation B) where
  stages : Nat → List (Stage (Client B M O Q V W S))
  cuts : ∀ i < n, (st i).config = config ∧
    PortSpec asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1)) (stages i)
  allowed : Dhcp.ClientRunOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
    (config.known_server.map ofU32) (srcOf EInst entropy (traceOf asRef inst stages n).1) pol id
    ((traceOf asRef inst stages n).1.map (·.1))
  due : ∀ k ≤ n, DueBy (srcOf EInst entropy (traceOf asRef inst stages n).1)
    ((traceOf asRef inst stages k).1.map (·.1)) (st k).now.val
  reads : ∀ p ∈ (traceOf asRef inst stages n).1,
    Reads inst config vals p.2.before ∧ Reads inst config vals p.2.after

/-- A run from a client that meets `Inv` cuts into stages whose trace
`Dhcp.ClientRunOk` allows, no deadline is overdue after a call, and the
settings never change. -/
theorem run_meets (hc : StageContracts (OUT := OUT) asRef cl inst EInst)
    (hclone : CloneLaw asRef cl) (hlaw : Lawful inst)
    (config : ClientConfig) (vals : Slice U8) (entropy : E) (n : Nat)
    (st : Nat → Client B M O Q V W S) (act : Nat → Port B) (obs : Nat → Observation B)
    (hinv0 : Inv asRef inst OUT EInst config vals entropy (st 0) ghost0 [])
    (hquiet0 : Quiet asRef cl inst EInst entropy (st 0))
    (hstep : ∀ i < n, clPublic asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1)))
    (htime : ∀ i < n, clTimely asRef cl inst (st i) (act i))
    (hbuilt : ∀ i < n, ∀ t m, act i = .Receive t m → Built asRef m) :
    Nonempty (RunTrace asRef cl inst EInst config vals entropy n st act obs) := by
  have hrun := run_ok asRef cl inst EInst hc hclone hlaw config vals entropy n st act obs hinv0
    hquiet0 hstep htime hbuilt n le_rfl
  exact ⟨{
    stages := chosenStages asRef cl inst EInst entropy st act obs
    cuts := fun i hi => ⟨(run_ok asRef cl inst EInst hc hclone hlaw config vals entropy n st act obs
      hinv0 hquiet0 hstep htime hbuilt i hi.le).inv.config_eq, hrun.call_spec i hi⟩
    allowed := runOk_of_stepOk EInst config vals entropy _ hrun.steps_ok.step
    due := hrun.due_by
    reads := hrun.steps_ok.reads }⟩

end Top

end DhcpClientView
