import DhcpEngine.Top.Client.Statement
import DhcpEngine.Top.Client.Top

/-! # Every run of the DHCP client meets the RFC spec -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-! ## The views are the notations -/

open DhcpClientView

namespace ClientViews

section Views

variable {A B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The ghost fields as a tuple. -/
def gT (g : Ghost) : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message :=
  (g.lastDst, g.broadcastTried, g.noReuse, g.offers)

/-- A stage as a triple. -/
def sT (st : Stage (Client B M O Q V W S)) :
    Client B M O Q V W S × Option Dhcp.ClientEvent × Client B M O Q V W S :=
  (st.before, st.event, st.after)

/-- A step of the trace with its stage as a triple. -/
def pT (p : Dhcp.ClientRunStep × Stage (Client B M O Q V W S)) :
    Dhcp.ClientRunStep ×
      (Client B M O Q V W S × Option Dhcp.ClientEvent × Client B M O Q V W S) :=
  (p.1, sT p.2)

/-- What the RFC reads of a client's settings, in its configuration and in the
builder. -/
structure Same (b : builder.Builder A) (config : ClientConfig) (vals : Slice U8) : Prop where
  htype : DhcpEngineClient.ofU8 config.htype = clHtype b
  hw : DhcpEngineClient.ofBytes (DhcpEngineSend.hwOf config) = clHw b
  client_id : (DhcpEngineSend.clientIdOf config vals.val).map DhcpEngineClient.ofBytes = clCid b
  request_list : ∀ {X : Type} (f : List U8 → X),
    config.prl.map (fun span => f (DhcpEngineSend.spanOctets vals.val span)) =
      b.settings.request_list.map fun x => f x.val
  vendor_class : ∀ {X : Type} (f : List U8 → X),
    config.vendor_class.map (fun span => f (DhcpEngineSend.spanOctets vals.val span)) =
      b.settings.vendor_class.map fun x => f x.val
  known_server : config.known_server = b.settings.known_server
  message_bytes : config.maximum_size = b.settings.message_bytes
  bound_lease_least : config.lease_seconds_min.val = clSeconds b.settings.bound_lease_least

/-- A list the builder copied is the program's. -/
theorem held_eq {vals : List U8} {x : Option (Slice U8)} {span : Option server.config.Span}
    (held : DhcpEffect.HeldMaybe vals x span) {X : Type} (f : List U8 → X) :
    span.map (fun span => f (DhcpEngineSend.spanOctets vals span)) = x.map fun x => f x.val := by
  cases x with
  | none => simp only [DhcpEffect.HeldMaybe] at held; rw [held]; rfl
  | some x =>
    simp only [DhcpEffect.HeldMaybe] at held
    obtain ⟨_, rfl, held⟩ := held
    exact congrArg (some ∘ f) held.octets

theorem same_of_made {b : builder.Builder A} {vals : Slice U8} {c : Client B M O Q V W S}
    (made : DhcpEffect.Made inst b.settings OUT vals c) : Same b c.config vals := by
  obtain ⟨waits, copied, checked⟩ := made.settings
  have htype : DhcpEngineClient.ofU8 c.config.htype = clHtype b := by
    rw [copied.htype]
    cases b.settings.hardware <;> rfl
  have hw : DhcpEngineClient.ofBytes (DhcpEngineSend.hwOf c.config) = clHw b := by
    rw [copied.hardware]
    cases b.settings.hardware <;> rfl
  refine { htype, hw, client_id := ?_, request_list := held_eq copied.request_list,
           vendor_class := held_eq copied.vendor_class, known_server := copied.known_server,
           message_bytes := copied.message_bytes,
           bound_lease_least := copied.bound_lease_least ▸ checked.bound_lease_least }
  have held := copied.client_id
  unfold DhcpEngineSend.clientIdOf
  cases id : b.settings.client_id with
  | Absent => simp only [id, DhcpEffect.HeldId] at held; rw [held]; rfl
  | Hardware =>
    simp only [id, DhcpEffect.HeldId] at held
    rw [held, ← htype, ← hw]
    rfl
  | Octets x =>
    simp only [id, DhcpEffect.HeldId] at held
    obtain ⟨_, is, held⟩ := held
    rw [is]
    exact congrArg (some ∘ DhcpEngineClient.ofBytes) held.octets

variable {b : builder.Builder A} {config : ClientConfig} {vals : Slice U8}

theorem state_eq (same : Same b config vals) {c : Client B M O Q V W S}
    (reads : Reads inst config vals c) (g : Ghost) :
    stateOf asRef inst c g = clState asRef b c (gT g) := by
  have arena : valsOf inst c = vals := by simp only [valsOf, reads.2, Result.match.ok]
  unfold stateOf
  rw [arena, reads.1, same.client_id, same.htype, same.hw, same.bound_lease_least]
  rfl

theorem message_eq (same : Same b config vals) (s : Send) :
    DhcpEngineSend.sendToMessage config vals.val s = clMsgOf b s := by
  have size : (DhcpEngineSend.hwOf config).length = (clHw b).length := by
    rw [← same.hw, DhcpEngineClient.ofBytes, List.length_map]
  have hw : DhcpEngineSend.specBytes (DhcpEngineSend.hwOf config) = clHw b := same.hw
  have htype : DhcpEngineSend.specOctet config.htype = clHtype b := same.htype
  have id : (DhcpEngineSend.clientIdOf config vals.val).map DhcpEngineSend.specBytes = clCid b :=
    same.client_id
  unfold DhcpEngineSend.sendToMessage DhcpEngineSend.chaddrOf
  rw [size, hw, htype, id, same.message_bytes, same.request_list DhcpEngineSend.specBytes,
    same.request_list fun x => DhcpEngineSend.specBytes (x.filter DhcpEngineSend.keptBeforeDiscover),
    same.vendor_class DhcpEngineSend.specBytes]
  rfl

theorem outs_eq (same : Same b config vals) {c : Client B M O Q V W S}
    (reads : Reads inst config vals c) (c' : Client B M O Q V W S) (s : Dhcp.ClientState)
    (e : Dhcp.ClientEvent) :
    outsOf inst c (valsOf inst c) s e (sendsIn inst c c') =
      clOuts inst b c s e (clSends B inst c c') := by
  have arena : valsOf inst c = vals := by simp only [valsOf, reads.2, Result.match.ok]
  unfold outsOf
  rw [arena, reads.1]
  simp only [message_eq same]
  rfl

theorem ghost_eq (g : Ghost) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (c' : Client B M O Q V W S)
    (out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest)) :
    gT (ghostNext g s e c' out) = clGhostNext (gT g) s e c' out := rfl

theorem steps_eq (same : Same b config vals) (ss : List (Stage (Client B M O Q V W S))) (g : Ghost)
    (reads : ∀ p ∈ (stepsOf asRef inst g ss).1,
      Reads inst config vals p.2.before ∧ Reads inst config vals p.2.after) :
    ((stepsOf asRef inst g ss).1.map pT, gT (stepsOf asRef inst g ss).2) =
      clSteps B (Client B M O Q V W S) asRef inst b (gT g) (ss.map sT) := by
  induction ss generalizing g with
  | nil => rfl
  | cons st rest ih =>
    obtain ⟨before, event, after⟩ := st
    cases event with
    | none => exact ih g reads
    | some e =>
      obtain ⟨old, new⟩ : Reads inst config vals before ∧ Reads inst config vals after :=
        reads _ List.mem_cons_self
      let s := stateOf asRef inst before g
      let out := outsOf inst before (valsOf inst before) s e (sendsIn inst before after)
      let g' := ghostNext g s e after out
      refine (congrArg
        (fun p => (pT (⟨s, e, stateOf asRef inst after g', out⟩, ⟨before, some e, after⟩) :: p.1, p.2))
        (ih g' fun p hp => reads p (List.mem_cons_of_mem _ hp))).trans ?_
      simp only [out, s, g', state_eq asRef inst same old, state_eq asRef inst same new,
        outs_eq inst same old]
      rfl

theorem trace_eq (same : Same b config vals) (stages : Nat → List (Stage (Client B M O Q V W S)))
    (k : Nat) (reads : ∀ p ∈ (traceOf asRef inst stages k).1,
      Reads inst config vals p.2.before ∧ Reads inst config vals p.2.after) :
    ((traceOf asRef inst stages k).1.map pT, gT (traceOf asRef inst stages k).2) =
      clTrace B (Client B M O Q V W S) asRef inst b (fun i => (stages i).map sT) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have reads : ∀ p ∈ (traceOf asRef inst stages k).1 ++
        (stepsOf asRef inst (traceOf asRef inst stages k).2 (stages k)).1, _ := reads
    rw [List.range_succ, List.foldl_append, ← ih fun p hp => reads p (List.mem_append_left _ hp)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← steps_eq asRef inst same _ _ fun p hp => reads p (List.mem_append_right _ hp)]
    simp [traceOf]

theorem src_eq (entropy : E) (tr : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) :
    srcOf EInst entropy tr = clSrc EInst entropy (tr.map pT) := by
  unfold srcOf
  congr 1
  · funext i
    rw [List.getElem?_map]
    cases tr[i]? <;> rfl
  · funext start count
    have hm : (tr.map pT).map (·.1) = tr.map (·.1) := by
      rw [List.map_map]; rfl
    rw [List.length_map, hm]
    unfold contextAt
    cases (List.range tr.length).find? _ with
    | none => rfl
    | some j =>
      dsimp only
      rw [List.getElem?_map]
      cases tr[j]? <;> rfl

theorem event_eq (c : Client B M O Q V W S) (t : Timer) :
    eventOf asRef inst c t = clEventOf asRef inst c t := by
  cases t with
  | Choose =>
    unfold eventOf rowsOf
    generalize (inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref c.offers).match = r
    cases r <;> rfl
  | _ => rfl

theorem pumped_eq (entropy : E) {fuel : Nat} {c c' : Client B M O Q V W S}
    {rest : List (Stage (Client B M O Q V W S))}
    (h : Pumped asRef cl inst EInst entropy fuel c c' rest) :
    clPumped (Client B M O Q V W S) asRef cl inst EInst entropy fuel c c' (rest.map sT) := by
  induction h with
  | spent c => exact ⟨rfl, rfl⟩
  | idle fuel c hf => exact Or.inl ⟨hf, rfl, rfl⟩
  | fired fuel c c₁ c' rest t ht hf _ ih =>
    right
    rw [ht, hf]
    simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', exists_and_left] at ih ⊢
    exact ⟨rest.map sT, ih, by rw [← event_eq]; rfl⟩

/-- The head of a nonempty cut determines all three witnesses. -/
private theorem cut_head {C : Type} (own : C → Option Dhcp.ClientEvent → Prop)
    (pump : C → List (C × Option Dhcp.ClientEvent × C) → Prop)
    (c mid : C) (event : Option Dhcp.ClientEvent) (tail : List (C × Option Dhcp.ClientEvent × C))
    (run : pump mid tail) (first : own mid event) :
    ∃ x e rest, own x e ∧ pump x rest ∧ (c, event, mid) :: tail = (c, e, x) :: rest := by
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, ← and_assoc, exists_eq_right']
  rw [exists_comm]
  simp only [exists_eq_right', first, run, and_self]

/-- Each local operation gives the same cut when stages are triples. -/
theorem part_eq (entropy : E) {c c' : Client B M O Q V W S} {a : Action B}
    {o : Observation B} {ss : List (Stage (Client B M O Q V W S))}
    : CallSpec asRef cl inst EInst entropy c a o c' ss →
    clStagesOf (Client B M O Q V W S) asRef cl inst EInst entropy c a o c' (ss.map sT) := by
  intro hp
  cases hp
  case idle hu =>
    left
    refine ⟨?_, rfl, rfl⟩
    exact hu
  all_goals
    rename_i pump
    right
    rw [List.map_cons]
    refine cut_head _ _ _ _ _ _ (pumped_eq asRef cl inst EInst entropy pump) ?_
  case tick =>
    exact ⟨rfl, rfl, by assumption, rfl⟩
  case receive => exact ⟨rfl, by assumption, rfl⟩
  case probe =>
    rename_i addr r mid rest within room checks result
    exact ⟨rfl, checks, result, by cases r <;> rfl⟩
  case command => exact ⟨rfl, by assumption, rfl⟩
  case give =>
    rename_i x q ra rest within pop ahead
    simp [pop]

end Views

end ClientViews

open ClientViews

/-- The client's top theorem, stated against the RFC spec alone: every run
of the translated client from `Builder::build_in`, for every builder it
accepts, every lawful memory and every entropy source, is cut into stages
whose trace `Dhcp.ClientRunOk` allows, and after every call no deadline of
the spec is overdue. -/
theorem client_meets_rfc_rfc : clRunsRfc clPublic @Client.wake := by
  intro A B M O Q V W S E asRef cl inst EInst offers outputs values _ scratch hcl b opened arenas c0 hnew
    entropy n st act obs h0 hstep htime hbuilt
  subst h0
  obtain ⟨N, vals, made, opened_eq⟩ := DhcpEffect.build_in_ok outputs values hnew
  obtain ⟨hinv, hquiet⟩ := made_ok asRef cl inst EInst made entropy
  obtain ⟨run⟩ := run_meets asRef cl inst EInst
    (DhcpClientTop.stage_contracts asRef cl inst EInst) hcl ⟨offers, scratch, values⟩
    (st 0).config vals entropy n st act obs hinv hquiet hstep htime hbuilt
  let stages := run.stages
  have hok := run.allowed
  have hdue := run.due
  have same := same_of_made inst made
  refine ⟨pol_random_must, fun i => (stages i).map sT, fun i hi => ?_, ?_⟩
  · have spec := run.cuts i hi
    have origin : (st i).config.opened_ms.val = opened.micros.val / 1000 := by
      rw [run.settings i hi.le, opened_eq]
    dsimp only
    unfold stages
    generalize act i = a, obs i = o, st (i + 1) = last, run.stages i = ss at spec ⊢
    cases spec with
    | refused reason => exact .refused (by rw [← origin]; exact reason)
    | returned reason => exact .returned (by rw [← origin]; exact reason)
    | step time run => exact .step (by rw [← origin]; exact time) (part_eq asRef cl inst EInst entropy run)
    | receive time run => exact .receive (by rw [← origin]; exact time) (part_eq asRef cl inst EInst entropy run)
    | timed time later advance run =>
      rw [List.map_append]
      exact .timed (by rw [← origin]; exact time) later (part_eq asRef cl inst EInst entropy advance) (part_eq asRef cl inst EInst entropy run)
    | probe run => exact .probe (part_eq asRef cl inst EInst entropy run)
    | command run => exact .command (part_eq asRef cl inst EInst entropy run)
    | give run => exact .give (part_eq asRef cl inst EInst entropy run)
  · dsimp only
    have hmap : ∀ k, ((traceOf asRef inst stages k).1.map pT).map (·.1) =
        (traceOf asRef inst stages k).1.map (·.1) := fun k => by rw [List.map_map]; rfl
    have trace : ∀ k ≤ n, (clTrace B (Client B M O Q V W S) asRef inst b
        (fun i => (stages i).map sT) k).1 = (traceOf asRef inst stages k).1.map pT := fun k hk => by
      obtain ⟨U, longer⟩ := traceOf_prefix asRef inst stages k n hk
      rw [← trace_eq asRef inst same stages k fun p hp =>
        run.reads p (longer ▸ List.mem_append_left _ hp)]
    rw [src_eq, same.htype, same.hw, same.known_server, ← hmap] at hok
    rw [src_eq] at hdue
    rw [trace n le_rfl]
    refine ⟨hok, fun k hk => ⟨by rw [trace k hk]; exact hmap k ▸ hdue k hk, fun wake answer => ?_⟩⟩
    obtain ⟨said, ran, value⟩ := DhcpClientTimers.wake_spec asRef cl inst (st k)
    obtain rfl := DhcpEffect.ok_inj (ran.symm.trans answer)
    obtain ⟨w, next, value⟩ := Option.map_eq_some_iff.1 value.symm
    have config : (st k).config.opened_ms.val = opened.micros.val / 1000 := by
      rw [run.settings k hk, opened_eq]
    have := run.ahead k hk w next
    dsimp only at value
    rw [← value, config]
    omega

#print axioms client_meets_rfc_rfc

end DhcpEngineRfc
