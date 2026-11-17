import DhcpEngineSpec.Behavior
import DhcpEngineSpec.ServerRunSemantics

namespace DhcpEngineSpec.SemanticSatisfiable

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Dhcp

private def dataLength (xs : List (UInt8 × Bytes)) : Nat :=
  (xs.map (fun p => p.2.length)).sum

private theorem dataLength_nil : dataLength [] = 0 := rfl

private theorem dataLength_append (a b : List (UInt8 × Bytes)) :
    dataLength (a ++ b) = dataLength a + dataLength b := by
  simp [dataLength]

private theorem scan_dataLength_aux (n : Nat) : ∀ b : Bytes, b.length ≤ n →
    dataLength (scan b).insts ≤ b.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb
    cases b with
    | nil => simp [scan, dataLength]
    | cons c rest =>
      rw [scan.eq_def]
      dsimp only
      split
      · exact (ih rest.length (by simp_all) rest (by rfl)).trans (by simp)
      · split
        · simp [dataLength]
        · cases rest with
          | nil => simp [dataLength]
          | cons l data =>
            dsimp only
            split
            · have h := ih (data.drop l.toNat).length
                (by simp only [List.length_drop, List.length_cons] at *; omega)
                (data.drop l.toNat) (by rfl)
              simp only [dataLength, List.map_cons, List.sum_cons,
                List.length_take, List.length_cons] at *
              have hd : (data.drop l.toNat).length = data.length - l.toNat := List.length_drop
              omega
            · simp [dataLength]

private theorem scan_dataLength (b : Bytes) : dataLength (scan b).insts ≤ b.length :=
  scan_dataLength_aux b.length b (by rfl)

private theorem filter_dataLength (xs : List (UInt8 × Bytes)) (c : UInt8) :
    dataLength (xs.filter (fun p => p.1 == c)) ≤ dataLength xs := by
  induction xs with
  | nil => simp [dataLength]
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp_all [dataLength]
    omega

private theorem joined_length (xs : List (UInt8 × Bytes)) :
    (xs.foldr (fun p acc => p.2 ++ acc) []).length = dataLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.foldr, List.length_append,
      dataLength, List.map_cons, List.sum_cons] using congrArg (x.2.length + ·) ih

private theorem collect_length {xs : List (UInt8 × Bytes)} {c : UInt8} {v : Bytes}
    (h : collect xs c = some v) : v.length ≤ dataLength xs := by
  unfold collect at h
  split at h
  · cases h
  · cases h
    rw [joined_length]
    exact filter_dataLength xs c

private theorem overloaded_dataLength {a : Area} {err : Reject} {b : Bytes} {r : AreaScan}
    (h : scanOverloaded a err b = .ok r) : dataLength r.insts ≤ b.length := by
  unfold scanOverloaded at h
  cases hs : (scan b).stop <;> simp only [hs] at h
  all_goals cases h
  all_goals exact scan_dataLength b

private theorem decoded_option_length {b : Bytes} {rd : Reading} {c : UInt8} {v : Bytes}
    (h : decode b = .ok rd) (hv : rd.msg.opts c = some v) : v.length ≤ b.length + 192 := by
  unfold decode at h
  by_cases hs : b.length < optionsOffset + 4
  · simp only [hs, ↓reduceIte, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  · by_cases hl : 65507 < b.length
    · simp only [hs, hl, ↓reduceIte, bind, Except.bind, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at h
    · have hop : (byteAt b 0).toNat = 1 ∨ (byteAt b 0).toNat = 2 := by
        by_contra hn
        have h1 : (byteAt b 0).toNat ≠ 1 := fun x => hn (.inl x)
        have h2 : (byteAt b 0).toNat ≠ 2 := fun x => hn (.inr x)
        simp only [hs, hl, ↓reduceIte, bind, Except.bind, throw,
          throwThe, MonadExceptOf.throw] at h
        cases h
      rcases hop with hop | hop <;>
        simp only [hs, hl, hop, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      all_goals
        by_cases hh : 16 < (byteAt b 2).toNat
        · simp only [hh, ↓reduceIte, throw,
            throwThe, MonadExceptOf.throw, reduceCtorEq] at h
        · by_cases hc : slice b optionsOffset 4 ≠ cookie
          · simp only [hh, hc, ↓reduceIte, throw,
              throwThe, MonadExceptOf.throw, reduceCtorEq, ne_eq, not_false_eq_true] at h
          · simp only [hh, hc, ↓reduceIte] at h
            cases host : (scan (b.drop (optionsOffset + 4))).stop <;>
              simp only [host, throw, throwThe,
                MonadExceptOf.throw, reduceCtorEq] at h
            all_goals
              cases hov : overloadOf (scan (b.drop (optionsOffset + 4))).insts with
              | error e => simp only [hov, reduceCtorEq] at h
              | ok ov =>
                simp only [hov] at h
                cases huf : usesFile ov <;> cases hus : usesSname ov <;>
                  simp only [huf, hus, Bool.false_eq_true, ↓reduceIte] at h
                all_goals
                  repeat' (split at h <;> try simp only [Except.ok.injEq, reduceCtorEq] at h)
                  all_goals
                    subst rd
                    have hvbound := collect_length hv
                    have hmain := scan_dataLength (b.drop (optionsOffset + 4))
                    try
                      have hfile := overloaded_dataLength (a := .file) (err := .fileOverrun) (b := slice b fileOffset 128) (by assumption)
                    try
                      have hsname := overloaded_dataLength (a := .sname) (err := .snameOverrun) (b := slice b snameOffset 64) (by assumption)
                    simp only [dataLength_append, dataLength_nil] at hvbound
                    simp only [List.length_drop, slice, List.length_take] at *
                    omega

private def longId : Bytes := List.replicate 800 1

private def longInstances : List (UInt8 × Bytes) :=
  [(53, [8]), (57, [2, 64])] ++ List.replicate 4 (61, List.replicate 200 1)

private def longInform : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with
    ciaddr := 0xc000020a
    opts := collect longInstances }

private def longPayload : Bytes :=
  [1, 1, 6, 0, 18, 52, 86, 120, 0, 0, 128, 0, 192, 0, 2, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++ cookie ++
    [53, 1, 8, 57, 2, 2, 64] ++
    (List.replicate 4 ([61, 200] ++ List.replicate 200 1)).flatten ++ [255]

theorem longInform_conforms : Conforms longPayload longInform := by
  refine ⟨⟨longInform, longInstances, []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem longInform_requestOk : ServerRequestOk longInform := by
  refine ⟨longPayload, .inform 0xc000020a, longInform_conforms, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro c
  unfold clientOptionRule Req.mustHold
  split <;> decide +revert +kernel

theorem longInform_no_reply (self : IPv4 → Prop) :
    ¬ ∃ m b, Conforms b m ∧ ServerSendMust self (.ackInform longInform) m ∧
      ServerBytesMust (.ackInform longInform) b := by
  rintro ⟨m, b, ⟨rd, hdec, hmsg, _⟩, hsend, hbytes⟩
  rcases hsend with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hecho, _, _⟩
  have hid := hecho longId (by rfl)
  have hlen := decoded_option_length hdec (by simpa only [hmsg] using hid)
  have hsize : b.length + 28 ≤ 576 := hbytes.2
  have hidlen : longId.length = 800 := by rfl
  omega

/-- The old unconditional INFORM obligation, retained separately from
the corrected step relation. -/
def UnconditionalInformMust {σ : Type}
    (step : σ → Nat → IPv4 → ServerDb → Dhcp.Message →
      Option (ServerSend × Dhcp.Message × Bytes × Dhcp.Dest) × ServerDb) : Prop :=
  ∀ st now iface db req, ServerRequestOk req → req.msgType = some .inform →
    (step st now iface db req).1.isSome

/-- The intermediate core-only INFORM rule, frozen so its false progress
claim remains expressible after the complete reply contract is used. -/
def CoreOnlyInformStep (self : IPv4 → Prop) (db : ServerDb) (req : Dhcp.Message)
    (reply : Option (ServerSend × Dhcp.Message)) (db' : ServerDb) : Prop :=
  db.sameLeases db' ∧
    ((reply = none ∧ ¬ ∃ m b, Conforms b m ∧
      ServerSendMust self (.ackInform req) m ∧ ServerBytesMust (.ackInform req) b) ∨
     ∃ m, reply = some (.ackInform req, m))

/-- Every nonempty engine state space encounters a conforming request
for which unconditional response conflicts with echoing and response size. -/
theorem unconditional_inform_conflict {σ : Type} [Nonempty σ]
    (self : IPv4 → Prop) (cfg : Dhcp.ServerConfig)
    (step : σ → Nat → IPv4 → ServerDb → Dhcp.Message →
      Option (ServerSend × Dhcp.Message × Bytes × Dhcp.Dest) × ServerDb) :
    ¬ (ServerImplOk self cfg step ∧ UnconditionalInformMust step) := by
  rintro ⟨himpl, halways⟩
  let db : ServerDb := ⟨fun _ => none, fun _ => False, fun _ => none⟩
  let st := Classical.choice (inferInstance : Nonempty σ)
  have hsome := halways st 0 0xc0000201 db longInform longInform_requestOk (by rfl)
  have hcorrect := himpl.1 st 0 0xc0000201 db longInform longInform_requestOk
  cases hout : step st 0 0xc0000201 db longInform with
  | mk reply db' =>
    rw [hout] at hsome hcorrect
    cases reply with
    | none => cases hsome
    | some out =>
      rcases out with ⟨kind, m, bytes, dest⟩
      have hstep := hcorrect.1
      change db.sameLeases db' ∧
        ((some (kind, m) = none ∧ _) ∨ ∃ reply, some (kind, m) = some (.ackInform longInform, reply)) at hstep
      rcases hstep.2 with hnone | ⟨reply, hreply⟩
      · cases hnone.1
      · have hkind : kind = .ackInform longInform := by
          exact congrArg Prod.fst (Option.some.inj hreply)
        subst kind
        obtain ⟨want, _, hencode⟩ := (hcorrect.2 _ rfl).1
        exact longInform_no_reply self ⟨m, bytes, hencode.1, hencode.2.1, hencode.2.2.2.2.1⟩

/-- The corrected specification permits a refusal exactly because no
mandatory ACK can fit; all lease state is retained. -/
theorem longInform_refused (self : IPv4 → Prop) (cfg : Dhcp.ServerConfig)
    (now : Nat) (iface : IPv4) (db : ServerDb) :
    ServerStep self cfg now iface db longInform none db := by
  change db.sameLeases db ∧ ((none = none ∧ _) ∨ _)
  refine ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
  rintro ⟨⟨kind, m, bytes, dest⟩, hkind, hreply⟩
  change kind = .ackInform longInform at hkind
  subst kind
  obtain ⟨want, _, hencode⟩ := hreply.1
  exact longInform_no_reply self ⟨m, bytes, hencode.1, hencode.2.1, hencode.2.2.2.2.1⟩

/-- A representable mandatory ACK still forces an INFORM reply. The
refusal case cannot suppress the server's ordinary progress obligation. -/
theorem inform_reply_required {self : IPv4 → Prop} {cfg : Dhcp.ServerConfig}
    {now : Nat} {iface : IPv4} {db db' : ServerDb} {req : Dhcp.Message}
    {out : Option (ServerSend × Dhcp.Message)}
    (hop : req.op = .bootRequest) (htype : req.msgType = some .inform)
    (possible : ∃ x, x.1 = .ackInform req ∧ ServerReplyOk self cfg iface db req x)
    (h : ServerStep self cfg now iface db req out db') :
    ∃ m, out = some (.ackInform req, m) := by
  simp only [ServerStep, hop, htype] at h
  rcases h.2 with ⟨_, impossible⟩ | reply
  · exact (impossible possible).elim
  · exact reply

private def ordinaryInform : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with
    ciaddr := 0xc000020a
    opts := collect [(53, [8]), (57, [2, 64])] }

private def ordinaryAck : Dhcp.Message :=
  { ordinaryInform with
    op := .bootReply
    opts := collect [(53, [5]), (54, [192, 0, 2, 1])] }

private def ordinaryAckPayload : Bytes :=
  [2, 1, 6, 0, 18, 52, 86, 120, 0, 0, 128, 0, 192, 0, 2, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++ cookie ++
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 255]

private theorem ordinaryAck_decodes : decode ordinaryAckPayload =
    .ok ⟨ordinaryAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩ := by
  with_unfolding_all rfl

private theorem ordinaryAck_must :
    ServerSendMust (· = 0xc0000201) (.ackInform ordinaryInform) ordinaryAck := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, trivial, rfl, rfl,
    rfl, rfl, rfl, ?_, ?_, ⟨0xc0000201, rfl, rfl⟩, trivial⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    cases h

theorem ordinaryInform_has_reply :
    ∃ m b, Conforms b m ∧ ServerSendMust (· = 0xc0000201) (.ackInform ordinaryInform) m ∧
      ServerBytesMust (.ackInform ordinaryInform) b := by
  refine ⟨ordinaryAck, ordinaryAckPayload,
    ⟨⟨ordinaryAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩,
      ordinaryAck_decodes, rfl, rfl⟩, ordinaryAck_must, ?_⟩
  constructor
  · intro rd h
    rw [ordinaryAck_decodes] at h
    cases h
    decide
  · change ordinaryAckPayload.length + 28 ≤ 576
    decide

/-- An ordinary INFORM takes the accepting branch and emits its ACK;
the same mandatory-reply rule prevents refusing this request. -/
theorem ordinaryInform_accepted_core (db : ServerDb) :
    CoreOnlyInformStep (· = 0xc0000201) db ordinaryInform
      (some (.ackInform ordinaryInform, ordinaryAck)) db ∧
    ¬ CoreOnlyInformStep (· = 0xc0000201) db ordinaryInform none db := by
  constructor
  · exact ⟨⟨rfl, rfl⟩, Or.inr ⟨ordinaryAck, rfl⟩⟩
  · intro h
    rcases h.2 with ⟨_, impossible⟩ | ⟨m, impossible⟩
    · exact impossible ordinaryInform_has_reply
    · cases impossible

private def ordinaryDest : Dhcp.Dest := ⟨some 0xc0000201, 0xc000020a, 68, false, none, 20⟩

theorem ordinaryInform_full_reply (db : ServerDb) :
    ServerReplyOk (· = 0xc0000201) ServerRunSemantics.config 0xc0000201 db ordinaryInform
      (.ackInform ordinaryInform, ordinaryAck, ordinaryAckPayload, ordinaryDest) := by
  have hc : Conforms ordinaryAckPayload ordinaryAck :=
    ⟨⟨ordinaryAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩, ordinaryAck_decodes, rfl, rfl⟩
  have hb : ServerBytesMust (.ackInform ordinaryInform) ordinaryAckPayload := by
    constructor
    · intro rd h
      rw [ordinaryAck_decodes] at h
      cases h
      decide
    · change ordinaryAckPayload.length + 28 ≤ 576
      decide
  refine ⟨⟨fun _ => none, ?_, hc, ordinaryAck_must, ?_, ?_, hb, ?_⟩,
    ?_, Dhcp.Interface.datagramSize_of_conforms ordinaryDest rfl hc, ?_, ?_, ?_⟩
  · simp [Dhcp.ServerConfig.SelectOk, Dhcp.ServerConfig.choices, Dhcp.ServerConfig.hostReq,
      Dhcp.ServerConfig.later, ServerRunSemantics.config]
  · intro a b ha
    cases ha
  · exact ServerRunSemantics.no_selected_parameters (by rfl)
  · intro l h
    cases h
  · exact ⟨rfl, rfl, rfl⟩
  · change ordinaryAckPayload.length + 20 + 8 ≤ 576
    decide
  · exact ⟨0xc0000201, rfl, rfl⟩
  · exact ⟨0xc0000201, rfl, rfl, rfl⟩

/-- A core-encodable reply alone cannot justify the former progress claim:
the server may have no own identifier reachable from that client subnet. -/
theorem ordinary_core_does_not_imply_full (db : ServerDb) :
    (∃ m b, Conforms b m ∧ ServerSendMust (· = 0xc0000201) (.ackInform ordinaryInform) m ∧
      ServerBytesMust (.ackInform ordinaryInform) b) ∧
    ¬ ∃ x, x.1 = .ackInform ordinaryInform ∧
      ServerReplyOk (· = 0xc0000201)
        { ServerRunSemantics.config with reachable := fun _ _ => False }
        0xc0000201 db ordinaryInform x := by
  refine ⟨ordinaryInform_has_reply, ?_⟩
  rintro ⟨x, _, h⟩
  obtain ⟨a, _, impossible⟩ := h.2.2.2.2.2
  exact impossible

/-- A coherent configured server actually emits a fully valid INFORM ACK.
The refusal branch cannot be taken when this whole reply is possible. -/
theorem ordinaryInform_accepted (now : Nat) (db : ServerDb) :
    ServerStepOk (· = 0xc0000201) ServerRunSemantics.config now 0xc0000201 db ordinaryInform
      (some (.ackInform ordinaryInform, ordinaryAck, ordinaryAckPayload, ordinaryDest)) db ∧
    ¬ ServerStep (· = 0xc0000201) ServerRunSemantics.config now 0xc0000201 db
      ordinaryInform none db := by
  have hp := ordinaryInform_full_reply db
  constructor
  · exact ⟨⟨⟨rfl, rfl⟩, Or.inr ⟨ordinaryAck, rfl⟩⟩, fun _ h => by cases h; exact hp⟩
  · intro h
    obtain ⟨m, hm⟩ := inform_reply_required rfl rfl ⟨_, rfl, hp⟩ h
    cases hm

#print axioms longInform_conforms
#print axioms longInform_requestOk
#print axioms longInform_no_reply
#print axioms unconditional_inform_conflict
#print axioms longInform_refused
#print axioms inform_reply_required
#print axioms ordinaryInform_has_reply
#print axioms ordinaryInform_accepted_core
#print axioms ordinaryInform_full_reply
#print axioms ordinary_core_does_not_imply_full
#print axioms ordinaryInform_accepted

end DhcpEngineSpec.SemanticSatisfiable
