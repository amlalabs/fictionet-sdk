import DhcpEngine.Lemmas.Client.Stage.Renew.Code

/-! # A stage that is one step

The lease timers and the retransmission each make one RFC step. This module
reduces their contract to that step: `stageConcl_one` asks for `Inv` after
the step and `StepOk` of the step alone, and `stepOk_last` reads `StepOk` of
the last step of a run from the step and the run before it. It also has the
code facts those stages share: `Client.fire` on a due T1, T2 or
retransmission, the configured known server, and a host address being no
broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section Step

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A stage that is one step meets its contract when the step keeps `Inv`
and meets `StepOk`. -/
theorem stageConcl_one (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (c c₁ : Client B M V D W S OFFERS OUT) (e : Dhcp.ClientEvent)
    (hinv : Inv asRef inst EInst config vals entropy c₁ (stepsOf asRef inst g [⟨c, some e, c₁⟩]).2
      (T ++ (stepsOf asRef inst g [⟨c, some e, c₁⟩]).1))
    (hstep : ∀ hi : T.length < (T ++ (stepsOf asRef inst g [⟨c, some e, c₁⟩]).1).length,
      StepOk EInst config vals entropy (T ++ (stepsOf asRef inst g [⟨c, some e, c₁⟩]).1) T.length hi) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some e, c₁⟩ := by
  refine ⟨hinv, fun i hi hle => ?_⟩
  have hlen : (stepsOf asRef inst g [⟨c, some e, c₁⟩]).1.length = 1 := by
    rw [stepsOf_one]; rfl
  have hi' := hi
  rw [List.length_append, hlen] at hi'
  obtain rfl : i = T.length := by omega
  exact hstep hi

/-- `StepOk` of the last step of a run, from the step and the run before
it. -/
theorem stepOk_last (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hstep : Dhcp.ClientStepOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
      (config.known_server.map ofU32) r.s r.e r.s' r.out)
    (hsess : ∀ x ∈ r.out, SessionFacts (sessionCid config vals) (sessionPrl config vals) x.2.1)
    (hxid : Dhcp.XidMust id (wordAt EInst entropy st.before.entropy_index)
      (Dhcp.lastXid (T.map (·.1))) r)
    (hretry : Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ [(r, st)])) pol
      (T.map (·.1)) r)
    (hhead : T = [] → r.e.isStart = true ∧ r.s.lease = none ∧
      (r.s.phase = .init ∨ r.s.phase = .initReboot))
    (hlink : ∀ p, (T.map (·.1)).getLast? = some p →
      p.s' = r.s ∧ Dhcp.ClientDeadlineMust p.e.time r ∧ p.e.time ≤ r.e.time)
    (hi : T.length < (T ++ [(r, st)]).length) :
    StepOk EInst config vals entropy (T ++ [(r, st)]) T.length hi := by
  have hget : (T ++ [(r, st)])[T.length] = (r, st) := by simp
  have htake : ((T ++ [(r, st)]).map (·.1)).take T.length = T.map (·.1) := by simp
  refine { step := ?_, session := ?_, xid := ?_, retry := ?_, head := ?_, link := ?_ }
  · rw [hget]; exact hstep
  · rw [hget]; exact hsess
  · rw [hget, htake]
    have hw : (srcOf EInst entropy (T ++ [(r, st)])).xid T.length =
        wordAt EInst entropy st.before.entropy_index := by
      simp [srcOf]
    rw [hw]; exact hxid
  · rw [hget, htake]; exact hretry
  · intro h0
    rw [hget]
    exact hhead (List.length_eq_zero_iff.1 h0)
  · intro j hj hji
    have hjT : j < T.length := by omega
    rw [List.getElem_append_left hjT, hget]
    have hlast : (T.map (·.1)).getLast? = some T[j].1 := by
      rw [List.getLast?_eq_getElem?]
      simp [List.length_map, show T.length - 1 = j by omega]
      exact ⟨T[j].2, List.getElem?_eq_getElem hjT⟩
    exact hlink _ hlast

/-- `Client.fire` on a due T1 or T2 is `Client.begin_renewal`. -/
theorem fire_begin (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (t : Timer) (rb : Bool)
    (ht0 : t = .Renew ∧ rb = false ∨ t = .Rebind ∧ rb = true)
    (ht : Client.timer asRef cl inst c = ok (some t))
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    Client.begin_renewal asRef cl inst EInst c entropy rb = ok c₁ := by
  unfold Client.fire at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok _ _ _ h
  rw [ht] at ho
  obtain rfl := (ok_inj ho).symm
  obtain ⟨⟨o1, address⟩, hl, h⟩ := bind_eq_ok _ _ _ h
  rw [uncurry_apply_pair] at h
  have ho1 : o1 = c.lease := by
    cases hc : c.lease <;> rw [hc] at hl <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hl <;>
      exact hl.1.symm
  rw [with_lease_self c o1 ho1] at h
  rcases ht0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨c', hb, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact hb
  · obtain ⟨c', hb, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact hb

/-- `Client.fire` on a due retransmission, with room for its output, is
`Client.retry`. -/
theorem fire_retry (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT)
    (ht : Client.timer asRef cl inst c = ok (some .Retry))
    (h : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    Client.output_room asRef cl inst c = ok true ∧
      Client.retry asRef cl inst EInst c entropy = ok c₁ := by
  unfold Client.fire at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok _ _ _ h
  rw [ht] at ho
  obtain rfl := (ok_inj ho).symm
  obtain ⟨⟨o1, address⟩, hl, h⟩ := bind_eq_ok _ _ _ h
  rw [uncurry_apply_pair] at h
  have ho1 : o1 = c.lease := by
    cases hc : c.lease <;> rw [hc] at hl <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hl <;>
      exact hl.1.symm
  rw [with_lease_self c o1 ho1] at h
  unfold Client.fire_ordinary at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
  cases b with
  | false => simp at h
  | true =>
    rw [ite_eq_left_of_eq_true _ _ (eq_self true)] at h
    obtain ⟨c', hr, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨hb, hr⟩

/-- A configuration `sound` accepts names only a host address as its known
server. -/
theorem known_host (config : ClientConfig) (out : Usize) (h : sound config out = ok true) :
    ∀ a, config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true := by
  intro a ha
  unfold sound at h
  obtain ⟨⟨o, known⟩, h1, h⟩ := bind_eq_ok _ _ _ h
  rw [ha] at h1
  obtain ⟨k1, hk1, h1⟩ := bind_eq_ok _ _ _ h1
  rw [DhcpEngineValues.host_address_spec] at hk1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h1)
  obtain rfl := ok_inj hk1
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b1, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨i, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b2, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b3, -, h⟩ := bind_eq_ok _ _ _ h
  have h' := ok_inj h
  simp only [Bool.and_eq_true] at h'
  exact h'.1.1.1.1.1.1.1.2

/-- A host address is not the limited broadcast address. -/
theorem host_ne_broadcast (a : U32) (h : Dhcp.hostAddress (ofU32 a) = true) : a ≠ BROADCAST := by
  intro ha
  subst ha
  have hb : ofU32 BROADCAST = Dhcp.limitedBroadcast := DhcpEngineSend.u32Of_broadcast
  rw [hb] at h
  revert h
  decide

end Step

end DhcpClientStageRenew
