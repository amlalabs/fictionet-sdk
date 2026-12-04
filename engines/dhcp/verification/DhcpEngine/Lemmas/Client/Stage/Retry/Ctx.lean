import DhcpEngine.Lemmas.Client.Stage.Retry.Start

/-! # The exchange a retransmission continues

In SELECTING, REQUESTING, REBOOTING and INFORMING a retransmission is a
retry of the outstanding exchange (`Dhcp.clientRetryContext`): it comes at
the moment the backoff set for it, which no deadline of the run passed
(`retry_deadline`), and it sets the moment of the next one from the draw it
takes (`retry_next`, RFC 2131 §4.1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

theorem u64_of_val (v : U64) : (⟨BitVec.ofNat 64 v.val⟩ : U64) = v := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 64 v.val).toNat = v.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := v.hBounds; simpa using this)

section RetryCtx

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The exchange outstanding before a retransmission in a waiting phase, and
its moment: the clock. -/
theorem retry_due (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hwait : (stateOf asRef inst c g).retryWaiting = true)
    (hnext : reachedB c.now c.next_at = true) :
    ∃ start count sent, Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) ∧
      c.tries.val = count + 1 ∧
      sent + pol count ((srcOf EInst entropy T).jitter start count) = c.now.val := by
  have hsome := hinv.ctx_some hwait
  obtain ⟨⟨start, count, sent⟩, hctx⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨htries, -, t0, ⟨hnt, ht0⟩⟩ := hinv.retry start count sent hctx
  refine ⟨start, count, sent, ⟨hctx, htries, ?_⟩⟩
  obtain ⟨t1, ht1, hle⟩ := reachedB_true c.now c.next_at hnext
  rw [hnt] at ht1
  obtain rfl := Option.some.inj ht1
  have hne : T.map (·.1) ≠ [] := by
    intro h; rw [h, clientRetryContext_nil] at hctx; cases hctx
  obtain ⟨p, hp⟩ : ∃ p, (T.map (·.1)).getLast? = some p := by
    cases h : (T.map (·.1)).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some p => exact ⟨p, rfl⟩
  have hmem : p ∈ (T.map (·.1)).getLast? := hp
  obtain ⟨hps, -⟩ := hinv.last_state p hmem
  obtain ⟨-, -, hd⟩ := hinv.due p hmem
  have := hd (by rw [hps]; exact hwait) start count sent hctx
  omega

/-- A retransmission in a waiting phase meets
`Dhcp.ClientRetryDeadlineMust`: it comes at the deadline of the outstanding
exchange. -/
theorem retry_deadline (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hwait : (stateOf asRef inst c g).retryWaiting = true)
    (hnext : reachedB c.now c.next_at = true)
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hre : r.e = .retransmit c.now.val) :
    Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ [(r, st)])) pol (T.map (·.1)) r := by
  obtain ⟨start, count, sent, ⟨hctx, -, hdl⟩⟩ :=
    retry_due asRef inst EInst config vals entropy c g T hinv hwait hnext
  unfold Dhcp.ClientRetryDeadlineMust
  rw [hctx]
  intro _
  have hj := srcOf_jitter_ctx EInst entropy T [(r, st)] T.length (le_refl _) start count sent
    (by rw [List.take_of_length_le (by simp)]; exact hctx)
  rw [hj, hdl, hre]
  refine ⟨le_refl _, fun _ => le_refl _, (fun h => by cases h), fun _ => Or.inl rfl⟩

/-- After a retransmission in a waiting phase that stays waiting, the
exchange counts one more retransmission, from the clock, and the next one
comes at the moment the draw the step took sets (`Inv.retry`). -/
theorem retry_next (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hwait : (stateOf asRef inst c g).retryWaiting = true)
    (hnext : reachedB c.now c.next_at = true)
    (r : Dhcp.ClientRunStep) (hre : r.e = .retransmit c.now.val)
    (hout : r.out.isEmpty = false) (hwait' : r.s'.retryWaiting = true)
    (st : Stage (Client B M V D W S OFFERS OUT)) (eiS : U64) (x : U64) (t : U64)
    (hei : st.after.entropy_index.val = eiS.val + 1)
    (hb : EInst.bounded entropy eiS 2000#u64 = ok x)
    (htries : c₁.tries.val = c.tries.val + 1) (hcand : c₁.candidate = none)
    (hnt : c₁.next_at = some t)
    (ht : t.val = c.now.val + retryCenter c.tries.val - 1000 + min x.val 2000) :
    (∀ start count sent,
      Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
        some (start, count, sent) →
      c₁.tries.val = count + 1 ∧ c₁.candidate = none ∧
      ∃ t, c₁.next_at = some t ∧
        t.val = sent + pol count ((srcOf EInst entropy (T ++ [(r, st)])).jitter start count)) ∧
    (Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1))).isSome = true ∧
    (∀ start count sent,
      Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
        some (start, count, sent) → sent = c.now.val) := by
  obtain ⟨start, count, sent, ⟨hctx, htc, -⟩⟩ :=
    retry_due asRef inst EInst config vals entropy c g T hinv hwait hnext
  have hctx' : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
      some (start, count + 1, c.now.val) := by
    rw [List.map_append, List.map_singleton, clientRetryContext_concat, hctx]
    unfold ctxStep
    rw [hwait', hout, hre]
    rfl
  refine ⟨fun s1 c1 t1 h => ?_, by rw [hctx']; rfl, fun s1 c1 t1 h => ?_⟩
  · rw [hctx'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by omega, hcand, t, ⟨hnt, ?_⟩⟩
    have hj := jitter_last EInst entropy T r st start (count + 1) c.now.val hctx'
      (next_ctx T start count sent hctx)
    rw [hj]
    have hidx : (⟨BitVec.ofNat 64 (st.after.entropy_index.val - 1)⟩ : U64) = eiS := by
      rw [hei, Nat.add_sub_cancel]
      exact u64_of_val eiS
    unfold drawAt
    rw [hidx, hb, Result.match.ok]
    unfold pol
    have hm : min x.val 2000 < 2 ^ 32 := by omega
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right x.val 2000) (by decide))]
    rw [ht, htc]
    have : 1000 ≤ retryCenter (count + 1) := by
      unfold retryCenter; have := Nat.one_le_two_pow (n := count + 1); omega
    omega
  · rw [hctx'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2.symm


/-- Result of a backoff retransmission outside `Selecting`: queues the send and
schedules the next retry from the backoff draw. -/
structure RetryBackoffInv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (x : U32)
    (i ei2 : U64) (kind : Kind) where
  send : Send
  outputs : fictionet_core.queue.Queue (Output B) OUT
  next_at : U64
  ei' : U64
  draw : U64
  client_eq : c₁ = { c with
    xid := x, last_xid := some x, entropy_index := ei', tries := i,
    request_at := retryOrigin c x, known_tried := true, outputs := outputs, next_at := some next_at }
  message : Client.message asRef cl inst (retryClient c x i ei2) kind = ok send
  queue_holds : QueueProofs.Holds outputs (itemsOf c.outputs ++ [.Send send])
  ei'_val : ei'.val = ei2.val + 1
  bounded_ok : EInst.bounded entropy ei2 2000#u64 = ok draw
  next_at_val : next_at.val = c.now.val + retryCenter c.tries.val - 1000 + min draw.val 2000

theorem retry_backoff_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (x : U32)
    (i ei2 : U64) (kind : Kind) (hk : kind ≠ .Discover)
    (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (hroom : (itemsOf c.outputs).length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : ei2.val < 2 ^ 63) (hi : i.val = c.tries.val + 1)
    (hsend : Client.retry_send asRef cl inst EInst (retryClient c x i ei2) entropy c.xid = ok c₁)
    (hph : c.phase ≠ .Selecting)
    (hres : Client.resend asRef cl inst (retryClient c x i ei2) = ok (.Backoff kind)) :
    Nonempty (RetryBackoffInv asRef cl inst EInst entropy c c₁ x i ei2 kind) := by
  obtain ⟨rsp⟩ := retry_send_split asRef cl inst EInst entropy
    (retryClient c x i ei2) c₁ c.xid hsend
  have hc₃ : rsp.prepared = retryClient c x i ei2 := rsp.non_selecting hph
  have hr := rsp.resend_ok
  rw [hc₃, hres] at hr
  obtain ⟨c₄, he4, hsr⟩ := rsp.backoff_branch _ (ok_inj hr).symm
  rw [hc₃] at he4
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst (retryClient c x i ei2) c₄ kind
    (itemsOf c.outputs) hq hroom hk he4
  obtain ⟨t, ei', xb, ⟨hc₁, hei', hb, ht⟩⟩ := schedule_retry_inv asRef cl inst EInst entropy
    { retryClient c x i ei2 with outputs := q' } c₁ hn he hsr
  exact ⟨{
    send := send, outputs := q', next_at := t, ei' := ei', draw := xb
    client_eq := by rw [hc₁]; rfl
    message := hm, queue_holds := hq', ei'_val := hei', bounded_ok := hb
    next_at_val := by
      rw [ht]
      show c.now.val + retryCenter (i.val - 1) - 1000 + min xb.val 2000 = _
      rw [hi, Nat.add_sub_cancel]
  }⟩

/-- A waiting phase's state with no lease under check waits for an answer. -/
theorem waiting_of (c : Client B M V D W S OFFERS OUT) (g : Ghost) (hc : c.candidate = none)
    (hp : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Informing) : (stateOf asRef inst c g).retryWaiting = true := by
  rcases hp with hp | hp | hp | hp <;>
    simp [stateOf, hp, hc, phaseOf, Dhcp.ClientState.retryWaiting]

end RetryCtx

end DhcpClientStageRenew
