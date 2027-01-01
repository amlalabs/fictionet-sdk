import DhcpEngine.Lemmas.Client.Stage.Recv.Fuzz
import DhcpEngine.Lemmas.Client.Stage.Timers.Parts
import DhcpEngine.Lemmas.Client.Run.Top

/-! # A received message as one step of the run

`recv_round`: a receive stage from `c` to `c₁` that queues no message to
send is the spec step `.recv m false now` from `stateOf c g` to
`stateOf c₁ g'` (`g'` the ghost `ghostNext` gives). Given that step, the
deadlines it must not pass and the fields of `Inv` that depend on the
stage, it meets `StageConcl`: the run's facts (last state, last 'xid',
retransmission context and its deadline, `DueLe`) and the step's `StepOk`
follow from the run before it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView

theorem retry_context_snoc_keep (tr : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (h : r.s'.retryWaiting = true) (ho : r.out = []) :
    Dhcp.clientRetryContext (tr ++ [r]) = Dhcp.clientRetryContext tr := by
  unfold Dhcp.clientRetryContext
  rw [List.zipIdx_append, List.foldl_append]
  simp [h, ho]

section Round

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- See the module comment. -/
theorem recv_round (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (c c₁ : Client B M O Q V W S) (msg : Dhcp.Message)
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hnt : T ≠ [])
    (hsend : sendsIn inst c c₁ = [])
    (hnow : c₁.now = c.now)
    (hstep : Dhcp.ClientStep (stateOf asRef inst c g) (.recv msg false c.now.val)
      (stateOf asRef inst c₁ (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ []))
      [])
    (hexp : Dhcp.ClientExpiryMust (stateOf asRef inst c g) (.recv msg false c.now.val))
    (htim : Dhcp.ClientTimersMust (stateOf asRef inst c g) (.recv msg false c.now.val)
      (stateOf asRef inst c₁ (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ [])))
    (hdl : (stateOf asRef inst c g).retryWaiting = true → ∀ start count sent,
      Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) →
      c.now.val < sent + pol count ((srcOf EInst entropy T).jitter start count))
    (hkeep : (stateOf asRef inst c₁
        (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ [])).retryWaiting = true →
      (stateOf asRef inst c g).retryWaiting = true ∧ c₁.tries = c.tries ∧ c₁.candidate = none ∧
        c₁.next_at = c.next_at)
    (hlx : c₁.last_xid = c.last_xid)
    (hcfg : c₁.config = config)
    (hval : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c₁.values = ok vals)
    (hq : Queued inst OUT c₁.outputs (itemsOf inst c₁.outputs))
    (hroom : (itemsOf inst c₁.outputs).length + unchecked c₁ ≤ OUT)
    (hshape : Shape asRef inst c₁)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c₁.scratch = ok sc →
      65507 ≤ sc.val.length)
    (hno : c₁.reboot_rejected = false →
      (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ []).noReuse = [])
    (htried : c₁.phase = .Selecting ∨ c₁.phase = .Requesting ∨ c₁.phase = .Rebooting ∨
      c₁.phase = .Informing →
      (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ []).broadcastTried =
        triedOf c₁)
    (hcol : c₁.phase = .Selecting → ∀ k < c₁.offer_count.val, ∀ o,
      (rowsOf inst c₁.offers)[k]? = some (some o) → msgOf asRef o.message ∈
        (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) c₁ []).offers)
    (hwaits : Waits c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T ⟨c, some (.recv msg false c.now.val), c₁⟩ := by
  set e : Dhcp.ClientEvent := .recv msg false c.now.val with he
  set g' := ghostNext g (stateOf asRef inst c g) e c₁ [] with hg'
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, e, stateOf asRef inst c₁ g', []⟩
  have hst : stepsOf asRef inst g [⟨c, some e, c₁⟩] = ([(r, ⟨c, some e, c₁⟩)], g') := by
    simp only [stepsOf, hsend, outsOf, List.map_nil]
    rfl
  unfold StageConcl
  rw [hst]
  simp only
  have hmap : (T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))]).map (·.1) = T.map (·.1) ++ [r] := by simp
  have hjit : ∀ start count sent, Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) →
      (srcOf EInst entropy (T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))])).jitter start count =
        (srcOf EInst entropy T).jitter start count := by
    intro start count sent hctx
    apply srcOf_jitter_ctx EInst entropy T _ T.length le_rfl start count sent
    rw [List.take_of_length_le (by rw [List.length_map])]
    exact hctx
  have hctx' : (stateOf asRef inst c₁ g').retryWaiting = true →
      Dhcp.clientRetryContext ((T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))]).map (·.1)) =
        Dhcp.clientRetryContext (T.map (·.1)) := by
    intro hw
    rw [hmap]
    exact retry_context_snoc_keep _ r hw rfl
  have hctxn : (stateOf asRef inst c₁ g').retryWaiting = false →
      Dhcp.clientRetryContext ((T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))]).map (·.1)) = none := by
    intro hw
    rw [hmap]
    exact DhcpClientTimers.retry_context_snoc _ r hw
  refine ⟨?_, ?_⟩
  · refine DhcpClientInvFrame.inv_frame_step asRef inst EInst hinv
      [.nextAt, .chooseAt, .phase, .xid, .entropyIndex, .tries, .startedAt, .requestAt,
       .discoverSecs, .discoverDestination, .knownTried, .discoverSent, .rebootRejected,
       .nakBackoffMs, .informAddress, .previousAddress, .offerCount, .lease, .candidate, .chosen,
       .remembered, .releasing, .releaseAhead, .offers, .outputs, .config, .hostRows,
       .fallbackBroadcast, .fallbackMask, .index, .values,
       .vendors, .scratch]
      (by
        intro p hp
        cases p with
        | now => exact hnow
        | lastXid => exact hlx
        | _ => exact absurd (by decide) hp)
      false (fun h => by cases h) false (fun h => by cases h) ?_
    intro f hf
    cases f with
    | configEq => exact hcfg
    | values => exact hval
    | queue => exact hq
    | queueRoom => exact hroom
    | shape => exact hshape
    | start => intro h; simp at h
    | lastState =>
      dsimp only [DhcpClientInvFrame.Fld.holds]
      rw [hmap]; intro r' hr'
      simp at hr'
      subst hr'
      exact ⟨rfl, by rw [hnow]; exact Nat.le_refl _⟩
    | lastXid =>
      dsimp only [DhcpClientInvFrame.Fld.holds]
      rw [hmap, DhcpClientTimers.lastXid_snoc _ r rfl rfl, hlx]
      exact hinv.last_xid
    | retry =>
      intro start count sent h
      cases hw : (stateOf asRef inst c₁ g').retryWaiting with
      | false => rw [hctxn hw] at h; cases h
      | true =>
        rw [hctx' hw] at h
        obtain ⟨-, htr, hcand, hnext⟩ := hkeep hw
        obtain ⟨h1, -, t, ⟨ht, htv⟩⟩ := hinv.retry start count sent h
        refine ⟨by rw [htr]; exact h1, hcand, t, ⟨by rw [hnext]; exact ht, ?_⟩⟩
        rw [hjit start count sent h]
        exact htv
    | due =>
      dsimp only [DhcpClientInvFrame.Fld.holds]
      rw [hmap]; intro r' hr'
      simp at hr'
      subst hr'
      refine ⟨fun l _ => ⟨fun _ t _ => ?_, fun _ t _ => ?_, fun _ t _ => ?_⟩,
        fun l t _ _ => ?_, fun hw start count sent hc => ?_⟩
      · rw [hnow]; exact le_max_left _ _
      · rw [hnow]; exact le_max_left _ _
      · rw [hnow]; exact le_max_left _ _
      · rw [hnow]; exact le_max_left _ _
      · rw [← hmap, hctx' hw] at hc
        rw [hjit start count sent hc, hnow]
        exact le_of_lt (hdl (hkeep hw).1 start count sent hc)
    | scratchRoom => exact hscr
    | noReuse => exact hno
    | tried => exact htried
    | collected => exact hcol
    | waits => exact hwaits
    | ctxSome =>
      intro hw
      rw [hctx' hw]
      exact hinv.ctx_some (hkeep hw).1
    | _ => exact absurd hf (by decide)
  · intro i hi hle
    have hi' := DhcpClientTimers.concat_index T _ i hi hle
    subst hi'
    have hx : (T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))])[T.length]'hi = (r, ⟨c, some e, c₁⟩) :=
      List.getElem_concat_length rfl hi
    have htake : ((T ++ [(r, (⟨c, some e, c₁⟩ : Stage _))]).map (·.1)).take T.length =
        T.map (·.1) := by simp
    refine {
      step := ?_
      session := ?_
      xid := ?_
      retry := ?_
      head := ?_
      link := ?_ }
    · rw [hx]
      refine ⟨hstep, ⟨?_, ?_⟩, hexp, ⟨htim, fun x hx => by cases hx⟩⟩
      · show ofU8 c.config.htype = _; rw [hinv.config_eq]
      · show ofBytes (DhcpEngineSend.hwOf c.config) = _; rw [hinv.config_eq]
    · rw [hx]; intro x hx; cases hx
    · rw [hx]; intro x hx; cases hx
    · rw [hx, htake]
      unfold Dhcp.ClientRetryDeadlineMust
      split
      · trivial
      · rename_i start count sent hc
        dsimp only
        intro hw
        have hlt := hdl hw start count sent hc
        rw [hjit start count sent hc]
        refine ⟨le_of_lt hlt, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · simp [r, he, Dhcp.ClientEvent.isRetransmit] at h
        · simp [r, he] at h
        · exact absurd h (Nat.not_le.mpr hlt)
    · intro h0
      cases T with
      | nil => exact absurd rfl hnt
      | cons _ _ => simp at h0
    · intro j hj hji
      have hjT : j < T.length := by omega
      rw [List.getElem_append_left hjT, hx]
      have hr0 := DhcpClientTimers.getLast_map_index T j hjT hji
      obtain ⟨hs0, ht0⟩ := hinv.last_state _ hr0
      obtain ⟨hl1, -, -⟩ := hinv.due _ hr0
      refine ⟨hs0, ?_, ht0⟩
      intro l hl
      have hl' : (T[j]).1.s'.lease = some l := by rw [hs0]; exact hl
      obtain ⟨e1, e2, e3⟩ := hl1 l hl'
      refine ⟨fun t hp ht => e1 (by rw [hs0]; exact hp) t ht,
        fun t hp ht => e2 (by rw [hs0]; exact hp) t ht,
        fun t hp ht => e3 (by rw [hs0]; exact hp) t ht⟩

end Round

end DhcpClientRecv
