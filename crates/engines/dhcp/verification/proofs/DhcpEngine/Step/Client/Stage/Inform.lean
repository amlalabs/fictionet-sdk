import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Lemmas.Client.Cmd.Facts
import DhcpEngine.Lemmas.Client.Settle
import DhcpEngine.Lemmas.Client.Cmd.Send
import DhcpEngine.Inv.Client.Frame

/-! # The INFORM command

`Inform a` from STOPPED (`Client.start_inform`) is one
`Dhcp.ClientStep.inform` step: a DHCPINFORM with a fresh 'xid' and the
start of its exchange, whose first retransmission is timed by the backoff
with the draw the run's random words name for it (`srcOf_jitter_fresh`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpAddress (num)

namespace DhcpClientView

section Inform

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The draw at an index read through `drawAt`. -/
theorem drawAt_of (entropy : E) (i : U64) (x : U64)
    (h : EInst.bounded entropy i 2000#u64 = ok x) :
    drawAt EInst entropy i.val = UInt32.ofNat (min x.val 2000) := by
  unfold drawAt
  rw [u64_of_val, h]
  rfl

/-- The draw timing the first retransmission of an exchange that the last
step started is that step's last draw. -/
theorem srcOf_jitter_fresh (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M O Q V W S)) (sent : Nat)
    (hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) = some (T.length, 0, sent)) :
    (srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0 =
      drawAt EInst entropy (st.after.entropy_index.val - 1) := by
  have hfind : (List.range (T ++ [(r, st)]).length).find?
      (fun j => contextAt ((T ++ [(r, st)]).map (·.1)) j == some (T.length, 0)) = some T.length := by
    rw [List.length_append, List.length_singleton, List.range_succ, List.find?_append]
    have hnone : (List.range T.length).find?
        (fun j => contextAt ((T ++ [(r, st)]).map (·.1)) j == some (T.length, 0)) = none := by
      apply List.find?_eq_none.2
      intro j hj
      have hjT := List.mem_range.1 hj
      rw [contextAt_append T [(r, st)] j hjT]
      unfold contextAt
      cases hc : Dhcp.clientRetryContext ((T.map (·.1)).take (j + 1)) with
      | none => simp
      | some x =>
        obtain ⟨st0, ct, sn⟩ := x
        have hlt := retryContext_start_lt _ st0 ct sn hc
        rw [List.length_take, List.length_map] at hlt
        simp only [Option.map_some, beq_iff_eq, Option.some.injEq, Prod.mk.injEq, not_and]
        intro h0
        omega
    have hp : (contextAt ((T ++ [(r, st)]).map (·.1)) T.length == some (T.length, 0)) = true := by
      unfold contextAt
      rw [List.take_of_length_le (by simp), hctx]
      simp
    rw [hnone, Option.none_or]
    simp only [List.find?_cons, hp]
  simp only [srcOf]
  rw [hfind]
  simp

/-- `Inform a` from STOPPED is one `inform` step. -/
theorem inform_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (addr : core.net.ip_addr.Ipv4Addr)
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hp : c.phase = .Stopped) (hhost : Dhcp.hostAddress (ofU32 (num addr)) = true)
    (h : Client.start_inform asRef cl inst EInst c entropy addr = ok c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.startInform (ofU32 (num addr)) c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  have hcfg := hinv.config_eq
  subst hcfg
  have hsc := hinv.shape.stopped_clean hp
  have hl0 := hsc.lease
  have hrem0 := hsc.remembered
  have hcand0 := hsc.candidate
  have hcho0 := hsc.chosen
  have hvals := valsOf_of inst c vals hinv.values
  have hknown := hinv.known
  obtain ⟨ri⟩ :=
    start_inform_of_ok asRef cl inst EInst entropy c c₁ addr _ hq (by omega) he h
  have hmsg := ri.message
  have hq' := ri.queue_holds
  have hc₁ := ri.client_eq
  have hei := ri.ei_val
  have hei2 := ri.ei2_val
  have hxw := ri.word_ok
  have hj := ri.bounded_ok
  have ht := ri.next_at_val
  set x := ri.xid
  set ei := ri.ei
  set send := ri.send
  set q := ri.outputs
  set t := ri.next_at
  set ei2 := ri.ei2
  set j := ri.draw
  rw [hc₁]
  let cM : Client B M O Q V W S := { c with
    phase := Phase.Informing, last_xid := some x, started_at := c.now, known_tried := false,
    inform_address := some addr, xid := x, entropy_index := ei, tries := 1#u64,
    request_at := c.now }
  let R : Client B M O Q V W S := { cM with
    outputs := q, next_at := some t, entropy_index := ei2 }
  let e : Dhcp.ClientEvent := .startInform (ofU32 (num addr)) c.now.val
  let st : Stage (Client B M O Q V W S) := ⟨c, some e, R⟩
  let msg := DhcpEngineSend.sendToMessage c.config vals.val send
  let dst := DhcpEngineSend.sendToDest send
  -- The send.
  have hsend : send = DhcpEngineSend.messageOf cM (.Inform addr) :=
    DhcpEffect.ok_inj (hmsg.symm.trans (DhcpEngineSend.message_eq asRef cl inst cM (.Inform addr)))
  have hsecs0 : (DhcpEffect.elapsedOf cM.now cM.started_at).val = 0 := by
    rw [DhcpEffect.elapsedOf_val]; simp [cM]
  have hdst : dst.dstIp = ofU32 (num (DhcpEngineSend.knownDest false c.config.known_server)) := by
    show (DhcpEngineSend.sendToDest send).dstIp = _
    rw [hsend]; rfl
  have hbt : (dst.dstIp == Dhcp.limitedBroadcast) = c.config.known_server.isNone := by
    rw [hdst]
    cases hk : c.config.known_server with
    | none => simp [DhcpEngineSend.knownDest, Dhcp.limitedBroadcast]
    | some s =>
      have hs := hknown s hk
      simp only [DhcpEngineSend.knownDest, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
        beq_eq_false_iff_ne]
      intro heq
      have : s = DhcpAddress.broadcast := (DhcpEngineSend.ipOf_eq_limitedBroadcast s).1 heq
      subst this
      rw [broadcast_not_host] at hs
      cases hs
  have hsendsIn : sendsIn inst c R = [send] := by
    rw [sendsIn_of inst c R _ _ hq (by exact hq')]
    rfl
  have hout : (oneStep asRef inst g st e).1.out =
      [(.inform (ofU32 (num addr)), msg, bytesOf inst c send, dst)] := by
    show outsOf inst c (valsOf inst c) (stateOf asRef inst c g) e (sendsIn inst c R) = _
    rw [hsendsIn, hvals]
    rfl
  let g' : Ghost := ⟨dst.dstIp, dst.dstIp == Dhcp.limitedBroadcast, g.noReuse, g.offers⟩
  have hg' : (oneStep asRef inst g st e).2 = g' := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = g'
    rw [hout]
    rfl
  have hmx : msg.xid = ofU32 x := by
    show (DhcpEngineSend.sendToMessage c.config vals.val send).xid = _
    rw [hsend]; rfl
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := .informing, xid := msg.xid, sentAt := c.now.val,
          processStartedAt := c.now.val, informAddr := some (DhcpEngineSend.ipOf addr),
          lease := none, remembered := none, chosen := none, offers := [],
          unicastLeft := 0, lastDst := dst.dstIp,
          broadcastTried := dst.dstIp == Dhcp.limitedBroadcast } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg', hmx]
    simp [stateOf, R, cM, g', hcho0, hrem0, hl0, hcand0, holdsOffers, usesLease, phaseOf, valsOf]
  let r := (oneStep asRef inst g st e).1
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.inform _ (ofU32 (num addr)) c.now.val dst.dstIp 0 msg hhost
  have hmust : Dhcp.ClientSendMust (ofU8 c.config.htype)
      (ofBytes (DhcpEngineSend.hwOf c.config)) (.inform (ofU32 (num addr))) msg :=
    DhcpEngineSend.message_client_send_must asRef cl inst cM (.Inform addr) noMessage send
      vals.val (fun _ _ _ h => by cases h) hmsg
  have hdest : Dhcp.ClientDestOk (.inform (ofU32 (num addr)))
    (c.config.known_server.map DhcpEngineSend.ipOf) dst :=
    DhcpEngineSend.message_client_dest_ok asRef cl inst cM (.Inform addr) noMessage send hknown
      (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hmt, -, -⟩⟩⟩⟩ := id hmust
  have hconf : Dhcp.Conforms (bytesOf inst c send) msg ∧
      Dhcp.DatagramSizeOk (bytesOf inst c send) dst :=
    hinv.sent cl (by rfl) hmsg none
  have hmsecs : msg.secs = 0 := by
    show DhcpEngineSend.u16Of send.secs = 0
    rw [hsend]
    show UInt16.ofNat (DhcpEffect.elapsedOf cM.now cM.started_at).val = 0
    rw [hsecs0]; rfl
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map DhcpEngineSend.ipOf) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
    · intro l' _ _ hl'
      change (stateOf asRef inst c g).lease = some l' at hl'
      simp [stateOf, hl0] at hl'
    · refine ⟨fun l' t hb => ?_, fun l' t hb => ?_⟩ <;>
        change (stateOf asRef inst c g).phase = _ at hb <;> simp [stateOf, hp, phaseOf] at hb
    · intro y hy
      change y ∈ (oneStep asRef inst g st e).1.out at hy
      rw [hout] at hy
      have hy' := List.mem_singleton.1 hy
      subst hy'
      refine ⟨hmust, hconf.1, hdest, ⟨hconf.2, ?_, ?_, Or.inl hmsecs⟩⟩
      · show msg.opts 61 = (stateOf asRef inst c g).clientId
        simp [stateOf, hvals, msg, sendToMessage_opts61]
      · intro _
        change dst.dstIp = (oneStep asRef inst g st e).1.s'.lastDst
        rw [hs']
  have hsess : ∀ y ∈ r.out,
      SessionFacts (sessionCid c.config vals) (sessionPrl c.config vals) y.2.1 := by
    intro y hy
    change y ∈ (oneStep asRef inst g st e).1.out at hy
    rw [hout] at hy
    have hy' := List.mem_singleton.1 hy
    subst hy'
    refine ⟨rfl, fun hd => ?_⟩
    change msg.msgType = _ ∨ msg.msgType = _ at hd
    rw [hmt] at hd
    rcases hd with hd | hd <;> simp [Dhcp.ClientSend.type] at hd
  have hxidm : Dhcp.XidMust id (wordAt EInst entropy c.entropy_index)
      (Dhcp.lastXid (T.map (·.1))) r := by
    intro y hy _
    change y ∈ (oneStep asRef inst g st e).1.out at hy
    rw [hout] at hy
    have hy' := List.mem_singleton.1 hy
    subst hy'
    left
    change msg.xid = id (wordAt EInst entropy c.entropy_index)
    rw [hmx, wordAt_of EInst entropy _ x hxw]
    rfl
  have hok := stepOk_one asRef inst EInst c.config vals entropy c g T hinv r st rfl rfl rfl
    hstepok hsess hxidm (fun _ => rfl) rfl (fun _ h => by cases h)
    (Or.inl rfl)
  -- `Inv` after the step.
  have hitems : itemsOf inst R.outputs = itemsOf inst c.outputs ++ [.Send send] := itemsOf_of_queued hq'
  have hwait : r.s'.retryWaiting = true := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = true
    rw [hs']
    simp [Dhcp.ClientState.retryWaiting, stateOf, hcand0]
  have hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
      some (T.length, 0, c.now.val) := by
    rw [List.map_append, List.map_singleton]
    rw [retryContext_one_fresh _ r hwait (by
      change (oneStep asRef inst g st e).1.out ≠ []
      rw [hout]; simp) rfl, List.length_map]
    rfl
  have hjit : (srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0 =
      UInt32.ofNat (min j.val 2000) := by
    rw [srcOf_jitter_fresh EInst entropy T r st _ hctx]
    show drawAt EInst entropy (ei2.val - 1) = _
    have : ei2.val - 1 = ei.val := by omega
    rw [this, drawAt_of EInst entropy ei j hj]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hpol : pol 0 (UInt32.ofNat (min j.val 2000)) = 3000 + min j.val 2000 := by
    unfold pol retryCenter
    rw [UInt32.toNat_ofNat']
    have hm1 : min j.val 2000 % 2 ^ 32 = min j.val 2000 := Nat.mod_eq_of_lt (by omega)
    have hm2 : min j.val 2000 % 2001 = min j.val 2000 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
    simp
  have hinv' : Inv asRef inst OUT EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.phase, .lastXid, .startedAt, .knownTried, .informAddress, .xid, .entropyIndex, .tries, .requestAt, .outputs, .nextAt]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        false (fun h => by cases h) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM, hl0]
            | candidatePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM, hcand0]
            | startedLe => exact le_refl _
            | requestLe => exact le_refl _
            | initClean => exact fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
            | rebootOffers => exact fun h' => by simp [R, cM] at h'
            | leaseClean => exact fun h' => by simp [R, cM, usesLease] at h'
            | stoppedClean => exact fun h' => by simp [R, cM] at h'
            | requestingChosen => exact fun h' => by simp [R, cM] at h'
            | rebootingRemembered => exact fun h' => by simp [R, cM] at h'
            | renewingLease => exact fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
            | informingAddress => exact fun _ => rfl
            | informPhase => exact fun _ => Or.inl rfl
            | rebootOk => exact fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
            | knownDst => exact fun h' => by simp [R, cM] at h'
            | xidLast => exact fun _ => rfl
            | offerRows => exact fun h' => by simp [R, cM] at h'
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]; exact hq'
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]
              simp only [List.length_append, List.length_singleton, unchecked, R, cM, hl0]
              omega
            | start => exact fun h' => by simp at h'
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_singleton, lastXid_one_send _ r _ hout rfl, hmx]
              rfl
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent hc
              rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              refine ⟨rfl, by simp [R, cM, hcand0], t, ⟨rfl, ?_⟩⟩
              rw [hjit, hpol, ht]
              omega
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l' hl' => ?_, fun l' t' hl' => ?_, fun _ start count sent hc => ?_⟩
              · change (oneStep asRef inst g st e).1.s'.lease = some l' at hl'
                rw [hs'] at hl'; cases hl'
              · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
                rw [hs'] at hl'
                simp [stateOf, hcand0] at hl'
              · rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc
                obtain ⟨rfl, rfl, rfl⟩ := hc
                show c.now.val ≤ c.now.val + _
                exact Nat.le_add_right _ _
            | noReuse =>
              exact (fun hrej => by
                rw [hg']
                exact hinv.no_reuse hrej)
            | tried =>
              exact (fun _ => by
                rw [hg']
                show (dst.dstIp == Dhcp.limitedBroadcast) = triedOf R
                rw [hbt]
                simp [triedOf, R, cM])
            | collected => exact fun h => by simp [R, cM] at h
            | ctxSome => exact fun _ => by rw [hctx]; rfl
            | waits => exact ⟨by simp [R, cM], by simp [R, cM]⟩
            | _ => exact absurd hf (by decide))
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · exact ⟨rfl, by show ei2.val ≤ c.entropy_index.val + 4; omega,
      by show (1#u64).val ≤ c.tries.val + 4; simp⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨le_refl _, hn⟩

end Inform

end DhcpClientView
