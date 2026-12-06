import DhcpEngine.Lemmas.Client.Stage.Start.Facts
import DhcpEngine.Inv.Client.Frame

/-! # A start from INIT-REBOOT is the spec's `reboot` step

From INIT-REBOOT with a remembered lease `Client.start` sends a DHCPREQUEST
for the remembered address with a fresh 'xid' to the known server or the
limited broadcast address and moves to REBOOTING (RFC 2131 §4.4.2,
`Dhcp.ClientStep.reboot`; the remembered lease's times are in order and no
DHCPNAK took its address). The step meets `StepOk` and the invariant holds
after it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section Reboot

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The state after a start's INIT-REBOOT DHCPREQUEST, as the spec's
`reboot` step sets it. -/
theorem reboot_state (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost) (w : U32)
    (dst : Dhcp.IPv4) (m : Dhcp.Message)
    (hl : c.lease = none) (hch : c.chosen = none) (hinf : c.inform_address = none)
    (L : Lease B)
    (f_phase : c₁.phase = .Rebooting) (f_xid : c₁.xid = w) (f_req : c₁.request_at = c.now)
    (f_started : c₁.started_at = c.now) (f_secs : c₁.discover_secs = c.discover_secs)
    (f_dd : c₁.discover_destination = c.discover_destination) (f_count : c₁.offer_count = 0#usize)
    (f_chosen : c₁.chosen = c.chosen) (f_lease : c₁.lease = c.lease)
    (f_rem : c₁.remembered = some L) (f_inf : c₁.inform_address = c.inform_address)
    (f_cand : c₁.candidate = c.candidate) (f_cfg : c₁.config = c.config)
    (f_arenas : c₁.arenas = c.arenas)
    (hmx : m.xid = ofU32 w) :
    stateOf asRef inst c₁ ⟨dst, dst == Dhcp.limitedBroadcast, g.noReuse⟩ =
      { stateOf asRef inst c g with
        phase := .rebooting, xid := m.xid, sentAt := c.now.val,
        processStartedAt := c.now.val, offers := [], chosen := none, lease := none,
        remembered := some (leaseOf L), informAddr := none,
        unicastLeft := 0, lastDst := dst, broadcastTried := dst == Dhcp.limitedBroadcast } := by
  have hvals : valsOf inst c₁ = valsOf inst c := by unfold valsOf; rw [f_arenas]
  have hoff : offersOf asRef c₁ = [] := by unfold offersOf; rw [f_count]; rfl
  simp only [stateOf, f_phase, f_xid, f_req, f_started, f_secs, f_dd, f_chosen, f_lease, f_rem,
    f_inf, f_cand, f_cfg, hvals, hoff, hch, hl, hinf, hmx, phaseOf, usesLease,
    Option.map_none, Option.map_some, Bool.false_eq_true, ↓reduceIte]

/-- A start's INIT-REBOOT DHCPREQUEST (`Client.start` from INIT-REBOOT with
the remembered lease `L`): the stage is the spec's `reboot` step, which
meets `StepOk`, and the invariant holds after it. -/
theorem start_reboot_ok (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hI : Inv asRef inst EInst c.config vals entropy c g T)
    (hp : c.phase = .InitReboot) (L : Lease B) (hL : c.remembered = some L)
    (hcand : c.candidate = none)
    (hroom : (itemsOf c.outputs).length + 6 ≤ OUT.val)
    (a : Array (Option (Offer B)) OFFERS) (w : U32) (ei : U64) (send : Send)
    (hd : StartDone asRef cl inst EInst entropy c c₁ (rebootFrom c a w ei) (itemsOf c.outputs)
      (.Reboot L.configuration.address) send w) :
    StageConcl asRef inst EInst c.config vals entropy g T
      ⟨c, some (.boot (some (leaseOf L)) c.now.val), c₁⟩ ∧ Grow c c₁ := by
  have hph : c.phase = .Init ∨ c.phase = .InitReboot := Or.inr hp
  obtain ⟨hw, hei, hmsg, ⟨x, t, ei2, ⟨hx, ht, hei2, ⟨q, hq, hc₁⟩⟩⟩⟩ := hd
  have hl := lease_none_init asRef c hI.shape hph
  obtain ⟨hch, hinf, hkt, -⟩ := hI.shape.init_clean hph
  have hvals := valsOf_eq inst c vals hI.values
  have hknown := known_host c.config OUT hI.sound
  -- the message
  obtain ⟨secs, send', -, ⟨hmsg', hsecs, hsend⟩⟩ := DhcpEngineSend.message_spec asRef cl inst
    (rebootFrom c a w ei) (.Reboot L.configuration.address)
  rw [hmsg] at hmsg'
  have hss : send' = send := (ok_inj hmsg').symm
  subst hss
  have hs0 : secs.val = 0 := by
    rcases hsecs with h | h
    · exact h
    · rw [h]; simp [rebootFrom]
  have hdest : send'.destination = DhcpEngineSend.knownDest false c.config.known_server := by
    rw [hsend]; simp [DhcpEngineSend.expectedSend, rebootFrom, hkt]
  have hsx : send'.xid = w := by rw [hsend]; rfl
  have hsecs' : send'.secs = secs := by rw [hsend]; rfl
  have hprl : send'.prl = .Configured := by rw [hsend]; rfl
  have hreq : send'.requested_ip = some L.configuration.address := by rw [hsend]; rfl
  -- the client after
  have f_phase : c₁.phase = .Rebooting := by subst hc₁; rfl
  have f_xid : c₁.xid = w := by subst hc₁; rfl
  have f_lx : c₁.last_xid = some w := by subst hc₁; rfl
  have f_ei : c₁.entropy_index = ei2 := by subst hc₁; rfl
  have f_tries : c₁.tries = 1#u64 := by subst hc₁; rfl
  have f_req : c₁.request_at = c.now := by subst hc₁; rfl
  have f_started : c₁.started_at = c.now := by subst hc₁; rfl
  have f_secs : c₁.discover_secs = c.discover_secs := by subst hc₁; rfl
  have f_dd : c₁.discover_destination = c.discover_destination := by subst hc₁; rfl
  have f_count : c₁.offer_count = 0#usize := by subst hc₁; rfl
  have f_chosen : c₁.chosen = c.chosen := by subst hc₁; rfl
  have f_lease : c₁.lease = c.lease := by subst hc₁; rfl
  have f_rem : c₁.remembered = some L := by rw [← hL]; subst hc₁; rfl
  have f_inf : c₁.inform_address = c.inform_address := by subst hc₁; rfl
  have f_cand : c₁.candidate = c.candidate := by subst hc₁; rfl
  have f_cfg : c₁.config = c.config := by subst hc₁; rfl
  have f_arenas : c₁.arenas = c.arenas := by subst hc₁; rfl
  have f_now : c₁.now = c.now := by subst hc₁; rfl
  have f_kt : c₁.known_tried = c.known_tried := by subst hc₁; rfl
  have f_rr : c₁.reboot_rejected = c.reboot_rejected := by subst hc₁; rfl
  have f_out : c₁.outputs = q := by subst hc₁; rfl
  have f_next : c₁.next_at = some t := by subst hc₁; rfl
  -- the step
  have hsends : sendsIn c c₁ = [send'] := by
    unfold sendsIn
    rw [f_out, itemsOf_of_holds q _ hq]
    simp
  let dst : Dhcp.IPv4 := ofU32 send'.destination
  let m := DhcpEngineSend.sendToMessage c.config vals.val send'
  let out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) :=
    [(.requestInitReboot (leaseOf L).addr, m, bytesOf c.config vals send',
      DhcpEngineSend.sendToDest send')]
  let g' : Ghost := ⟨dst, dst == Dhcp.limitedBroadcast, g.noReuse⟩
  have hout : outsOf c.config (valsOf inst c) (stateOf asRef inst c g) (.boot (some (leaseOf L)) c.now.val)
      (sendsIn c c₁) = out := by
    rw [hsends, hvals]; rfl
  have hg' : ghostNext g (stateOf asRef inst c g) (.boot (some (leaseOf L)) c.now.val) c₁ out = g' := rfl
  have hmx : m.xid = ofU32 w := by
    show UInt32.ofNat send'.xid.val = UInt32.ofNat w.val
    rw [hsx]
  have hms : m.secs = 0 := by
    show UInt16.ofNat send'.secs.val = 0
    rw [hsecs', hs0]; rfl
  have hstate := reboot_state asRef inst c c₁ g w dst m hl hch hinf L f_phase f_xid f_req
    f_started f_secs f_dd f_count f_chosen f_lease f_rem f_inf f_cand f_cfg f_arenas hmx
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, .boot (some (leaseOf L)) c.now.val,
    stateOf asRef inst c₁ g', out⟩
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some (.boot (some (leaseOf L)) c.now.val), c₁⟩
  have hrw : r.s'.retryWaiting = true := by
    show (stateOf asRef inst c₁ g').retryWaiting = true
    rw [hstate]
    simp [Dhcp.ClientState.retryWaiting, stateOf, hcand]
  have hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
      some (T.length, 0, c.now.val) := by
    rw [List.map_append]
    have := ctx_new (T.map (·.1)) r hrw rfl rfl
    rw [List.length_map] at this
    exact this
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hidx : c₁.entropy_index.val - 1 = ei.val := by
    rw [f_ei]; exact sub_one_eq _ _ _ hei2 hei
  have hx' : EInst.bounded entropy ei 2000#u64 = ok x := hx
  have hjit : (srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0 =
      UInt32.ofNat (min x.val 2000) := by
    rw [jitter_new EInst entropy T (r, st) c.now.val hctx]
    show drawAt EInst entropy (c₁.entropy_index.val - 1) = _
    rw [hidx, drawAt_eq EInst entropy ei x hx']
  have hpol : t.val = c.now.val + pol 0 ((srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0) := by
    rw [hjit, pol_zero _ (Nat.min_le_right _ _), ht, Nat.add_assoc]
  have hsl : (stateOf asRef inst c g).lease = none := by
    show c.lease.map leaseOf = none
    rw [hl]; rfl
  have hsp : (stateOf asRef inst c g).phase = .init ∨ (stateOf asRef inst c g).phase = .initReboot := by
    show phaseOf c.phase = .init ∨ phaseOf c.phase = .initReboot
    rcases hph with h | h <;> rw [h] <;> simp [phaseOf]
  have hswait : (stateOf asRef inst c g).retryWaiting = false := by
    rcases hsp with h | h <;> simp [Dhcp.ClientState.retryWaiting, h]
  have hsuse : (stateOf asRef inst c g).usesAddress = false := by
    rcases hsp with h | h <;> simp [Dhcp.ClientState.usesAddress, h]
  have hlab : DhcpEngineSend.kindToClientSend (rebootFrom c a w ei) Dhcp.Examples.discoverMessage
      (.Reboot L.configuration.address) = .requestInitReboot (leaseOf L).addr := rfl
  have hsm := DhcpEngineSend.message_client_send_must asRef cl inst (rebootFrom c a w ei)
    (.Reboot L.configuration.address) Dhcp.Examples.discoverMessage send' vals.val
    (fun _ _ _ h => by cases h) hmsg
  rw [hlab] at hsm
  have hdo := DhcpEngineSend.message_client_dest_ok asRef cl inst (rebootFrom c a w ei)
    (.Reboot L.configuration.address) Dhcp.Examples.discoverMessage send' (fun a ha => hknown a ha)
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  rw [hlab] at hdo
  have hwire := wire_ok asRef cl inst (rebootFrom c a w ei) (.Reboot L.configuration.address) send'
    vals hI.accepted hmsg
  refine ⟨?_, ⟨f_now, by rw [f_ei]; exact grow_two _ _ hei2, by rw [f_tries]; exact Nat.le_add_left _ _⟩⟩
  unfold StageConcl
  rw [stepsOf_mk, hout, hg']
  show Inv asRef inst EInst c.config vals entropy c₁ g' (T ++ [(r, st)]) ∧
    ∀ i (hi : i < (T ++ [(r, st)]).length), T.length ≤ i →
      StepOk EInst c.config vals entropy (T ++ [(r, st)]) i hi
  refine ⟨?_, ?_⟩
  · refine
      DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hI
        [.startedAt, .offerCount, .offers, .chooseAt, .xid, .lastXid, .entropyIndex, .tries, .requestAt, .phase, .discoverSent, .outputs, .nextAt]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
        false (fun h => by cases h) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase => exact fun h => by rw [f_lease, hl] at h; cases h
            | candidatePhase => exact fun h => by rw [f_cand, hcand] at h; cases h
            | offerCountLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              rw [f_count]; exact Nat.zero_le _
            | startedLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              rw [f_started, f_now]
            | requestLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              rw [f_req, f_now]
            | initClean => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | rebootOffers => exact fun _ => ⟨f_count, by rw [f_chosen, hch]⟩
            | leaseClean => exact fun h => by rw [f_phase] at h; cases h
            | stoppedClean => exact fun h => by rw [f_phase] at h; cases h
            | requestingChosen => exact fun h => by rw [f_phase] at h; cases h
            | rebootingRemembered => exact fun _ => by rw [f_rem]; rfl
            | renewingLease => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | informingAddress => exact fun h => by rw [f_phase] at h; cases h
            | informPhase => exact fun h => by rw [f_inf, hinf] at h; cases h
            | rebootOk => exact fun _ => by rw [f_rr]; exact hI.shape.reboot_ok (Or.inl hp)
            | knownDst => exact fun _ h => by rw [f_kt, hkt] at h; cases h
            | xidLast => exact fun _ => by rw [f_lx, f_xid]
            | offerRows => exact fun _ k hk => by rw [f_count] at hk; exact absurd hk (Nat.not_lt_zero _)
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [f_out, itemsOf_of_holds q _ hq]; exact hq
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              have hu : unchecked c₁ = 0 := by unfold unchecked; rw [f_lease, hl]
              rw [f_out, itemsOf_of_holds q _ hq, List.length_append, List.length_singleton, hu]
              exact room_one _ _ hroom
            | start => exact fun h => by simp at h
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, by rw [f_now]; exact le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_cons, List.map_nil, lastXid_append, f_lx]
              show some m.xid = some (ofU32 w)
              rw [hmx]
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent h
              rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨by rw [f_tries]; rfl, by rw [f_cand, hcand], t, ⟨f_next, hpol⟩⟩
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l hl' => ?_, fun l _ hc' => ?_, fun _ start count sent hc' => ?_⟩
              · change c₁.lease.map leaseOf = some l at hl'
                rw [f_lease, hl] at hl'; cases hl'
              · change c₁.candidate.map leaseOf = some l at hc'
                rw [f_cand, hcand] at hc'; cases hc'
              · rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
                obtain ⟨rfl, rfl, rfl⟩ := hc'
                rw [f_now]
                exact Nat.le_add_right _ _
            | noReuse =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [f_rr]; exact hI.no_reuse
            | tried =>
              exact (fun _ => by
                show (ofU32 send'.destination == Dhcp.limitedBroadcast) = triedOf c₁
                unfold triedOf
                rw [f_kt, hkt, f_phase, f_cfg, hdest, knownDest_broadcast c.config hknown]
                generalize BROADCAST = _b
                rfl)
            | ctxSome => exact fun _ => by rw [hctx]; rfl
            | _ => exact absurd hf (by decide))
  · intro i hi hge
    have hile : i ≤ T.length := by
      rw [List.length_append, List.length_singleton] at hi
      exact Nat.lt_succ_iff.1 hi
    obtain rfl : i = T.length := Nat.le_antisymm hile hge
    refine stepOk_snoc EInst c.config vals entropy T r st hi ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.boot (some (leaseOf L)) c.now.val)
          (stateOf asRef inst c₁ g') [(.requestInitReboot (leaseOf L).addr, m)]
        rw [hstate]
        have hsr : (stateOf asRef inst c g).remembered = some (leaseOf L) := by
          show (if usesLease c.phase then c.lease.map leaseOf else c.remembered.map leaseOf) = _
          rw [hp, hL]; rfl
        exact Dhcp.ClientStep.reboot _ (leaseOf L) c.now.val dst 0 m hsp hsr
          (hI.shape.remembered_times L hL) (Inv.reboot_addr asRef inst EInst hI (Or.inl hp) _)
      · intro l _ hu
        rw [hsuse] at hu; cases hu
      · exact ⟨(fun _ _ h => by rcases hsp with h' | h' <;> rw [h'] at h <;> cases h),
          (fun _ _ h => by rcases hsp with h' | h' <;> rw [h'] at h <;> cases h)⟩
      · intro x hx
        have hx' := List.mem_singleton.1 hx
        subst hx'
        refine ⟨hsm, hwire.1, hdo, ⟨hwire.2, ?_, fun _ => rfl, Or.inl hms⟩⟩
        show (DhcpEngineSend.clientIdOf c.config vals.val).map DhcpEngineSend.specBytes =
          (DhcpEngineSend.clientIdOf c.config (valsOf inst c).val).map ofBytes
        rw [hvals]; rfl
    · intro x hx
      have hx' := List.mem_singleton.1 hx
      subst hx'
      refine ⟨rfl, fun _ => ?_⟩
      show (match send'.prl with
        | .Omitted => none
        | .Configured => c.config.prl.map (fun sp => DhcpEngineSend.specBytes
            (DhcpEngineSend.spanOctets vals.val sp))
        | .Filtered => c.config.prl.map (fun sp => DhcpEngineSend.specBytes
            ((DhcpEngineSend.spanOctets vals.val sp).filter DhcpEngineSend.keptBeforeDiscover))) =
        sessionPrl c.config vals
      rw [hprl]; rfl
    · intro x hx _
      have hx' := List.mem_singleton.1 hx
      subst hx'
      left
      show m.xid = (srcOf EInst entropy (T ++ [(r, st)])).xid T.length
      simp only [srcOf, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
      show m.xid = wordAt EInst entropy c.entropy_index
      unfold wordAt
      rw [hw, hmx]
      rfl
    · unfold Dhcp.ClientRetryDeadlineMust
      split
      · trivial
      · intro _ hw'
        have hrs : r.s.retryWaiting = false := hswait
        rw [hrs] at hw'; cases hw'
    · intro _
      exact ⟨rfl, hsl, hsp⟩
    · intro j hj hji
      have hlj : (T.map (·.1)).getLast? = some T[j].1 := by
        rw [List.getLast?_eq_getElem?, List.length_map]
        rw [show T.length - 1 = j by omega]
        simp [hj]
      obtain ⟨hs', hte⟩ := hI.last_state T[j].1 (by rw [hlj]; rfl)
      have hrl : r.s.lease = none := hsl
      exact ⟨hs', ⟨(fun l hl' => by rw [hrl] at hl'; cases hl'), hte⟩⟩

end Reboot

end DhcpClientStart
