import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Lemmas.Client.Stage.Choose.Facts
import DhcpEngine.Inv.Client.Frame

/-! # A choice is the spec's `select` step

At the end of the collection window the client takes the first
offer it holds, keeps a clone of it, and broadcasts (or sends where the
DHCPDISCOVER went) the DHCPREQUEST that selects it, with the offer's 'xid'
and the DHCPDISCOVER's 'secs', moving to REQUESTING (RFC 2131 §3.1 step 3,
§4.4.1, `Dhcp.ClientStep.select`). The lease counts from this
DHCPREQUEST. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView
open DhcpAddress (num)

namespace DhcpClientStart

section Select

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The state after a choice, as the spec's `select` step sets it. -/
theorem select_state (c c₁ : Client B M O Q V W S) (g : Ghost) (offered : Dhcp.Message)
    (o' : Offer B) (m : Dhcp.Message) (hp : c.phase = .Selecting)
    (f_phase : c₁.phase = .Requesting) (f_xid : ofU32 c₁.xid = m.xid)
    (f_req : c₁.request_at = c.now) (f_started : c₁.started_at = c.started_at)
    (f_secs : c₁.discover_secs = c.discover_secs)
    (f_dd : c₁.discover_destination = c.discover_destination)
    (f_chosen : c₁.chosen = some o') (hO : msgOf asRef o'.message = offered)
    (f_lease : c₁.lease = c.lease) (f_rem : c₁.remembered = c.remembered)
    (f_inf : c₁.inform_address = c.inform_address)
    (f_cand : c₁.candidate = c.candidate) (f_cfg : c₁.config = c.config)
    (f_values : c₁.values = c.values) :
    stateOf asRef inst c₁
        ⟨ofU32 (num c.discover_destination), ofU32 (num c.discover_destination) ==
          Dhcp.limitedBroadcast,
          g.noReuse, g.offers⟩ =
      { stateOf asRef inst c g with
        phase := .requesting, chosen := some offered, xid := m.xid, sentAt := c.now.val,
        unicastLeft := 0, lastDst := ofU32 (num c.discover_destination),
        broadcastTried := ofU32 (num c.discover_destination) == Dhcp.limitedBroadcast } := by
  have hvals : valsOf inst c₁ = valsOf inst c := by unfold valsOf; rw [f_values]
  simp only [stateOf, f_phase, f_xid, f_req, f_started, f_secs, f_dd, f_chosen, f_lease, f_rem,
    f_inf, f_cand, f_cfg, hvals, hp, Option.map_some, hO, phaseOf, usesLease, holdsOffers,
    Bool.false_eq_true, ↓reduceIte]

/-- `Client.choose` on the first offer kept, `o`: the
stage is the spec's `select` step on that offer, which meets `StepOk`, and
the invariant holds after it. -/
theorem choose_select_step (hlaw : CloneLaw asRef cl) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hI : Inv asRef inst OUT EInst c.config vals entropy c g T) (hF : Fresh c)
    (hp : c.phase = .Selecting) (hcand : c.candidate = none)
    (hroom : (itemsOf inst c.outputs).length + 6 ≤ OUT)
    (o : Offer B) (hrow : (rowsOf inst c.offers)[0]? = some (some o)) (hlt : 0 < c.offer_count.val)
    (h : Client.choose asRef cl inst EInst c entropy = ok c₁) :
    StageConcl asRef inst OUT EInst c.config vals entropy g T
      ⟨c, some (.select (msgOf asRef o.message) c.now.val), c₁⟩ ∧ Grow c c₁ := by
  obtain ⟨rc⟩ :=
    choose_ok asRef cl inst EInst entropy c c₁ o h hrow (itemsOf inst c.outputs) hI.queue
      (room_lt _ _ hroom) hF.1 hF.2.1
  have hcl := rc.clone_ok
  have hmsg := rc.message
  have hq := rc.queue_holds
  have hx := rc.bounded_ok
  have ht := rc.next_at_val
  have hei := rc.entropy_index_val
  have hc₁ := rc.client_eq
  set o' := rc.offer'
  set send := rc.send
  set q := rc.outputs
  set x := rc.draw
  set t := rc.next_at
  set ei := rc.entropy_index
  obtain ⟨hsrv', hread', hmsg', hbuilt'⟩ := offer_clone_ok asRef cl hlaw o o' hcl
  obtain ⟨o2, ho2, hok2, ⟨hsel2, hx2⟩⟩ := hI.shape.offer_rows hp 0 hlt
  rw [hrow, Option.some.injEq, Option.some.injEq] at ho2
  subst ho2
  obtain ⟨hbuilt, hmx, hmy, hms⟩ := hok2
  have hl : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hI.shape.lease_phase (by rw [hl]; rfl)
      rw [hp] at this; cases this
  have hinf : c.inform_address = none := by
    cases hi : c.inform_address with
    | none => rfl
    | some _ =>
      rcases hI.shape.inform_phase (by rw [hi]; rfl) with h' | h' <;> rw [hp] at h' <;> cases h'
  have hvals := valsOf_eq inst c vals hI.values
  have hknown := hI.known
  have hT := run_nonempty asRef inst EInst hI (by rw [hp]; exact fun h => by cases h)
  let offered := msgOf asRef o.message
  let X := o'.message.reading.header.xid
  -- the message
  have hsend : send = DhcpEngineSend.messageOf
      (chooseFrom c o') (.Select X o'.server
        (DhcpAddress.addr o'.message.reading.header.yiaddr)) :=
    ok_inj (hmsg.symm.trans (DhcpEngineSend.message_eq asRef cl inst _ _))
  have hdest : send.destination = c.discover_destination := by
    rw [hsend]; simp [DhcpEngineSend.messageOf, DhcpEngineSend.expectedSend, DhcpEngineSend.selectDest, chooseFrom]
  have hsx : send.xid = X := by
    rw [hsend]; simp [DhcpEngineSend.messageOf, DhcpEngineSend.expectedSend, chooseFrom, X]
  have hprl : send.prl = .Configured := by rw [hsend]; rfl
  have hXc : X = c.xid := by
    show o'.message.reading.header.xid = c.xid
    rw [hread']; exact hx2
  -- the client after
  have f_phase : c₁.phase = .Requesting := by rw [hc₁]; rfl
  have f_xid : c₁.xid = X := by rw [hc₁]; rfl
  have f_tries : c₁.tries = 1#u64 := by rw [hc₁]; rfl
  have f_ei : c₁.entropy_index = ei := by rw [hc₁]
  have f_out : c₁.outputs = q := by rw [hc₁]
  have f_next : c₁.next_at = some t := by rw [hc₁]
  have f_chosen : c₁.chosen = some o' := by rw [hc₁]; rfl
  have f_dd : c₁.discover_destination = c.discover_destination := by rw [hc₁]; rfl
  have f_kt : c₁.known_tried = c.known_tried := by rw [hc₁]; rfl
  have hsends : sendsIn inst c c₁ = [send] := by
    unfold sendsIn
    rw [f_out, itemsOf_of_queued hq]
    simp
  let dst : Dhcp.IPv4 := ofU32 (num c.discover_destination)
  let m := DhcpEngineSend.sendToMessage c.config vals.val send
  let lab : Dhcp.ClientSend := .requestSelecting offered (ofU16 c.discover_secs) dst false
  let out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) :=
    [(lab, m, bytesOf inst c send, DhcpEngineSend.sendToDest send)]
  let g' : Ghost := ⟨dst, dst == Dhcp.limitedBroadcast, g.noReuse, g.offers⟩
  have hout : outsOf inst c (valsOf inst c) (stateOf asRef inst c g) (.select offered c.now.val)
      (sendsIn inst c c₁) = out := by
    rw [hsends, hvals]; rfl
  have hg' : ghostNext g (stateOf asRef inst c g) (.select offered c.now.val) c₁ out = g' := by
    show (⟨ofU32 (num send.destination), ofU32 (num send.destination) == Dhcp.limitedBroadcast,
      g.noReuse, g.offers⟩ : Ghost) = g'
    rw [hdest]
  have hmx' : m.xid = ofU32 X := by
    show UInt32.ofNat send.xid.val = UInt32.ofNat X.val
    rw [hsx]
  have hstate := select_state asRef inst c c₁ g offered o' m hp f_phase (by rw [f_xid, hmx'])
    (by rw [hc₁]; rfl) (by rw [hc₁]; rfl) (by rw [hc₁]; rfl) (by rw [hc₁]; rfl) f_chosen hmsg' (by rw [hc₁]; rfl) (by rw [hc₁]; rfl)
    (by rw [hc₁]; rfl) (by rw [hc₁]; rfl) (by rw [hc₁]; rfl) (by rw [hc₁]; rfl)
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, .select offered c.now.val,
    stateOf asRef inst c₁ g', out⟩
  let st : Stage (Client B M O Q V W S) := ⟨c, some (.select offered c.now.val), c₁⟩
  have hsc : (stateOf asRef inst c g).checking = none := by
    show c.candidate.map leaseOf = none
    rw [hcand]; rfl
  have hrw : r.s'.retryWaiting = true := by
    show (stateOf asRef inst c₁ g').retryWaiting = true
    rw [hstate]
    simp [Dhcp.ClientState.retryWaiting, hsc]
  have hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) =
      some (T.length, 0, c.now.val) := by
    rw [List.map_append]
    have := ctx_new (T.map (·.1)) r hrw rfl rfl
    rw [List.length_map] at this
    exact this
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hidx : c₁.entropy_index.val - 1 = c.entropy_index.val := by
    rw [f_ei, hei]; rfl
  have hjit : (srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0 =
      UInt32.ofNat (min x.val 2000) := by
    rw [jitter_new EInst entropy T (r, st) c.now.val hctx]
    show drawAt EInst entropy (c₁.entropy_index.val - 1) = _
    rw [hidx, drawAt_eq EInst entropy c.entropy_index x hx]
  have hpol : t.val = c.now.val + pol 0 ((srcOf EInst entropy (T ++ [(r, st)])).jitter T.length 0) := by
    rw [hjit, pol_zero _ (Nat.min_le_right _ _), ht, Nat.add_assoc]
  have hsl : (stateOf asRef inst c g).lease = none := by
    show c.lease.map leaseOf = none
    rw [hl]; rfl
  have hsp : (stateOf asRef inst c g).phase = .selecting := by
    show phaseOf c.phase = _
    rw [hp]; rfl
  have hlab : DhcpEngineSend.kindToClientSend (chooseFrom c o') offered
      (.Select X o'.server
        (DhcpAddress.addr o'.message.reading.header.yiaddr)) = lab := by
    simp [DhcpEngineSend.kindToClientSend, DhcpEngineSend.selectDest, chooseFrom, lab, dst,
      DhcpEngineSend.u16Of]
    rfl
  have hoffer : ∀ xid server address,
      (Kind.Select X o'.server (DhcpAddress.addr o'.message.reading.header.yiaddr)) =
        .Select xid server address →
      offered.serverId = some (DhcpEngineSend.ipOf server) ∧
        offered.yiaddr = DhcpEngineSend.ipOf address ∧
        offered.xid = DhcpEngineSend.u32Of xid := by
    intro xid server address hk
    cases hk
    refine ⟨?_, ?_, ?_⟩
    · show (msgOf asRef o.message).serverId = _
      rw [hms, hsrv']; rfl
    · show (msgOf asRef o.message).yiaddr = _
      rw [hmy, hread', DhcpEngineSend.ipOf, DhcpAddress.num_addr]; rfl
    · show (msgOf asRef o.message).xid = DhcpEngineSend.u32Of o'.message.reading.header.xid
      rw [hmx, hread']; rfl
  have hsm := DhcpEngineSend.message_client_send_must asRef cl inst (chooseFrom c o')
    (.Select X o'.server
        (DhcpAddress.addr o'.message.reading.header.yiaddr)) offered send vals.val hoffer hmsg
  rw [hlab] at hsm
  have hdo := DhcpEngineSend.message_client_dest_ok asRef cl inst (chooseFrom c o')
    (.Select X o'.server
        (DhcpAddress.addr o'.message.reading.header.yiaddr)) offered send (fun a ha => hknown a ha)
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  rw [hlab] at hdo
  have hwire := hI.sent cl (by rfl) hmsg none
  refine ⟨?_, ⟨by rw [hc₁]; rfl, by rw [f_ei]; exact grow_one _ _ hei,
    by rw [f_tries]; exact Nat.le_add_left _ _⟩⟩
  unfold StageConcl
  rw [stepsOf_mk, hout, hg']
  show Inv asRef inst OUT EInst c.config vals entropy c₁ g' (T ++ [(r, st)]) ∧
    ∀ i (hi : i < (T ++ [(r, st)]).length), T.length ≤ i →
      StepOk EInst c.config vals entropy (T ++ [(r, st)]) i hi
  refine ⟨?_, ?_⟩
  · refine
      DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hI
        [.chooseAt, .phase, .xid, .tries, .requestAt, .chosen, .outputs, .nextAt, .entropyIndex]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
        false (fun h => by cases h) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase => exact fun h => by rw [hc₁] at h; simp [chooseFrom, hl] at h
            | candidatePhase => exact fun h => by rw [hc₁] at h; simp [chooseFrom, hcand] at h
            | requestLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              rw [hc₁]; exact le_refl _
            | initClean => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | rebootOffers => exact fun h => by rw [f_phase] at h; cases h
            | leaseClean => exact fun h => by rw [f_phase] at h; cases h
            | stoppedClean => exact fun h => by rw [f_phase] at h; cases h
            | requestingChosen => exact fun _ => by rw [f_chosen]; rfl
            | rebootingRemembered => exact fun h => by rw [f_phase] at h; cases h
            | renewingLease => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | informingAddress => exact fun h => by rw [f_phase] at h; cases h
            | informPhase => exact fun h => by rw [hc₁] at h; simp [chooseFrom, hinf] at h
            | rebootOk => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | knownDst => exact fun h => by rw [f_phase] at h; cases h
            | xidLast =>
              exact (fun _ => by
                rw [f_xid, hXc]
                rw [hc₁]
                exact hI.shape.xid_last (Or.inl hp))
            | offerRows => exact fun h => by rw [f_phase] at h; cases h
            | chosenOk =>
              exact (fun o3 h => by
                rw [f_chosen, Option.some.injEq] at h
                subst h
                refine ⟨⟨hbuilt' hbuilt, ?_, ?_, ?_⟩, ?_⟩
                · rw [hmsg', hread']; exact hmx
                · rw [hmsg', hread']; exact hmy
                · rw [hmsg', hsrv']; exact hms
                · rw [hmsg']; exact hsel2)
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [f_out, itemsOf_of_queued hq]; exact hq
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              have hu : unchecked c₁ = 0 := by unfold unchecked; rw [hc₁]; simp [chooseFrom, hl]
              rw [f_out, itemsOf_of_queued hq, List.length_append, List.length_singleton, hu]
              exact room_one _ _ hroom
            | start => exact fun h => by simp at h
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, by rw [hc₁]; exact le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_cons, List.map_nil, lastXid_append]
              show Dhcp.lastXid (T.map (·.1)) = _
              rw [hI.last_xid]
              rw [hc₁]; rfl
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent h
              rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨by rw [f_tries]; rfl, by rw [hc₁]; exact hcand, t, ⟨f_next, hpol⟩⟩
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l hl' => ?_, fun l _ hc' => ?_, fun _ start count sent hc' => ?_⟩
              · change c₁.lease.map leaseOf = some l at hl'
                rw [hc₁] at hl'; simp [chooseFrom, hl] at hl'
              · change c₁.candidate.map leaseOf = some l at hc'
                rw [hc₁] at hc'; simp [chooseFrom, hcand] at hc'
              · rw [hctx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
                obtain ⟨rfl, rfl, rfl⟩ := hc'
                rw [hc₁]
                exact Nat.le_add_right _ _
            | noReuse =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hc₁]; exact hI.no_reuse
            | tried =>
              exact (fun _ => by
                show (ofU32 (num c.discover_destination) == Dhcp.limitedBroadcast) = triedOf c₁
                unfold triedOf
                rw [f_phase, f_kt, f_dd, beq_broadcast]
                cases hkt : c.known_tried with
                | true => simp [hI.shape.known_dst hp hkt]
                | false => simp)
            | collected => exact fun h => by rw [f_phase] at h; cases h
            | ctxSome => exact fun _ => by rw [hctx]; rfl
            | waits => exact ⟨by simp [f_phase], by simp [f_phase]⟩
            | _ => exact absurd hf (by decide))
  · intro i hi hge
    have hile : i ≤ T.length := by
      rw [List.length_append, List.length_singleton] at hi
      exact Nat.lt_succ_iff.1 hi
    obtain rfl : i = T.length := Nat.le_antisymm hile hge
    refine stepOk_snoc EInst c.config vals entropy T r st hi ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.select offered c.now.val)
          (stateOf asRef inst c₁ g') [(lab, m)]
        rw [hstate]
        exact Dhcp.ClientStep.select _ offered c.now.val 0 m hsp
          (by simpa [stateOf, hp, holdsOffers] using hI.collected hp 0 hlt o hrow) hsel2
      · intro l _ hu
        have : (stateOf asRef inst c g).usesAddress = false := by
          simp [Dhcp.ClientState.usesAddress, hsp]
        rw [this] at hu; cases hu
      · exact ⟨(fun _ _ h => by rw [hsp] at h; cases h), (fun _ _ h => by rw [hsp] at h; cases h)⟩
      · intro x hx
        have hx' := List.mem_singleton.1 hx
        subst hx'
        refine ⟨hsm, hwire.1, hdo, ⟨hwire.2, ?_, fun _ => ?_, trivial⟩⟩
        swap
        · show DhcpEngineSend.u32Of (num send.destination) = ofU32 (num c.discover_destination)
          rw [hdest]; rfl
        show (DhcpEngineSend.clientIdOf c.config vals.val).map DhcpEngineSend.specBytes =
          (DhcpEngineSend.clientIdOf c.config (valsOf inst c).val).map ofBytes
        rw [hvals]; rfl
    · intro x hx
      have hx' := List.mem_singleton.1 hx
      subst hx'
      refine ⟨rfl, fun _ => ?_⟩
      show (match send.prl with
        | .Omitted => none
        | .Configured => c.config.prl.map (fun sp => DhcpEngineSend.specBytes
            (DhcpEngineSend.spanOctets vals.val sp))
        | .Filtered => c.config.prl.map (fun sp => DhcpEngineSend.specBytes
            ((DhcpEngineSend.spanOctets vals.val sp).filter DhcpEngineSend.keptBeforeDiscover))) =
        sessionPrl c.config vals
      rw [hprl]; rfl
    · intro x hx hpick
      have hx' := List.mem_singleton.1 hx
      subst hx'
      cases hpick
    · exact retry_leaves asRef inst EInst entropy hI hT r st rfl rfl rfl (fun _ h => by cases h)
        (by show (stateOf asRef inst c₁ g').phase ≠ (stateOf asRef inst c g).phase
            rw [hstate, hsp]; exact fun h => by cases h)
    · intro h0
      exact absurd (List.length_eq_zero_iff.1 h0) hT
    · exact link_no_lease asRef inst EInst hI r rfl hsl rfl

end Select

end DhcpClientStart
