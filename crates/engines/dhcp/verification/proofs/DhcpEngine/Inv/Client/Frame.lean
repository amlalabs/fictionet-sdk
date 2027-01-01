import DhcpEngine.Record.Client
import DhcpEngine.Lemmas.Client.Stage

/-! # Frame lemmas for the DHCP client invariant (`Shape` and `Inv`)

`ShapeFld` names every field of `DhcpClientView.Shape`, and `Fld` names every
field of `DhcpClientView.Inv`. Each has `holds` (the exact statement of that
field), an `_iff` theorem checked in both directions, a `reads` table of
`DhcpClientRecord.Part`s, and a frame theorem (`shape_frame`, `inv_frame`,
`inv_frame_step`).

A step names only the parts of `Client` it modifies; every field of `Shape`
and `Inv` that does not read a changed part (nor a changed ghost or trace) is
carried automatically. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientRecord DhcpClientView
open DhcpAddress (num)

namespace DhcpClientInvFrame

/-! ## `Shape` frame -/

/-- One field of `DhcpClientView.Shape`. -/
inductive ShapeFld where
  | leasePhase | candidatePhase | leaseTimes | candidateTimes
  | rememberedTimes | startedLe | requestLe | initClean | rebootOffers
  | leaseClean | stoppedClean | requestingChosen | rebootingRemembered
  | renewingLease | informingAddress | informPhase | rebootOk | knownDst
  | serverHost | xidLast | offerRows | chosenOk
  deriving DecidableEq, Repr

/-- The `Part`s of `Client` that each field of `Shape` reads. -/
def ShapeFld.reads : ShapeFld → List Part
  | .leasePhase => [.lease, .phase]
  | .candidatePhase => [.candidate, .phase, .nextAt]
  | .leaseTimes => [.lease]
  | .candidateTimes => [.candidate]
  | .rememberedTimes => [.remembered]
  | .startedLe => [.startedAt, .now]
  | .requestLe => [.requestAt, .now]
  | .initClean => [.phase, .chosen, .informAddress, .knownTried, .candidate]
  | .rebootOffers => [.phase, .offerCount, .chosen]
  | .leaseClean => [.phase, .offerCount, .chosen]
  | .stoppedClean => [.phase, .lease, .remembered, .candidate, .offerCount, .chosen]
  | .requestingChosen => [.phase, .chosen]
  | .rebootingRemembered => [.phase, .remembered]
  | .renewingLease => [.phase, .lease]
  | .informingAddress => [.phase, .informAddress]
  | .informPhase => [.informAddress, .phase]
  | .rebootOk => [.phase, .rebootRejected]
  | .knownDst => [.phase, .knownTried, .discoverDestination]
  | .serverHost => [.lease, .remembered, .candidate]
  | .xidLast => [.phase, .lastXid, .xid]
  | .offerRows => [.phase, .offerCount, .offers, .xid]
  | .chosenOk => [.chosen]

/-- Whether `f` reads a part in `changed`. -/
def ShapeFld.Touched (f : ShapeFld) (changed : List Part) : Bool :=
  f.reads.any fun p => decide (p ∈ changed)

theorem ShapeFld.untouched {f : ShapeFld} {changed : List Part}
    (h : f.Touched changed = false) : ∀ p ∈ f.reads, p ∉ changed := by
  intro p hp hc
  simp only [ShapeFld.Touched, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

section ShapeFrame

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (inst : Memory M B O Q V W S)

/-- Each field's exact statement in `DhcpClientView.Shape`. -/
def ShapeFld.holds (f : ShapeFld) (c : Client B M O Q V W S) : Prop :=
  match f with
  | .leasePhase => c.lease.isSome = true → usesLease c.phase = true
  | .candidatePhase => c.candidate.isSome = true →
      (c.phase = .Requesting ∨ c.phase = .Rebooting) ∧ c.next_at = none
  | .leaseTimes => ∀ l, c.lease = some l → TimesOk l
  | .candidateTimes => ∀ l, c.candidate = some l → TimesOk l
  | .rememberedTimes => ∀ l, c.remembered = some l → TimesOk l
  | .startedLe => c.started_at.val ≤ c.now.val
  | .requestLe => c.request_at.val ≤ c.now.val
  | .initClean => c.phase = .Init ∨ c.phase = .InitReboot →
      c.chosen = none ∧ c.inform_address = none ∧ c.known_tried = false ∧ c.candidate = none
  | .rebootOffers => c.phase = .Rebooting → c.offer_count = 0#usize ∧ c.chosen = none
  | .leaseClean => usesLease c.phase = true → c.offer_count = 0#usize ∧ c.chosen = none
  | .stoppedClean => c.phase = .Stopped → StoppedClean c
  | .requestingChosen => c.phase = .Requesting → c.chosen.isSome = true
  | .rebootingRemembered => c.phase = .Rebooting → c.remembered.isSome = true
  | .renewingLease => c.phase = .Renewing ∨ c.phase = .Rebinding → c.lease.isSome = true
  | .informingAddress => c.phase = .Informing → c.inform_address.isSome = true
  | .informPhase => c.inform_address.isSome = true → c.phase = .Informing ∨ c.phase = .Informed
  | .rebootOk => c.phase = .InitReboot ∨ c.phase = .Rebooting → c.reboot_rejected = false
  | .knownDst => c.phase = .Selecting → c.known_tried = true →
      c.discover_destination = DhcpAddress.broadcast
  | .serverHost => ∀ l, c.lease = some l ∨ c.remembered = some l ∨ c.candidate = some l →
      Dhcp.hostAddress (DhcpEngineClient.ofU32 (num l.server)) = true
  | .xidLast => c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing →
      c.last_xid = some c.xid
  | .offerRows => c.phase = .Selecting → ∀ k < c.offer_count.val, ∃ o,
      (rowsOf inst c.offers)[k]? = some (some o) ∧ OfferMsgOk asRef o ∧
        Dhcp.selectableOffer (msgOf asRef o.message) ∧ o.message.reading.header.xid = c.xid
  | .chosenOk => ∀ o, c.chosen = some o →
      OfferMsgOk asRef o ∧ Dhcp.selectableOffer (msgOf asRef o.message)

theorem shape_iff (c : Client B M O Q V W S) :
    Shape asRef inst c ↔ ∀ f : ShapeFld, f.holds asRef inst c := by
  constructor
  · intro h f
    cases f with
    | leasePhase => exact h.lease_phase
    | candidatePhase => exact h.candidate_phase
    | leaseTimes => exact h.lease_times
    | candidateTimes => exact h.candidate_times
    | rememberedTimes => exact h.remembered_times
    | startedLe => exact h.started_le
    | requestLe => exact h.request_le
    | initClean => exact h.init_clean
    | rebootOffers => exact h.reboot_offers
    | leaseClean => exact h.lease_clean
    | stoppedClean => exact h.stopped_clean
    | requestingChosen => exact h.requesting_chosen
    | rebootingRemembered => exact h.rebooting_remembered
    | renewingLease => exact h.renewing_lease
    | informingAddress => exact h.informing_address
    | informPhase => exact h.inform_phase
    | rebootOk => exact h.reboot_ok
    | knownDst => exact h.known_dst
    | serverHost => exact h.server_host
    | xidLast => exact h.xid_last
    | offerRows => exact h.offer_rows
    | chosenOk => exact h.chosen_ok
  · intro h
    exact
      { lease_phase := h .leasePhase
        candidate_phase := h .candidatePhase
        lease_times := h .leaseTimes
        candidate_times := h .candidateTimes
        remembered_times := h .rememberedTimes
        started_le := h .startedLe
        request_le := h .requestLe
        init_clean := h .initClean
        reboot_offers := h .rebootOffers
        lease_clean := h .leaseClean
        stopped_clean := h .stoppedClean
        requesting_chosen := h .requestingChosen
        rebooting_remembered := h .rebootingRemembered
        renewing_lease := h .renewingLease
        informing_address := h .informingAddress
        inform_phase := h .informPhase
        reboot_ok := h .rebootOk
        known_dst := h .knownDst
        server_host := h .serverHost
        xid_last := h .xidLast
        offer_rows := h .offerRows
        chosen_ok := h .chosenOk }

theorem ShapeFld.frame (f : ShapeFld) {c c' : Client B M O Q V W S}
    (ha : ClientAgree f.reads c c') (h : f.holds asRef inst c) : f.holds asRef inst c' := by
  cases f with
  | stoppedClean =>
    have hph : c'.phase = c.phase := ha .phase (by decide)
    have hle : c'.lease = c.lease := ha .lease (by decide)
    have hre : c'.remembered = c.remembered := ha .remembered (by decide)
    have hca : c'.candidate = c.candidate := ha .candidate (by decide)
    have hoc : c'.offer_count = c.offer_count := ha .offerCount (by decide)
    have hch : c'.chosen = c.chosen := ha .chosen (by decide)
    intro hp
    have hs := h (hph ▸ hp)
    exact { lease := hle.trans hs.lease, remembered := hre.trans hs.remembered,
            candidate := hca.trans hs.candidate, offer_count := hoc.trans hs.offer_count,
            chosen := hch.trans hs.chosen }
  | _ =>
    simp only [ShapeFld.reads, ClientAgree, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Part.Same] at ha
    simp only [ShapeFld.holds] at h ⊢
    simp_all

/-- Frame theorem for `DhcpClientView.Shape`: a step that changes only `changed`
keeps every field of `Shape` that reads no changed part. -/
theorem shape_frame {c c' : Client B M O Q V W S}
    (h : Shape asRef inst c) (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same c c')
    (rest : ∀ f : ShapeFld, f.Touched changed = true → f.holds asRef inst c') :
    Shape asRef inst c' := by
  refine (shape_iff asRef inst c').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame asRef inst (fun p hp => same p (ShapeFld.untouched ht p hp))
      ((shape_iff asRef inst c).1 h f)

end ShapeFrame

/-! ## `Inv` frame -/

/-- One field of `DhcpClientView.Inv`. -/
inductive Fld where
  | configEq | values | known | queue | queueRoom | shape
  | accepted | start | lastState | lastXid | retry | due | scratchRoom
  | noReuse | tried | collected | ctxSome | nowLe | waits
  deriving DecidableEq, Repr

/-- The `Part`s of `Client` that `Shape` reads. -/
def shapeParts : List Part :=
  [.phase, .lease, .candidate, .nextAt, .offerCount, .remembered, .startedAt,
   .now, .requestAt, .chosen, .informAddress, .knownTried, .rebootRejected,
   .discoverDestination, .lastXid, .xid, .offers]

/-- The `Part`s of `Client` that `stateOf` reads. -/
def stateParts : List Part :=
  [.phase, .xid, .requestAt, .startedAt, .discoverSecs, .discoverDestination,
   .chosen, .lease, .remembered, .informAddress, .config, .values, .candidate]

/-- The `Part`s of `Client` that each field of `Inv` reads. -/
def Fld.reads : Fld → List Part
  | .configEq => [.config]
  | .values => [.values]
  | .known => []
  | .queue => [.outputs]
  | .queueRoom => [.outputs, .lease, .phase]
  | .shape => shapeParts
  | .accepted => []
  | .start => [.phase, .lease, .candidate]
  | .lastState => .now :: stateParts
  | .lastXid => [.lastXid]
  | .retry => [.tries, .candidate, .nextAt]
  | .due => [.now]
  | .scratchRoom => [.scratch]
  | .noReuse => [.rebootRejected]
  | .tried => [.phase, .knownTried, .discoverDestination, .config]
  | .collected => [.phase, .offerCount, .offers]
  | .ctxSome => [.phase, .candidate]
  | .nowLe => [.now]
  | .waits => [.phase, .nextAt, .offerCount, .chooseAt, .now]

/-- Whether `f` reads the ghost state `g`. -/
def Fld.readsGhost : Fld → Bool
  | .start | .lastState | .noReuse | .tried | .collected => true
  | _ => false

/-- Whether `f` reads the trace `T`. -/
def Fld.readsTrace : Fld → Bool
  | .start | .lastState | .lastXid | .retry | .due | .ctxSome => true
  | _ => false

/-- Whether `f` reads a part in `changed`. -/
def Fld.Touched (f : Fld) (changed : List Part) : Bool :=
  f.reads.any fun p => decide (p ∈ changed)

/-- Whether `f` reads a changed part, or a ghost/trace that was not kept. -/
def Fld.TouchedStep (f : Fld) (changed : List Part) (gKept tKept : Bool) : Bool :=
  f.Touched changed || (!gKept && f.readsGhost) || (!tKept && f.readsTrace)

theorem Fld.untouched {f : Fld} {changed : List Part}
    (h : f.Touched changed = false) : ∀ p ∈ f.reads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

theorem Fld.untouchedStep_parts {f : Fld} {changed : List Part} {gKept tKept : Bool}
    (h : f.TouchedStep changed gKept tKept = false) : ∀ p ∈ f.reads, p ∉ changed := by
  simp only [Fld.TouchedStep, Bool.or_eq_false_iff] at h
  exact Fld.untouched h.1.1

theorem Fld.untouchedStep_ghost {f : Fld} {changed : List Part} {gKept tKept : Bool}
    (h : f.TouchedStep changed gKept tKept = false) (hr : f.readsGhost = true) :
    gKept = true := by
  cases gKept <;> simp_all [Fld.TouchedStep]

theorem Fld.untouchedStep_trace {f : Fld} {changed : List Part} {gKept tKept : Bool}
    (h : f.TouchedStep changed gKept tKept = false) (hr : f.readsTrace = true) :
    tKept = true := by
  cases tKept <;> simp_all [Fld.TouchedStep]

section InvFrame

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8))
  (inst : Memory M B O Q V W S) (OUT : Nat) (EInst : Entropy E)

/-- Each field's exact statement in `DhcpClientView.Inv`. -/
def Fld.holds (f : Fld) (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) : Prop :=
  match f with
  | .configEq => c.config = config
  | .values => inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals
  | .known => ∀ a, config.known_server = some a →
      Dhcp.hostAddress (DhcpEngineClient.ofU32 (num a)) = true
  | .queue => Queued inst OUT c.outputs (itemsOf inst c.outputs)
  | .queueRoom => (itemsOf inst c.outputs).length + unchecked c ≤ OUT
  | .shape => Shape asRef inst c
  | .accepted => DhcpClientEncode.Accepted config vals.val
  | .start => T = [] → c.phase = .Stopped ∧ c.lease = none ∧ c.candidate = none ∧ g = ghost0
  | .lastState => ∀ r ∈ (T.map (·.1)).getLast?,
      r.s' = stateOf asRef inst c g ∧ r.e.time ≤ c.now.val
  | .lastXid => Dhcp.lastXid (T.map (·.1)) = c.last_xid.map DhcpEngineClient.ofU32
  | .retry => ∀ start count sent,
      Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) →
      c.tries.val = count + 1 ∧ c.candidate = none ∧
      ∃ t, c.next_at = some t ∧
        t.val = sent + pol count ((srcOf EInst entropy T).jitter start count)
  | .due => DueLe (srcOf EInst entropy T) (T.map (·.1)) c.now.val
  | .scratchRoom => ∀ sc,
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.scratch = ok sc →
      65507 ≤ sc.val.length
  | .noReuse => c.reboot_rejected = false → g.noReuse = []
  | .tried => c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Informing → g.broadcastTried = triedOf c
  | .collected => c.phase = .Selecting → ∀ k < c.offer_count.val, ∀ o,
      (rowsOf inst c.offers)[k]? = some (some o) → msgOf asRef o.message ∈ g.offers
  | .ctxSome => (stateOf asRef inst c g).retryWaiting = true →
      (Dhcp.clientRetryContext (T.map (·.1))).isSome = true
  | .nowLe => c.now.val ≤ 2 ^ 62
  | .waits => Waits c

theorem inv_iff (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) :
    Inv asRef inst OUT EInst config vals entropy c g T ↔
      ∀ f : Fld, f.holds asRef inst OUT EInst config vals entropy c g T := by
  constructor
  · intro h f
    cases f with
    | configEq => exact h.config_eq
    | values => exact h.values
    | known => exact h.known
    | queue => exact h.queue
    | queueRoom => exact h.queue_room
    | shape => exact h.shape
    | accepted => exact h.accepted
    | start => exact h.start
    | lastState => exact h.last_state
    | lastXid => exact h.last_xid
    | retry => exact h.retry
    | due => exact h.due
    | scratchRoom => exact h.scratch_room
    | noReuse => exact h.no_reuse
    | tried => exact h.tried
    | collected => exact h.collected
    | ctxSome => exact h.ctx_some
    | nowLe => exact h.now_le
    | waits => exact h.waits
  · intro h
    exact
      { config_eq := h .configEq
        values := h .values
        known := h .known
        queue := h .queue
        queue_room := h .queueRoom
        shape := h .shape
        accepted := h .accepted
        start := h .start
        last_state := h .lastState
        last_xid := h .lastXid
        retry := h .retry
        due := h .due
        scratch_room := h .scratchRoom
        no_reuse := h .noReuse
        tried := h .tried
        collected := h .collected
        ctx_some := h .ctxSome
        now_le := h .nowLe
        waits := h .waits }

theorem stateOf_agree {c c' : Client B M O Q V W S} {g : Ghost}
    (ha : ClientAgree stateParts c c') :
    stateOf asRef inst c' g = stateOf asRef inst c g := by
  have hph : c'.phase = c.phase := ha .phase (by decide)
  have hx : c'.xid = c.xid := ha .xid (by decide)
  have hrq : c'.request_at = c.request_at := ha .requestAt (by decide)
  have hst : c'.started_at = c.started_at := ha .startedAt (by decide)
  have hds : c'.discover_secs = c.discover_secs := ha .discoverSecs (by decide)
  have hdd : c'.discover_destination = c.discover_destination := ha .discoverDestination (by decide)
  have hch : c'.chosen = c.chosen := ha .chosen (by decide)
  have hle : c'.lease = c.lease := ha .lease (by decide)
  have hre : c'.remembered = c.remembered := ha .remembered (by decide)
  have hia : c'.inform_address = c.inform_address := ha .informAddress (by decide)
  have hcf : c'.config = c.config := ha .config (by decide)
  have hvl : c'.values = c.values := ha .values (by decide)
  have hca : c'.candidate = c.candidate := ha .candidate (by decide)
  simp only [stateOf, valsOf, hph, hx, hrq, hst, hds, hdd, hch, hle, hre, hia, hcf, hvl, hca]

theorem Fld.frame (f : Fld) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c c' : Client B M O Q V W S} {g g' : Ghost}
    {T T' : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (ha : ClientAgree f.reads c c')
    (hg : f.readsGhost = true → g' = g)
    (ht : f.readsTrace = true → T' = T)
    (h : f.holds asRef inst OUT EInst config vals entropy c g T) :
    f.holds asRef inst OUT EInst config vals entropy c' g' T' := by
  cases f with
  | shape =>
    refine (shape_iff asRef inst c').2 fun sf => sf.frame asRef inst ?_ ((shape_iff asRef inst c).1 h sf)
    intro p hp
    apply ha p
    cases sf <;> simp only [ShapeFld.reads, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | lastState =>
    have hnow : c'.now = c.now := ha .now (by decide)
    have hst : ClientAgree stateParts c c' := fun p hp => ha p (List.mem_cons_of_mem _ hp)
    have hge := hg rfl
    have hte := ht rfl
    simp only [Fld.holds] at h ⊢
    rw [hte, hge, hnow, stateOf_agree asRef inst hst]
    exact h
  | ctxSome =>
    have hph : c'.phase = c.phase := ha .phase (by decide)
    have hca : c'.candidate = c.candidate := ha .candidate (by decide)
    have hte := ht rfl
    simp only [Fld.holds, Dhcp.ClientState.retryWaiting, stateOf, hph, hca, hte] at h ⊢
    exact h
  | queueRoom =>
    have ho : c'.outputs = c.outputs := ha .outputs (by decide)
    have hl : c'.lease = c.lease := ha .lease (by decide)
    have hp : c'.phase = c.phase := ha .phase (by decide)
    simp only [Fld.holds, unchecked, ho, hl, hp] at h ⊢
    exact h
  | tried =>
    have hp : c'.phase = c.phase := ha .phase (by decide)
    have hk : c'.known_tried = c.known_tried := ha .knownTried (by decide)
    have hd : c'.discover_destination = c.discover_destination := ha .discoverDestination (by decide)
    have hc : c'.config = c.config := ha .config (by decide)
    have hge := hg rfl
    simp only [Fld.holds, triedOf, hp, hk, hd, hc, hge] at h ⊢
    exact h
  | start =>
    have hp : c'.phase = c.phase := ha .phase (by decide)
    have hl : c'.lease = c.lease := ha .lease (by decide)
    have hc : c'.candidate = c.candidate := ha .candidate (by decide)
    have hge := hg rfl
    have hte := ht rfl
    simp only [Fld.holds, hp, hl, hc, hge, hte] at h ⊢
    exact h
  | lastXid =>
    have hx : c'.last_xid = c.last_xid := ha .lastXid (by decide)
    have hte := ht rfl
    simp only [Fld.holds, hx, hte] at h ⊢
    exact h
  | retry =>
    have htr : c'.tries = c.tries := ha .tries (by decide)
    have hca : c'.candidate = c.candidate := ha .candidate (by decide)
    have hna : c'.next_at = c.next_at := ha .nextAt (by decide)
    have hte := ht rfl
    simp only [Fld.holds, htr, hca, hna, hte] at h ⊢
    exact h
  | due =>
    have hn : c'.now = c.now := ha .now (by decide)
    have hte := ht rfl
    simp only [Fld.holds, hn, hte] at h ⊢
    exact h
  | collected =>
    have hp : c'.phase = c.phase := ha .phase (by decide)
    have hn : c'.offer_count = c.offer_count := ha .offerCount (by decide)
    have ho : c'.offers = c.offers := ha .offers (by decide)
    have hge := hg rfl
    simp only [Fld.holds, hp, hn, ho, hge] at h ⊢
    exact h
  | waits =>
    have hp : c'.phase = c.phase := ha .phase (by decide)
    have hx : c'.next_at = c.next_at := ha .nextAt (by decide)
    have hk : c'.offer_count = c.offer_count := ha .offerCount (by decide)
    have hc : c'.choose_at = c.choose_at := ha .chooseAt (by decide)
    have hn : c'.now = c.now := ha .now (by decide)
    exact ⟨by rw [hp, hx, hn]; exact h.pause, by rw [hp, hk, hc, hn]; exact h.window⟩
  | noReuse =>
    have hr : c'.reboot_rejected = c.reboot_rejected := ha .rebootRejected (by decide)
    have hge := hg rfl
    simp only [Fld.holds, hr, hge] at h ⊢
    exact h
  | _ =>
    simp only [Fld.reads, ClientAgree, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Part.Same] at ha
    simp only [Fld.holds] at h ⊢
    simp_all

variable {OUT}

/-- Frame theorem for `DhcpClientView.Inv` across a step that may also update
the ghost state `g` and trace `T`. -/
theorem inv_frame_step {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c c' : Client B M O Q V W S} {g g' : Ghost}
    {T T' : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (h : Inv asRef inst OUT EInst config vals entropy c g T)
    (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same c c')
    (gKept : Bool) (hg : gKept = true → g' = g)
    (tKept : Bool) (ht : tKept = true → T' = T)
    (rest : ∀ f : Fld, f.TouchedStep changed gKept tKept = true →
      f.holds asRef inst OUT EInst config vals entropy c' g' T') :
    Inv asRef inst OUT EInst config vals entropy c' g' T' := by
  refine (inv_iff asRef inst OUT EInst config vals entropy c' g' T').2 fun f => ?_
  cases hts : f.TouchedStep changed gKept tKept with
  | true => exact rest f hts
  | false =>
    exact f.frame asRef inst OUT EInst
      (fun p hp => same p (Fld.untouchedStep_parts hts p hp))
      (fun hr => hg (Fld.untouchedStep_ghost hts hr))
      (fun hr => ht (Fld.untouchedStep_trace hts hr))
      ((inv_iff asRef inst OUT EInst config vals entropy c g T).1 h f)

/-- Frame theorem for `DhcpClientView.Inv` when only client fields in `changed`
change (`g` and `T` are unchanged). -/
theorem inv_frame {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c c' : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (h : Inv asRef inst OUT EInst config vals entropy c g T)
    (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same c c')
    (rest : ∀ f : Fld, f.Touched changed = true →
      f.holds asRef inst OUT EInst config vals entropy c' g T) :
    Inv asRef inst OUT EInst config vals entropy c' g T := by
  refine inv_frame_step asRef inst EInst h changed same true (fun _ => rfl) true (fun _ => rfl) ?_
  intro f hf
  simp only [Fld.TouchedStep, Bool.not_true, Bool.false_and, Bool.or_false] at hf
  exact rest f hf

/-- Whether `f` is not `shape` and reads a changed part, ghost, or trace. -/
def Fld.TouchedNonShape (f : Fld) (changed : List Part) (gKept tKept : Bool) : Bool :=
  decide (f ≠ .shape) && f.TouchedStep changed gKept tKept

/-- Frame theorem for `DhcpClientView.Inv` that also frames `Shape` by
`changed`, leaving only touched `ShapeFld`s and touched non-`shape` `Fld`s. -/
theorem inv_frame_with_shape {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c c' : Client B M O Q V W S} {g g' : Ghost}
    {T T' : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (h : Inv asRef inst OUT EInst config vals entropy c g T)
    (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same c c')
    (gKept : Bool) (hg : gKept = true → g' = g)
    (tKept : Bool) (ht : tKept = true → T' = T)
    (hshape : ∀ sf : ShapeFld, sf.Touched changed = true → sf.holds asRef inst c')
    (rest : ∀ f : Fld, f.TouchedNonShape changed gKept tKept = true →
      f.holds asRef inst OUT EInst config vals entropy c' g' T') :
    Inv asRef inst OUT EInst config vals entropy c' g' T' := by
  refine inv_frame_step asRef inst EInst h changed same gKept hg tKept ht fun f hf => ?_
  by_cases hs : f = .shape
  · subst hs
    exact shape_frame asRef inst h.shape changed same hshape
  · exact rest f (by simp [Fld.TouchedNonShape, hs, hf])

end InvFrame

end DhcpClientInvFrame
