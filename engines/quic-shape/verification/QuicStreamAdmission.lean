module
public import FictionetEngineQuicShape
public import QuicStreamNamesFacts
@[expose] public section

/-! Stream-name admission and the lazy ordered output of implicit peer opens,
proved against the QUIC stream spec through the translated Rust. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape.stream

namespace QuicStreamAdmission

def NamesRep (r : Names) (m : QuicStreamSpec.Machine) (k : Nat) : Prop :=
  r.next.val = m.nextNames k ∧ r.limit.val = m.nameLimit k

def Legal (r : Names) : Prop :=
  r.next.val ≤ r.limit.val ∧ r.limit.val ≤ QuicStreamSpec.streamBound

def ids (batch : Openings) : List Nat :=
  List.range' batch.next.val
    (if batch.next.val ≤ batch.last.val then (batch.last.val - batch.next.val) / 4 + 1 else 0) 4

theorem new_spec (limit : U64) :
    Names.new limit ⦃ r => match r with
    | none => QuicStreamSpec.streamBound < limit.val
    | some names => names.next.val = 0 ∧ names.limit = limit ∧ Legal names ⦄ := by
  unfold Names.new Legal
  rw [COUNT_LIMIT]
  split <;> simp [WP.spec_ok, QuicStreamSpec.streamBound] <;> scalar_tac

theorem extend_spec (r : Names) (limit : U64) (legal : Legal r) :
    Names.extend r limit ⦃ (taken, next) =>
      (taken = true ↔ limit.val ≤ QuicStreamSpec.streamBound) ∧
      (taken = false → next = r) ∧ next.next = r.next ∧
      (taken = true → next.limit.val = max r.limit.val limit.val) ∧ Legal next ⦄ := by
  obtain ⟨hn, hl⟩ := legal
  change r.limit.val ≤ 2 ^ 60 at hl
  unfold Names.extend Legal
  rw [COUNT_LIMIT]
  split
  · simp [WP.spec_ok, QuicStreamSpec.streamBound]
    scalar_tac
  · split
    · simp [WP.spec_ok, QuicStreamSpec.streamBound]
      scalar_tac
    · simp [WP.spec_ok, QuicStreamSpec.streamBound]
      scalar_tac

theorem holds_spec (batch : Openings) :
    Openings.Insts.Fictionet_coreHoldsU64.holds batch = ok (decide (ids batch ≠ [])) := by
  unfold Openings.Insts.Fictionet_coreHoldsU64.holds Openings.pending ids
  by_cases h : batch.next.val ≤ batch.last.val
  · have hr : batch.next ≤ batch.last := by scalar_tac
    simp [h, hr]
  · have hr : ¬ batch.next ≤ batch.last := by scalar_tac
    simp [h, hr]

theorem pull_spec (batch : Openings) (last : batch.last.val < QuicStreamSpec.bound) :
    Openings.Insts.Fictionet_coreSourceU64.next batch ⦃ (item, next) =>
      next.last = batch.last ∧ item.map (·.val) = (ids batch).head? ∧
      ids next = (ids batch).tail ⦄ := by
  unfold Openings.Insts.Fictionet_coreSourceU64.next Openings.pull
  change batch.last.val < 2 ^ 62 at last
  split
  · rename_i empty
    have empty' : ¬ batch.next.val ≤ batch.last.val := by scalar_tac
    simp [WP.spec_ok, ids, empty']
    omega
  · rename_i nonempty
    have room : batch.next.val ≤ batch.last.val := by scalar_tac
    step as ⟨atNext, hnext⟩
    simp only [ids, room, ite_true, List.range'_succ, List.head?_cons,
      Option.map_some, List.tail_cons, true_and]
    simp only [hnext]
    congr 1
    split <;> omega

def direction : Direction → QuicStreamSpec.Dir
  | .Bidi => .bidi
  | .Uni => .uni

/-- Open exactly the next available local name, using the RFC direction and
initiator bits. At the limit report the value that blocks the open. -/
theorem open_spec (r : Names) (server closed : Bool) (dir : Direction) (legal : Legal r) :
    Names.open r server closed dir ⦃ (result, next) =>
      next.limit = r.limit ∧ Legal next ∧ match result with
      | .Closed => closed = true ∧ next = r
      | .Blocked limit => closed = false ∧ r.limit.val ≤ r.next.val ∧ limit = r.limit ∧ next = r
      | .Opened id =>
        closed = false ∧ r.next.val < r.limit.val ∧ next.next.val = r.next.val + 1 ∧
        id.val = 4 * r.next.val + ((if server then 1 else 0) +
          (if direction dir = .uni then 2 else 0)) ⦄ := by
  obtain ⟨hn, hl⟩ := legal
  change r.limit.val ≤ 2 ^ 60 at hl
  unfold Names.open
  cases closed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [WP.spec_ok, Legal]
      refine ⟨rfl, ⟨hn, hl⟩, trivial, ?_, rfl, rfl⟩
      scalar_tac
    · rename_i available
      have hr : r.next.val < r.limit.val := by scalar_tac
      cases server <;> cases dir <;>
        simp only [↓reduceIte, Bool.false_eq_true, bind_ok, direction] <;>
        step* <;> simp only [Legal, QuicStreamSpec.streamBound] <;> scalar_tac
  · simp [WP.spec_ok, Legal, QuicStreamSpec.streamBound, hn]
    exact hl

theorem commit_spec (r : Names) (batch : Openings) (legal : Legal r) :
    Names.commit r batch ⦃ (taken, next) =>
      (taken = true ↔
        r.next.val ≤ batch.last.val / 4 ∧ batch.last.val / 4 < r.limit.val ∧
        batch.next.val = 4 * r.next.val + batch.last.val % 4) ∧
      (taken = false → next = r) ∧
      (taken = true → next.next.val = batch.last.val / 4 + 1) ∧
      next.limit = r.limit ∧ Legal next ⦄ := by
  obtain ⟨hn, hl⟩ := legal
  change r.limit.val ≤ 2 ^ 60 at hl
  unfold Names.commit
  step as ⟨last, hlast⟩
  split
  · simp [WP.spec_ok, Legal, QuicStreamSpec.streamBound, hn]
    scalar_tac
  · split
    · simp [WP.spec_ok, Legal, QuicStreamSpec.streamBound, hn]
      scalar_tac
    · step as ⟨base, hbase⟩
      step as ⟨kind, hkind⟩
      step as ⟨first, hfirst⟩
      split
      · simp [WP.spec_ok, Legal, QuicStreamSpec.streamBound, hn]
        scalar_tac
      · step as ⟨cursor, hcursor⟩
        simp [Legal, QuicStreamSpec.streamBound]
        scalar_tac

def frame {B : Type} (bytes : B → List UInt8) : Frame B → QuicStreamSpec.Frame
  | .Stream id offset data fin =>
      .stream id.val offset.val ((bytes data.bytes).drop data.start.val |>.take
        (data.end.val - data.start.val)) fin
  | .ResetStream id error size => .resetStream id.val error.val size.val
  | .StopSending id error => .stopSending id.val error.val
  | .MaxData limit => .maxData limit.val
  | .MaxStreamData id limit => .maxStreamData id.val limit.val
  | .MaxStreams dir limit => .maxStreams (direction dir) limit.val
  | .DataBlocked limit => .dataBlocked limit.val
  | .StreamDataBlocked id limit => .streamDataBlocked id.val limit.val
  | .StreamsBlocked dir limit => .streamsBlocked (direction dir) limit.val

def owned {B : Type} (bytes : B → List UInt8) (piece : fictionet_core.piece.Piece B) :
    ByteStream.Service.Range :=
  ⟨((bytes piece.bytes).drop piece.start.val).take (piece.end.val - piece.start.val),
    (bytes piece.bytes).length⟩

def action {B : Type} (bytes : B → List UInt8) : Input B → QuicStreamSpec.Action
  | .Receive f => .receive (frame bytes f)
  | .Transmit f => .transmit (frame bytes f)
  | .Priority id value => .priority id.val value.val
  | .NotifyReadable id => .notifyReadable id.val
  | .NotifyWriteBlocked id => .notifyWriteBlocked id.val
  | .DeliveryMode id ordered => .deliveryMode id.val ordered
  | .Write id piece => .write id.val (owned bytes piece)
  | .Finish id => .finish id.val
  | .Reset id error => .reset id.val error.val
  | .Stop id error => .stop id.val error.val
  | .Deliver id piece => .deliver id.val (owned bytes piece)
  | .DeliverAt id offset piece => .deliverAt id.val offset.val (owned bytes piece)
  | .EndRead id => .endRead id.val
  | .ReadReset id => .readReset id.val
  | .Acknowledge sentAt f => .acknowledge sentAt.val (frame bytes f)
  | .Lost sentAt f => .lost sentAt.val (frame bytes f)
  | .Open dir => .open (direction dir)
  | .CancelOpen dir => .cancelOpen (direction dir)
  | .Accept dir count => .accept (direction dir) count.val
  | .Tick elapsed flight => .tick elapsed.val flight.val
  | .Closed => .closed
  | .Retire id => .retire id.val

def peerName : QuicStreamSpec.Action → Option (Nat × Bool)
  | .receive (.stream id ..) | .receive (.resetStream id ..) |
      .receive (.streamDataBlocked id _) => some (id, false)
  | .receive (.maxStreamData id _) | .receive (.stopSending id _) => some (id, true)
  | _ => none

theorem peer_name_spec {B : Type} (bytes : B → List UInt8) (input : Input B) :
    Input.peer_name input ⦃ r => r.map (fun (id, sending) => (id.val, sending)) =
      peerName (action bytes input) ⦄ := by
  cases input with
  | Receive f => cases f <;> simp [Input.peer_name, action, peerName, frame, WP.spec_ok]
  | _ => simp [Input.peer_name, action, peerName, WP.spec_ok]

/-- What each admission result says about the stream spec. `Existing` is a name
below its type's mark (RFC 9000 section 2.1: a stream ID is used once): its
row is live and `prepare` returns it, or the row was retired and the spec
ignores the frame (`RetiredName`, section 4.5). Every other result is for a
name that is not retired, where the spec's outcome is `prepare`'s. -/
def Prepared (m : QuicStreamSpec.Machine) (id : U64) (sending : Bool) : PeerAdmission → Prop
  | .Encoding => ¬ QuicStreamSpec.RetiredName m id.val sending ∧
      QuicStreamSpec.prepare m id.val sending = .error .encoding
  | .StreamState => ¬ QuicStreamSpec.RetiredName m id.val sending ∧
      QuicStreamSpec.prepare m id.val sending = .error .streamState
  | .StreamLimit => ¬ QuicStreamSpec.RetiredName m id.val sending ∧
      QuicStreamSpec.prepare m id.val sending = .error .streamLimit
  | .Existing => id.val / 4 < m.nextNames (id.val % 4) ∧
      ((∃ s, m.streams id.val = some s ∧
          QuicStreamSpec.prepare m id.val sending = .ok (m, s, [])) ∨
        QuicStreamSpec.RetiredName m id.val sending)
  | .New batch => ¬ QuicStreamSpec.RetiredName m id.val sending ∧ batch.last = id ∧ batch.last.val < QuicStreamSpec.bound ∧
      batch.next.val = 4 * m.nextNames (id.val % 4) + id.val % 4 ∧
      m.nextNames (id.val % 4) ≤ id.val / 4 ∧ id.val / 4 < m.nameLimit (id.val % 4) ∧
      QuicStreamSpec.prepare m id.val sending =
        .ok (QuicStreamSpec.openThrough m id.val, QuicStreamSpec.initial m id.val,
          (ids batch).map (fun i => .deliver (.opened i false)))

theorem prepare_spec (r : Names) (m : QuicStreamSpec.Machine) (id : U64) (sending : Bool)
    (names : QuicStreamSpec.Names m) (rep : NamesRep r m (id.val % 4)) :
    Names.prepare r m.server id sending ⦃ result => Prepared m id sending result ⦄ := by
  obtain ⟨hn, hl⟩ := rep
  have legal := names.limits (id.val % 4) (by omega)
  have limit : r.limit.val ≤ 2 ^ 60 := by
    simpa only [hl, QuicStreamSpec.streamBound] using legal.2
  unfold Names.prepare
  rw [ID_LIMIT]
  split
  · rename_i outOfRange
    have invalid : QuicStreamSpec.bound ≤ id.val := by
      unfold QuicStreamSpec.bound
      scalar_tac
    have active : ¬ QuicStreamSpec.RetiredName m id.val sending := fun retired =>
      Nat.not_le.mpr retired.1 invalid
    simp [WP.spec_ok, Prepared, QuicStreamSpec.prepare, invalid, active]
  · rename_i inRange
    have valid : id.val < QuicStreamSpec.bound := by
      unfold QuicStreamSpec.bound
      scalar_tac
    step as ⟨parity, hp⟩
    step as ⟨kind, hk⟩
    have parityEq : decide (parity = 1#u64) = (id.val % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    have kindEq : decide (kind ≥ 2#u64) = decide (id.val % 4 ≥ 2) :=
      decide_eq_decide.mpr (by scalar_tac)
    have localIff : ((parity = 1#u64) = (m.server = true)) ↔
        QuicStreamSpec.Local m id.val = true := by
      cases hs : m.server <;> simp [QuicStreamSpec.Local, hs, ← parityEq]
    simp only [localIff, kindEq, Bool.decide_coe]
    split
    · rename_i wrong
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at wrong
      have active : ¬ QuicStreamSpec.RetiredName m id.val sending := fun retired =>
        retired.2.1 wrong
      simp [WP.spec_ok, Prepared, QuicStreamSpec.prepare, Nat.not_le.mpr valid, wrong, active]
    · rename_i correct
      have directionOk : ¬ (id.val % 4 ≥ 2 ∧ QuicStreamSpec.Local m id.val ≠ sending) := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] using correct
      step as ⟨number, hnumber⟩
      have rule : QuicStreamSpec.prepare m id.val sending =
          (match m.streams id.val with
          | some s => .ok (m, s, [])
          | none =>
            if QuicStreamSpec.Local m id.val then .error .streamState
            else if id.val / 4 ≥ m.nameLimit (id.val % 4) then .error .streamLimit
            else .ok (QuicStreamSpec.openThrough m id.val, QuicStreamSpec.initial m id.val,
              QuicStreamSpec.opened m id.val)) := by
        simp only [QuicStreamSpec.prepare, Nat.not_le.mpr valid, directionOk, ite_false]
        cases m.streams id.val <;> simp
      split
      · rename_i present
        have present' : id.val / 4 < m.nextNames (id.val % 4) := by scalar_tac
        simp only [WP.spec_ok, Prepared]
        refine ⟨present', ?_⟩
        cases lookup : m.streams id.val with
        | none => exact .inr ⟨valid, directionOk, present', lookup⟩
        | some s => exact .inl ⟨s, rfl, by simp [rule, lookup]⟩
      · rename_i fresh
        have fresh' : m.nextNames (id.val % 4) ≤ id.val / 4 := by scalar_tac
        have absent := QuicStreamSpec.fresh_absent names fresh'
        have active : ¬ QuicStreamSpec.RetiredName m id.val sending := fun retired =>
          Nat.not_le.mpr retired.2.2.1 fresh'
        split
        · rename_i localName
          simp [WP.spec_ok, Prepared, rule, absent, localName, active]
        · rename_i peer
          have peer' : QuicStreamSpec.Local m id.val = false := by
            simpa using peer
          split
          · rename_i outside
            have outside' : m.nameLimit (id.val % 4) ≤ id.val / 4 := by scalar_tac
            simp [WP.spec_ok, Prepared, rule, absent, peer', outside', active]
          · rename_i inside
            have inside' : id.val / 4 < m.nameLimit (id.val % 4) := by scalar_tac
            have small : r.next.val < 2 ^ 60 := by omega
            step as ⟨base, hb⟩
            step as ⟨start, hs⟩
            have first : start.val = 4 * m.nextNames (id.val % 4) + id.val % 4 := by omega
            have nonempty : start.val ≤ id.val := by omega
            have count : (id.val - start.val) / 4 + 1 = id.val / 4 + 1 - m.nextNames (id.val % 4) := by
              omega
            have batchIds : ids ⟨start, id⟩ = QuicStreamSpec.createdIds m id.val := by
              change List.range' start.val (if start.val ≤ id.val then (id.val - start.val) / 4 + 1 else 0) 4 = _
              rw [ite_eq_left nonempty, count, QuicStreamSpec.createdIds_range names, first]
            simp [Prepared, valid, first, fresh', inside', rule, absent, peer', batchIds, active,
              Nat.not_le.mpr inside', QuicStreamSpec.opened]

/-- A prepared peer batch commits exactly the mark advanced by openThrough. -/
theorem commit_prepared (r : Names) (m : QuicStreamSpec.Machine) (id : U64) (sending : Bool)
    (batch : Openings) (names : QuicStreamSpec.Names m) (rep : NamesRep r m (id.val % 4))
    (prepared : Prepared m id sending (.New batch)) :
    Names.commit r batch ⦃ (taken, next) => taken = true ∧
      NamesRep next (QuicStreamSpec.openThrough m id.val) (id.val % 4) ⦄ := by
  obtain ⟨_, last, _, first, lower, upper, _⟩ := prepared
  have legal : Legal r := by simpa only [Legal, rep.1, rep.2] using names.limits (id.val % 4) (by omega)
  apply WP.spec_mono (commit_spec r batch legal)
  rintro ⟨taken, next⟩ ⟨when, _, advance, limit, _⟩
  have accepted : taken = true := when.mpr (by simpa only [last, rep.1, rep.2] using ⟨lower, upper, first⟩)
  refine ⟨accepted, ?_, ?_⟩
  · simp [QuicStreamSpec.openThrough, Admission.advance, advance accepted, last,
      Nat.max_eq_right (by omega : m.nextNames (id.val % 4) ≤ id.val / 4 + 1)]
  · simpa only [QuicStreamSpec.openThrough, limit] using rep.2

def localKind (m : QuicStreamSpec.Machine) (dir : Direction) : Nat :=
  (if m.server then 1 else 0) + (if direction dir = .uni then 2 else 0)

/-- The two-sided name transition for an application Open. The result's
emitted effects and the affected type's mark agree with the machine step. -/
theorem open_step (r : Names) (m : QuicStreamSpec.Machine) (dir : Direction)
    (names : QuicStreamSpec.Names m) (rep : NamesRep r m (localKind m dir)) :
    Names.open r m.server m.closed dir ⦃ (result, next) =>
      match result with
      | .Closed => next = r ∧
          ¬ ∃ effects after, QuicStreamSpec.MachineStep m (.open (direction dir)) effects after
      | .Blocked limit => ∃ after, NamesRep next after (localKind m dir) ∧
          QuicStreamSpec.MachineStep m (.open (direction dir))
            [.wire (.streamsBlocked (direction dir) limit.val), .deliver (.blocked (direction dir))] after
      | .Opened id => ∃ after, NamesRep next after (localKind m dir) ∧
          QuicStreamSpec.MachineStep m (.open (direction dir)) [.deliver (.opened id.val true)] after ⦄ := by
  have kindLt : localKind m dir < 4 := by
    unfold localKind
    split <;> split <;> omega
  have limits := names.limits (localKind m dir) kindLt
  have legal : Legal r := by simpa only [Legal, rep.1, rep.2] using limits
  apply WP.spec_mono (open_spec r m.server m.closed dir legal)
  rintro ⟨result, next⟩ ⟨limitEq, _, outcome⟩
  cases result with
  | Closed =>
    exact ⟨outcome.2, fun ⟨_, _, h⟩ => QuicStreamSpec.closed_no_open outcome.1 h⟩
  | Blocked limit =>
    obtain ⟨live, blocked, rfl, rfl⟩ := outcome
    have exhausted : m.nameLimit (localKind m dir) ≤ m.nextNames (localKind m dir) := by
      simpa only [rep.1, rep.2] using blocked
    refine ⟨{ m with openDemand := Function.update m.openDemand (direction dir) true }, rep, ?_⟩
    rw [rep.2]
    exact QuicStreamSpec.MachineStep.blocked live rfl exhausted
  | Opened id =>
    obtain ⟨live, free, advanced, issued⟩ := outcome
    have credit : m.nextNames (localKind m dir) < m.nameLimit (localKind m dir) := by
      simpa only [rep.1, rep.2] using free
    have eqId : id.val = 4 * m.nextNames (localKind m dir) + localKind m dir := by
      simpa only [localKind, rep.1] using issued
    refine ⟨_, ?_, QuicStreamSpec.MachineStep.open live rfl ⟨credit, lt_of_lt_of_le credit limits.2⟩ eqId⟩
    have kindEq : id.val % 4 = localKind m dir := by omega
    have indexEq : id.val / 4 = m.nextNames (localKind m dir) := by omega
    constructor
    · simp [QuicStreamSpec.openThrough, kindEq, Admission.advance, indexEq, advanced, rep.1]
    · simpa [QuicStreamSpec.openThrough, limitEq] using rep.2

#print axioms prepare_spec
#print axioms commit_prepared
#print axioms open_step

end QuicStreamAdmission
