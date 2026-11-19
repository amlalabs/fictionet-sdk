module
public import QuicStreamAdmission
import Table
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape.stream
open QuicStreamAdmission

namespace QuicStreamNamesWitness

def params : QuicStreamSpec.Parameters :=
  { maxData := 0, bidiLocal := 0, bidiRemote := 0, uni := 0, streamsBidi := 4, streamsUni := 0 }
def start : QuicStreamSpec.Machine := QuicStreamSpec.init false params params
def first : Names := ⟨0#u64, 4#u64⟩
def outgoing : Openings := ⟨1#u64, 9#u64⟩

private theorem add_eq (x y z : U64) (sum : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨value, returned, exactValue⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := x) (y := y) (by rw [sum]; scalar_tac))
  rw [returned, UScalar.eq_of_val_eq (exactValue.trans sum)]

theorem start_initial : QuicStreamSpec.Initial start := by
  have proper : params.Valid := by
    constructor <;> decide
  refine ⟨false, params, params, 1000, 65536, 65536, _, proper, proper, by decide, ?_, rfl⟩
  unfold QuicStreamSpec.Configured ByteStream.Ownership.Limits.Valid
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def choice : QuicStreamSpec.Choice := ⟨false, false, false, false, false, none, true, .protocolViolation⟩

/-- An authenticated decoded STREAM_DATA_BLOCKED naming stream 9 opens
server streams 1, 5 and 9 at a client, in that order. -/
theorem peer_open_run :
    Names.new 4#u64 = ok (some first) ∧
    Input.peer_name (Input.Receive (Frame.StreamDataBlocked 9#u64 0#u64) : Input Unit) =
      ok (some (9#u64, false)) ∧
    Names.prepare first false 9#u64 false = ok (.New outgoing) ∧
    Names.commit first outgoing = ok (true, ⟨3#u64, 4#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next outgoing = ok (some 1#u64, ⟨5#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨5#u64, 9#u64⟩ = ok (some 5#u64, ⟨9#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨9#u64, 9#u64⟩ = ok (some 9#u64, ⟨13#u64, 9#u64⟩) ∧
    Openings.Insts.Fictionet_coreSourceU64.next ⟨13#u64, 9#u64⟩ = ok (none, ⟨13#u64, 9#u64⟩) ∧
    NamesRep ⟨3#u64, 4#u64⟩ (QuicStreamSpec.openThrough start 9) 1 ∧
    QuicStreamSpec.MachineStep start (.receive (.streamDataBlocked 9 0))
      [.deliver (.opened 1 false), .deliver (.opened 5 false), .deliver (.opened 9 false)]
      (QuicStreamSpec.openThrough start 9) := by
  have made : Names.new 4#u64 = ok (some first) := by rw [Names.new, COUNT_LIMIT]; rfl
  have planned : Names.prepare first false 9#u64 false = ok (.New outgoing) := by
    simp only [Names.prepare, ID_LIMIT, first, outgoing]
    have parity : 9#u64 % 2#u64 = ok 1#u64 := by cbv
    have kind : 9#u64 % 4#u64 = ok 1#u64 := by cbv
    have number : 9#u64 / 4#u64 = ok 2#u64 := by cbv
    have base : 4#u64 * 0#u64 = ok 0#u64 := by cbv
    simp only [parity, kind, number, base, add_eq 0#u64 1#u64 1#u64 (by decide), bind_ok]
    cbv
  have committed : Names.commit first outgoing = ok (true, ⟨3#u64, 4#u64⟩) := by
    simp only [Names.commit, first, outgoing]
    have kind : 9#u64 % 4#u64 = ok 1#u64 := by cbv
    have number : 9#u64 / 4#u64 = ok 2#u64 := by cbv
    have base : 4#u64 * 0#u64 = ok 0#u64 := by cbv
    simp only [kind, number, base, add_eq 0#u64 1#u64 1#u64 (by decide),
      add_eq 2#u64 1#u64 3#u64 (by decide), bind_ok]
    cbv
  have names := (QuicStreamSpec.initial_machine_bounded start_initial).names
  have rep : NamesRep first start (9#u64.val % 4) := ⟨rfl, rfl⟩
  have plan : Prepared start 9#u64 false (.New outgoing) := by
    have h := prepare_spec first start 9#u64 false names rep
    change Names.prepare first false 9#u64 false ⦃ result => Prepared start 9#u64 false result ⦄ at h
    simpa only [planned, WP.spec_ok] using h
  have advanced := commit_prepared first start 9#u64 false outgoing names rep plan
  rw [committed, WP.spec_ok] at advanced
  have prepared := plan.2.2.2.2.2.2
  have goodChoice : choice.Valid := by simp [choice, QuicStreamSpec.Choice.Valid]
  have input : QuicStreamSpec.input choice start (.streamDataBlocked 9 0) =
      (QuicStreamSpec.openThrough start 9,
        [.deliver (.opened 1 false), .deliver (.opened 5 false), .deliver (.opened 9 false)]) := by
    have small : ¬ (0 : Nat) ≥ QuicStreamSpec.bound := by decide
    have live : start.closed = false := rfl
    have ignore : choice.ignoreUnopened = false := rfl
    have active : ¬ QuicStreamSpec.RetiredName start 9 false := plan.1
    change QuicStreamSpec.prepare start 9 false =
      .ok (QuicStreamSpec.openThrough start 9, QuicStreamSpec.initial start 9, _) at prepared
    simp [QuicStreamSpec.input, QuicStreamSpec.receiveFrame, live, small, ignore, prepared, active]
    rfl
  have step := QuicStreamSpec.MachineStep.receive (m := start)
    (f := .streamDataBlocked 9 0) goodChoice
  rw [input] at step
  refine ⟨made, rfl, planned, committed, ?_, ?_, ?_, rfl, advanced.2, step⟩
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull, outgoing,
      add_eq 1#u64 4#u64 5#u64 (by decide), bind_ok]
    cbv
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull,
      add_eq 5#u64 4#u64 9#u64 (by decide), bind_ok]
    cbv
  · simp only [Openings.Insts.Fictionet_coreSourceU64.next, Openings.pull,
      add_eq 9#u64 4#u64 13#u64 (by decide), bind_ok]
    cbv

theorem local_open_run :
    Names.open first false false .Bidi = ok (.Opened 0#u64, ⟨1#u64, 4#u64⟩) ∧
    ∃ next, NamesRep ⟨1#u64, 4#u64⟩ next 0 ∧
      QuicStreamSpec.MachineStep start (.open .bidi) [.deliver (.opened 0 true)] next := by
  have executed : Names.open first false false .Bidi = ok (.Opened 0#u64, ⟨1#u64, 4#u64⟩) := by
    have base : 4#u64 * 0#u64 = ok 0#u64 := by cbv
    simp only [Names.open, first, Bool.false_eq_true, ↓reduceIte, bind_ok, base,
      add_eq 0#u64 0#u64 0#u64 (by decide), add_eq 0#u64 1#u64 1#u64 (by decide)]
    cbv
  have rep : NamesRep first start (localKind start .Bidi) := ⟨rfl, rfl⟩
  have h := open_step first start .Bidi (QuicStreamSpec.initial_machine_bounded start_initial).names rep
  change Names.open first false false .Bidi ⦃ _ => _ ⦄ at h
  refine ⟨executed, ?_⟩
  simpa [executed, WP.spec_ok, localKind, direction, start, QuicStreamSpec.init] using h

def moreThanRows : QuicStreamSpec.Parameters :=
  { maxData := 0, bidiLocal := 0, bidiRemote := 0, uni := 0, streamsBidi := 17, streamsUni := 0 }
def wideStart : QuicStreamSpec.Machine := QuicStreamSpec.init false moreThanRows params

/-- With no bound on live rows (the default `liveCapacity`), a valid first frame
makes all seventeen peer streams live. This step uses no data-buffer capacity.
`seventeen_need_rows` is the same parameters on sixteen rows. -/
theorem seventeen_peer_rows :
    QuicStreamSpec.Initial wideStart ∧
    ∃ effects,
      QuicStreamSpec.MachineStep wideStart (.receive (.streamDataBlocked 65 0)) effects
        (QuicStreamSpec.openThrough wideStart 65) ∧
      (∀ emitted next,
        QuicStreamSpec.MachineStep wideStart (.receive (.streamDataBlocked 65 0)) emitted next →
          next = QuicStreamSpec.openThrough wideStart 65) ∧
      ∀ n ≤ 16, ((QuicStreamSpec.openThrough wideStart 65).streams (4 * n + 1)).isSome := by
  have localValid : moreThanRows.Valid := by
    constructor <;> decide
  have peerValid : params.Valid := by
    constructor <;> decide
  have configured : QuicStreamSpec.Configured moreThanRows 65536 65536 ⟨16, 65536, 16384, 65536⟩ := by
    unfold QuicStreamSpec.Configured ByteStream.Ownership.Limits.Valid
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have goodChoice : choice.Valid := by simp [choice, QuicStreamSpec.Choice.Valid]
  have prepared : QuicStreamSpec.prepare wideStart 65 false =
      .ok (QuicStreamSpec.openThrough wideStart 65, QuicStreamSpec.initial wideStart 65,
        QuicStreamSpec.opened wideStart 65) := by
    simp [QuicStreamSpec.prepare, wideStart, QuicStreamSpec.init,
      QuicStreamSpec.Local, QuicStreamSpec.initialNameLimit, QuicStreamSpec.bound, moreThanRows]
  have live : wideStart.closed = false := rfl
  have remote : QuicStreamSpec.Local wideStart 65 = false := rfl
  have small : ¬ (0 : Nat) ≥ QuicStreamSpec.bound := by decide
  have active : ¬ QuicStreamSpec.RetiredName wideStart 65 false := by
    simp [QuicStreamSpec.RetiredName, wideStart, QuicStreamSpec.init]
  have outcome (c : QuicStreamSpec.Choice) :
      (QuicStreamSpec.input c wideStart (.streamDataBlocked 65 0)).1 =
      QuicStreamSpec.openThrough wideStart 65 := by
    simp [QuicStreamSpec.input, QuicStreamSpec.receiveFrame, live, small, remote, prepared, active]
  refine ⟨⟨false, _, _, _, _, _, _, localValid, peerValid, by decide, configured, rfl⟩,
    (QuicStreamSpec.input choice wideStart (.streamDataBlocked 65 0)).2, ?_, ?_, ?_⟩
  · have taken := QuicStreamSpec.MachineStep.receive (m := wideStart)
      (f := .streamDataBlocked 65 0) goodChoice
    rwa [outcome choice] at taken
  · intro _ _ transition
    cases transition with
    | receive _ => exact outcome _
    | stream _ _ step _ _ _ => cases step
  · intro n through
    exact QuicStreamSpec.open_covers (show wideStart.nextNames (65 % 4) ≤ n from Nat.zero_le _)
      through

/-- RFC 9000 section 4.6: on sixteen live rows the same seventeen initial
streams are not valid parameters, so no connection starts with them. -/
theorem seventeen_need_rows :
    ¬ ({ moreThanRows with liveCapacity := fun _ => 16 } : QuicStreamSpec.Parameters).Valid := by
  intro valid
  exact absurd (valid.live 0 (by decide)) (by decide)

#print axioms peer_open_run
#print axioms local_open_run
#print axioms seventeen_peer_rows
#print axioms seventeen_need_rows

end QuicStreamNamesWitness
