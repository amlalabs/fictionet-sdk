import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.NextSent
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.Resent

/-! # The table writes of one `Conn::sent`

`Conn::sent` writes the flight table at most three times: the repair or
resend of data below SND.MAX (`Flight::repaired` or `Flight::retransmitted`),
the FIN packet (`Flight::record_fin`), and new data at or past SND.MAX
(`Flight::record`). Every other stage keeps the
table, the send positions and the agreed options. `sent_flight_trace` reads
those writes, in order, from a run. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerFlight

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The FIN write of one `Conn::sent`: none without FIN, `Flight::record_fin`
with the packet's length and whether it goes again otherwise. -/
inductive SentFinWrite (plan : output.Plan) (header : Usize) (repairs again : Bool)
    (before : flight.Flight E) : flight.Flight E → Prop
  | none (noFin : sentHasFin plan = 0#u64) : SentFinWrite plan header repairs again before before
  | recorded {packetLen : U64} {after : flight.Flight E} (fin : sentHasFin plan ≠ 0#u64)
      (length : plan.text + UScalar.cast .U64 header = ok packetLen)
      (run : flight.Flight.record_fin eR eM before packetLen repairs again = ok after) :
      SentFinWrite plan header repairs again before after

/-- What one `Conn::sent` does to the table and the send positions. `stored`
is the table after the repair or resend of old data, `finished` after the FIN
write, and `mid` the row the record of new data reads. -/
structure SentFlightTrace (before after : conn.Conn B E) (built : output.Built) (now : U64) :
    Prop where
  una : after.incarnation.send.una = before.incarnation.send.una
  iss : after.incarnation.send.iss = before.incarnation.send.iss
  agreed : after.incarnation.agreed = before.incarnation.agreed
  writes : ∃ (stored finished : flight.Flight E) (mid : conn.Conn B E) (dataEnd endSeq : U64),
    built.plan.seq + built.plan.text = ok dataEnd ∧
    endSeq.val = dataEnd.val + (sentHasSyn built.plan).val + (sentHasFin built.plan).val ∧
    SentRepairRun eR eM before built.plan stored ∧
    SentFinWrite eR eM built.plan built.header (sentRepairsFin before built.plan)
      (decide (built.plan.seq < before.incarnation.send.max)) stored finished ∧
    mid.flight = finished ∧
    mid.incarnation.send.una = before.incarnation.send.una ∧
    mid.incarnation.send.max = before.incarnation.send.max ∧
    SentFlightRecordRun eR eM before mid built.plan dataEnd endSeq now after.flight ∧
    after.incarnation.send.max = sentMaxSeq mid endSeq ∧
    after.incarnation.send.fin =
      (if sentHasFin built.plan = 0#u64 then before.incarnation.send.fin else .Sent dataEnd)

/-- A stage that keeps the table, the send positions and the agreed options. -/
private structure Kept (a b : conn.Conn B E) : Prop where
  flight : b.flight = a.flight
  send : b.incarnation.send = a.incarnation.send
  agreed : b.incarnation.agreed = a.incarnation.agreed

private theorem Kept.refl (a : conn.Conn B E) : Kept a a := ⟨rfl, rfl, rfl⟩

private theorem Kept.trans {a b c : conn.Conn B E} (first : Kept a b) (second : Kept b c) :
    Kept a c :=
  ⟨second.flight.trans first.flight, second.send.trans first.send,
    second.agreed.trans first.agreed⟩

private theorem Kept.of_eq {a b x : conn.Conn B E} (same : b = x) (kept : Kept a x) : Kept a b :=
  same ▸ kept

private theorem resent_kept {row out : conn.Conn B E} {start text prevMax : U64}
    (run : output.Conn.resent iR iM eR eM row start text prevMax = ok out) : Kept row out := by
  cases (resent_effect iR iM eR eM row start text prevMax out).mp run <;> exact ⟨rfl, rfl, rfl⟩

private theorem sent_cold_kept {row out : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now : U64}
    (run : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok out) :
    Kept row out :=
  Kept.of_eq (TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ run).1
    ⟨rfl, rfl, rfl⟩

/-- A segment without a SYN or FIN carries no FIN. -/
theorem hasFin_of_none {plan : output.Plan} (none : sentSynFin plan = 0#u8) :
    sentHasFin plan = 0#u64 := by
  unfold sentHasFin
  rw [none, arrive.FIN_eq]
  decide

private theorem hasSyn_of_none {plan : output.Plan} (none : sentSynFin plan = 0#u8) :
    sentHasSyn plan = 0#u64 := by
  unfold sentHasSyn
  rw [none, arrive.SYN_eq]
  decide

/-- **The table writes of a run of `Conn::sent`.** -/
theorem sent_flight_trace {before after : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM before built now = ok after) :
    SentFlightTrace eR eM before after built now := by
  match (sent_effect iR iM eR eM before built now after).mp run with
  | .mk (f0 := f0) (f1 := f1) (self1 := self1) (self2 := self2) (self3 := self3)
      (self4 := self4) (self5 := self5) (self6 := self6) (self7 := self7)
      (dataEnd := dataEnd) (endSeq := endSeq) (idle := idle) (timerChanged2 := changed)
      (repair_run := repair) (resend_run := resend) (idle_run := idleRun) (end_run := ends)
      (karn_run := karn) (flight_record_run := record) (skip_run := skip) (ack_run := ack)
      (retrans_run := retrans) (syn_fin_cold_run := cold) (tail_run := tail) =>
    have k1 : Kept { before with flight := f0, incarnation.wait_v6 := 0#u128 } self1 := by
      cases resend with
      | no_resend _ => exact .refl _
      | waits _ _ _ => exact .refl _
      | resent_text _ _ resent => exact resent_kept iR iM eR eM resent
      | resent_empty _ _ _ resent => exact resent_kept iR iM eR eM resent
    have k2 : Kept { before with flight := f0, incarnation.wait_v6 := 0#u128 } self2 := by
      cases idleRun with
      | off _ => exact k1
      | on _ sent =>
        rw [idle_sent_eq] at sent
        obtain rfl := ok_inj sent
        exact k1.trans ⟨rfl, rfl, rfl⟩
    have stage3 : built.plan.seq + built.plan.text = ok dataEnd ∧
        endSeq.val = dataEnd.val + (sentHasSyn built.plan).val + (sentHasFin built.plan).val ∧
        ∃ finished, SentFinWrite eR eM built.plan built.header
            (sentRepairsFin before built.plan)
            (decide (built.plan.seq < before.incarnation.send.max)) f0 finished ∧
          self3.flight = finished ∧
          self3.incarnation.send.una = before.incarnation.send.una ∧
          self3.incarnation.send.iss = before.incarnation.send.iss ∧
          self3.incarnation.send.max = before.incarnation.send.max ∧
          self3.incarnation.agreed = before.incarnation.agreed ∧
          self3.incarnation.send.fin =
            (if sentHasFin built.plan = 0#u64 then before.incarnation.send.fin
              else .Sent dataEnd) := by
      cases ends with
      | plain none added =>
        have noFin := hasFin_of_none none
        have noSyn := hasSyn_of_none none
        refine ⟨added, by rw [noFin, noSyn]; rfl, f0, .none noFin, k2.flight,
          congrArg conn.Sending.una k2.send, congrArg conn.Sending.iss k2.send,
          congrArg conn.Sending.max k2.send, k2.agreed, ?_⟩
        rw [ite_eq_left noFin]
        exact congrArg conn.Sending.fin k2.send
      | syn_only _ noFin added addSyn addFin =>
        have syn := Library.add_val addSyn
        have fin := Library.add_val addFin
        refine ⟨added, by omega, f0, .none noFin, k2.flight,
          congrArg conn.Sending.una k2.send, congrArg conn.Sending.iss k2.send,
          congrArg conn.Sending.max k2.send, k2.agreed, ?_⟩
        rw [ite_eq_left noFin]
        exact congrArg conn.Sending.fin k2.send
      | with_fin _ hasFin added length recorded finish addSyn addFin =>
        have syn := Library.add_val addSyn
        have fin := Library.add_val addFin
        have fields := (TcpLayerTopTimersBurstSent.after_fin_sent_fields iR iM eR eM _ _ finish).1
        rw [k2.flight] at recorded
        have unaKept := congrArg conn.Sending.una k2.send
        have issKept := congrArg conn.Sending.iss k2.send
        have maxKept := congrArg conn.Sending.max k2.send
        refine ⟨added, by omega, _, .recorded hasFin length recorded, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [fields]
        · rw [fields]
          exact unaKept
        · rw [fields]
          exact issKept
        · rw [fields]
          exact maxKept
        · rw [fields]
          exact k2.agreed
        · rw [fields, ite_eq_right hasFin]
    obtain ⟨added, endValue, finished, finWrite, flight3, una3, iss3, max3, agreed3, fin3⟩ := stage3
    have k4 : Kept self3 self4 := by
      cases karn with
      | skip _ => exact .refl _
      | karn _ applied =>
        exact Kept.of_eq
          (TcpLayerTopTimersBurstSent.sent_karn_fields iR iM eR eM _ _ _ _ _ _ applied)
          ⟨rfl, rfl, rfl⟩
    obtain ⟨_, rfl, -⟩ := TcpLayerTopTimersBurstSent.sent_skip_next skip
    have stage5 : self5.flight = f1 ∧
        self5.incarnation.send.una = self4.incarnation.send.una ∧
        self5.incarnation.send.iss = self4.incarnation.send.iss ∧
        self5.incarnation.send.max = sentMaxSeq self4 endSeq ∧
        self5.incarnation.send.fin = self4.incarnation.send.fin ∧
        self5.incarnation.agreed = self4.incarnation.agreed := by
      cases ack with
      | no_ack _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ack_syn _ _ offered =>
        rw [TcpLayerTopTimersBurstSent.offered_syn_fields iR iM eR eM _ _ _ offered]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | ack _ _ offered =>
        rw [TcpLayerTopTimersBurstSent.offered_fields iR iM eR eM _ _ _ offered]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨flight5, una5, iss5, max5, fin5, agreed5⟩ := stage5
    have k6 : Kept self5 self6 := by
      cases retrans with
      | skip _ => exact .refl _
      | empty _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | text_hot _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | @text_cold rto largest selfCold _ _ _ _ applied =>
        refine Kept.trans (b := selfCold) ?_ ⟨rfl, rfl, rfl⟩
        exact Kept.trans (b := sentWithLargest self5 largest) ⟨rfl, rfl, rfl⟩
          (sent_cold_kept iR iM eR eM applied)
    have k7 : Kept self6 self7 := by
      cases cold with
      | skip _ => exact .refl _
      | cold _ _ _ applied => exact sent_cold_kept iR iM eR eM applied
    have k9 : Kept self7 after := by
      match tail with
      | .mk (unsent := unsent) (self8 := self8) (self9 := self9) (moreText := moreText) _ armed settled _ =>
        have kp : Kept self7 (sentPersist self7 built.plan unsent now changed).1 := by
          unfold sentPersist
          repeat' split
          all_goals exact ⟨rfl, rfl, rfl⟩
        have k8 : Kept (sentPersist self7 built.plan unsent now changed).1 self8 := by
          cases armed with
          | off _ => exact ⟨rfl, rfl, rfl⟩
          | on _ arm =>
            rw [arm_idle_eq] at arm
            obtain rfl := ok_inj arm
            exact ⟨rfl, rfl, rfl⟩
        have k9 : Kept self8 self9 := by
          cases settled with
          | unchanged _ => exact .refl _
          | settle _ _ => exact ⟨rfl, rfl, rfl⟩
        have last : Kept self9 (sentFinalRow self9 moreText) := by
          unfold sentFinalRow
          split <;> exact ⟨rfl, rfl, rfl⟩
        exact ((kp.trans k8).trans k9).trans last
    have tailKept := (k6.trans k7).trans k9
    have una4 := (congrArg conn.Sending.una k4.send).trans una3
    have max4 := (congrArg conn.Sending.max k4.send).trans max3
    refine ⟨?_, ?_, ?_, f0, finished, self4, dataEnd, endSeq, added, endValue, repair, finWrite,
      k4.flight.trans flight3, una4, max4, ?_, ?_, ?_⟩
    · exact (congrArg conn.Sending.una tailKept.send).trans (una5.trans una4)
    · exact (congrArg conn.Sending.iss tailKept.send).trans
        (iss5.trans ((congrArg conn.Sending.iss k4.send).trans iss3))
    · exact tailKept.agreed.trans (agreed5.trans (k4.agreed.trans agreed3))
    · rw [tailKept.flight, flight5]
      exact record
    · exact (congrArg conn.Sending.max tailKept.send).trans max5
    · exact (congrArg conn.Sending.fin tailKept.send).trans
        (fin5.trans ((congrArg conn.Sending.fin k4.send).trans fin3))

end TcpLayerFlight
