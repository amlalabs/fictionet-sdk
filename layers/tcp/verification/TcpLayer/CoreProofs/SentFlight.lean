import TcpLayer.Effect.Flight.RetriesFin
import FictionetLayerTcp.Groups.output_Conn_resend_waits
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Flight.SmallestMss
import Library

/-! The flight repair and recording steps used by the effect of `Conn::sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Updated `send.max` after transmitting a segment ending at `endSeq`. -/
def sentMaxSeq (self4 : conn.Conn B E) (endSeq : U64) : U64 :=
  if endSeq > self4.incarnation.send.max then endSeq else self4.incarnation.send.max
/-- The path retry can go while the ordinary cursor is at SND.MAX and no
ordinary resend or fast recovery owns the next send. -/
abbrev sentRepairReady (self : conn.Conn B E) : Bool :=
  (self.flight.retry_end != 0#u64) &&
    decide (self.incarnation.send.next = self.incarnation.send.max) &&
    decide (self.incarnation.send.window > 0#u64) &&
    (match self.incarnation.resend with | .No => true | .First | .Lost => false) &&
    (match self.incarnation.congestion.recovery with | .Fast => false | .None | .Timeout => true)

/-- Whether `Conn::sent` repairs path-MTU data for `plan`. -/
def sentRepairCond (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  (decide (plan.seq < self.incarnation.send.max) && decide (plan.text > 0#u64)) &&
    sentRepairReady self

/-- The send began with pending FIN repair in the selected retry interval. -/
abbrev sentRepairsFin (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  decide (plan.seq < self.incarnation.send.max) &&
    (decide (plan.text > 0#u64) || (plan.flags &&& arrive.FIN) != 0#u8) &&
    sentRepairReady self && self.flight.retry_fin

/-- Stage 0 of `Conn::sent`: updating flight tracking on retransmitted bytes (path-MTU repair or ordinary retransmit). -/
inductive SentRepairRun (self : conn.Conn B E) (plan : output.Plan) : flight.Flight E → Prop
  | repaired {repEnd : U64} {f : flight.Flight E}
      (cond : sentRepairCond self plan = true) (end_ok : plan.seq + plan.text = ok repEnd)
      (repaired_ok : flight.Flight.repaired eR eM self.flight self.incarnation.send.una
        plan.seq repEnd self.incarnation.agreed.send_mss = ok f) :
      SentRepairRun self plan f
  | retransmitted {repEnd retxEnd : U64} {f : flight.Flight E}
      (before_max : plan.seq < self.incarnation.send.max) (has_text : plan.text > 0#u64)
      (no_repair : sentRepairCond self plan = false) (end_ok : plan.seq + plan.text = ok repEnd)
      (min_ok : seq.min64 repEnd self.incarnation.send.max = ok retxEnd)
      (retrans_ok : flight.Flight.retransmitted eR eM self.flight plan.seq retxEnd
        self.incarnation.send.una = ok f) :
      SentRepairRun self plan f
  | skip (no_retx : ¬ (plan.seq < self.incarnation.send.max ∧ plan.text > 0#u64)) :
      SentRepairRun self plan self.flight

/-- Stage 5 of `Conn::sent`: recording a newly-sent segment's packet size in the flight table. -/
inductive SentFlightRecordRun (self self4 : conn.Conn B E) (plan : output.Plan) (dataEnd endSeq : U64) : flight.Flight E → Prop
  | no_advance (le : ¬ (endSeq > self4.incarnation.send.max)) :
      SentFlightRecordRun self self4 plan dataEnd endSeq self4.flight
  | small_text (gt : endSeq > self4.incarnation.send.max) (small : ¬ (plan.text > 16#u64)) :
      SentFlightRecordRun self self4 plan dataEnd endSeq self4.flight
  | record_packet {f : flight.Flight E} (gt : endSeq > self4.incarnation.send.max)
      (big : plan.text > 16#u64) (fresh : plan.seq ≥ self.incarnation.send.max)
      (rec_ok : flight.Flight.record_packet eR eM self4.flight plan.seq dataEnd
        self4.incarnation.send.una plan.text = ok f) :
      SentFlightRecordRun self self4 plan dataEnd endSeq f
  | record_overlap {f : flight.Flight E} (gt : endSeq > self4.incarnation.send.max)
      (big : plan.text > 16#u64) (overlap : ¬ (plan.seq ≥ self.incarnation.send.max))
      (rec_ok : flight.Flight.record eR eM self4.flight self.incarnation.send.max dataEnd
        self4.incarnation.send.una = ok f) :
      SentFlightRecordRun self self4 plan dataEnd endSeq f

abbrev sentRepairExpr (self : conn.Conn B E) (plan : output.Plan) (dataEnd : U64) :
    Result (conn.Resend × conn.Agreed × congestion.Congestion × flight.Flight E × Bool) :=
    if plan.seq < self.incarnation.send.max
    then
      if plan.text > 0#u64
      then
        do
        let b ← flight.Flight.has_retry self.flight
        if b
        then
          if self.incarnation.send.next = self.incarnation.send.max
          then
            if self.incarnation.send.window > 0#u64
            then
              let (r1, b1) ←
                match self.incarnation.resend with
                | conn.Resend.No => ok (conn.Resend.No, true)
                | conn.Resend.First => ok (conn.Resend.First, false)
                | conn.Resend.Lost => ok (conn.Resend.Lost, false)
              let (a1, c1, f1, b2) ←
                if b1
                then
                  do
                  let (r2, b3) ←
                    match self.incarnation.congestion.recovery with
                    | congestion.Recovery.None =>
                      ok (congestion.Recovery.None, false)
                    | congestion.Recovery.Fast =>
                      ok (congestion.Recovery.Fast, true)
                    | congestion.Recovery.Timeout =>
                      ok (congestion.Recovery.Timeout, false)
                  let (a2, f2, b4) ←
                    if b3
                    then
                      do
                      let f3 ←
                        if plan.text > 0#u64
                        then
                          do
                          let i ←
                            seq.min64 dataEnd self.incarnation.send.max
                          flight.Flight.retransmitted
                            eR
                            eM self.flight
                            plan.seq i self.incarnation.send.una
                        else ok self.flight
                      ok (self.incarnation.agreed, f3, false)
                    else
                      do
                      let repairs_fin1 ←
                        flight.Flight.retries_fin self.flight
                      let (a3, f3) ←
                        if plan.text > 0#u64
                        then
                          do
                          let f4 ←
                            flight.Flight.repaired
                              eR
                              eM self.flight
                              self.incarnation.send.una plan.seq dataEnd
                              self.incarnation.agreed.send_mss
                          ok (self.incarnation.agreed, f4)
                        else ok (self.incarnation.agreed, self.flight)
                      ok (a3, f3, repairs_fin1)
                  ok (a2, { self.incarnation.congestion with recovery := r2 },
                    f2, b4)
                else
                  do
                  let f2 ←
                    if plan.text > 0#u64
                    then
                      do
                      let i ← seq.min64 dataEnd self.incarnation.send.max
                      flight.Flight.retransmitted eR
                        eM self.flight
                        plan.seq i self.incarnation.send.una
                    else ok self.flight
                  ok (self.incarnation.agreed, self.incarnation.congestion, f2,
                    false)
              ok (r1, a1, c1, f1, b2)
            else
              let f1 ←
                if plan.text > 0#u64
                then
                  do
                  let i ← seq.min64 dataEnd self.incarnation.send.max
                  flight.Flight.retransmitted eR
                    eM self.flight plan.seq i
                    self.incarnation.send.una
                else ok self.flight
              ok (self.incarnation.resend, self.incarnation.agreed,
                self.incarnation.congestion, f1, false)
          else
            let f1 ←
              if plan.text > 0#u64
              then
                do
                let i ← seq.min64 dataEnd self.incarnation.send.max
                flight.Flight.retransmitted eR
                  eM self.flight plan.seq i
                  self.incarnation.send.una
              else ok self.flight
            ok (self.incarnation.resend, self.incarnation.agreed,
              self.incarnation.congestion, f1, false)
        else
          let f1 ←
            if plan.text > 0#u64
            then
              do
              let i ← seq.min64 dataEnd self.incarnation.send.max
              flight.Flight.retransmitted eR
                eM self.flight plan.seq i
                self.incarnation.send.una
            else ok self.flight
          ok (self.incarnation.resend, self.incarnation.agreed,
            self.incarnation.congestion, f1, false)
      else
        do
        let i ← lift (plan.flags &&& arrive.FIN)
        if i != 0#u8
        then
          let b ← flight.Flight.has_retry self.flight
          if b
          then
            if self.incarnation.send.next = self.incarnation.send.max
            then
              if self.incarnation.send.window > 0#u64
              then
                let (r1, b1) ←
                  match self.incarnation.resend with
                  | conn.Resend.No => ok (conn.Resend.No, true)
                  | conn.Resend.First => ok (conn.Resend.First, false)
                  | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                let (a1, c1, f1, b2) ←
                  if b1
                  then
                    do
                    let (r2, b3) ←
                      match self.incarnation.congestion.recovery with
                      | congestion.Recovery.None =>
                        ok (congestion.Recovery.None, false)
                      | congestion.Recovery.Fast =>
                        ok (congestion.Recovery.Fast, true)
                      | congestion.Recovery.Timeout =>
                        ok (congestion.Recovery.Timeout, false)
                    let (a2, f2, b4) ←
                      if b3
                      then
                        do
                        let f3 ←
                          if plan.text > 0#u64
                          then
                            do
                            let i1 ←
                              seq.min64 dataEnd self.incarnation.send.max
                            flight.Flight.retransmitted
                              eR
                              eM self.flight
                              plan.seq i1 self.incarnation.send.una
                          else ok self.flight
                        ok (self.incarnation.agreed, f3, false)
                      else
                        do
                        let repairs_fin1 ←
                          flight.Flight.retries_fin self.flight
                        let (a3, f3) ←
                          if plan.text > 0#u64
                          then
                            do
                            let f4 ←
                              flight.Flight.repaired
                                eR
                                eM self.flight
                                self.incarnation.send.una plan.seq
                                dataEnd self.incarnation.agreed.send_mss
                            ok (self.incarnation.agreed, f4)
                          else ok (self.incarnation.agreed, self.flight)
                        ok (a3, f3, repairs_fin1)
                    ok (a2,
                      { self.incarnation.congestion with recovery := r2 }, f2,
                      b4)
                  else
                    do
                    let f2 ←
                      if plan.text > 0#u64
                      then
                        do
                        let i1 ← seq.min64 dataEnd self.incarnation.send.max
                        flight.Flight.retransmitted
                          eR
                          eM self.flight
                          plan.seq i1 self.incarnation.send.una
                      else ok self.flight
                    ok (self.incarnation.agreed, self.incarnation.congestion,
                      f2, false)
                ok (r1, a1, c1, f1, b2)
              else
                let f1 ←
                  if plan.text > 0#u64
                  then
                    do
                    let i1 ← seq.min64 dataEnd self.incarnation.send.max
                    flight.Flight.retransmitted eR
                      eM self.flight plan.seq
                      i1 self.incarnation.send.una
                  else ok self.flight
                ok (self.incarnation.resend, self.incarnation.agreed,
                  self.incarnation.congestion, f1, false)
            else
              let f1 ←
                if plan.text > 0#u64
                then
                  do
                  let i1 ← seq.min64 dataEnd self.incarnation.send.max
                  flight.Flight.retransmitted eR
                    eM self.flight plan.seq i1
                    self.incarnation.send.una
                else ok self.flight
              ok (self.incarnation.resend, self.incarnation.agreed,
                self.incarnation.congestion, f1, false)
          else
            let f1 ←
              if plan.text > 0#u64
              then
                do
                let i1 ← seq.min64 dataEnd self.incarnation.send.max
                flight.Flight.retransmitted eR
                  eM self.flight plan.seq i1
                  self.incarnation.send.una
              else ok self.flight
            ok (self.incarnation.resend, self.incarnation.agreed,
              self.incarnation.congestion, f1, false)
        else
          ok (self.incarnation.resend, self.incarnation.agreed,
            self.incarnation.congestion, self.flight, false)
    else
      ok (self.incarnation.resend, self.incarnation.agreed,
        self.incarnation.congestion, self.flight, false)

abbrev sentFlightRecordExpr (self self4 : conn.Conn B E) (plan : output.Plan) (dataEnd endSeq : U64) :
    Result (U64 × flight.Flight E) :=
  if endSeq > self4.incarnation.send.max then do
    let i3 ← flight.SMALLEST_MSS
    let f2 ← if plan.text > i3 then
        if plan.seq ≥ self.incarnation.send.max then
          flight.Flight.record_packet eR eM self4.flight plan.seq dataEnd self4.incarnation.send.una plan.text
        else flight.Flight.record eR eM self4.flight self.incarnation.send.max dataEnd self4.incarnation.send.una
      else ok self4.flight
    ok (endSeq, f2)
  else ok (self4.incarnation.send.max, self4.flight)

/-- The send repair expression keeps resend, agreement and congestion unchanged.
Its only state update comes from the selected flight-table operation. -/
theorem sentRepairExpr_eq (self : conn.Conn B E) (plan : output.Plan) (dataEnd : U64) :
    sentRepairExpr eR eM self plan dataEnd =
      if plan.seq < self.incarnation.send.max ∧ plan.text > 0#u64 then do
        let tracked ← if sentRepairCond self plan = true then
          flight.Flight.repaired eR eM self.flight self.incarnation.send.una
            plan.seq dataEnd self.incarnation.agreed.send_mss
        else do
          let stop ← seq.min64 dataEnd self.incarnation.send.max
          flight.Flight.retransmitted eR eM self.flight plan.seq stop self.incarnation.send.una
        ok (self.incarnation.resend, self.incarnation.agreed, self.incarnation.congestion,
          tracked, sentRepairsFin self plan)
      else ok (self.incarnation.resend, self.incarnation.agreed, self.incarnation.congestion,
        self.flight, sentRepairsFin self plan) := by
  have unchanged {mode : congestion.Recovery}
      (recovery : self.incarnation.congestion.recovery = mode) :
      { self.incarnation.congestion with recovery := mode } = self.incarnation.congestion := by
    rw [← recovery]
  by_cases before : plan.seq < self.incarnation.send.max
  · by_cases text : plan.text > 0#u64
    case' neg =>
      by_cases fin : ((plan.flags &&& arrive.FIN) != 0#u8) = true
      case' pos => simp at fin
      case neg =>
        simp at fin
        simp [sentRepairExpr, sentRepairsFin, before, text, fin, lift, bind_ok]
    all_goals
      by_cases pending : self.flight.retry_end != 0#u64
      · by_cases next : self.incarnation.send.next = self.incarnation.send.max
        · by_cases window : self.incarnation.send.window > 0#u64
          · cases resend : self.incarnation.resend <;>
              cases recovery : self.incarnation.congestion.recovery <;>
              simp [sentRepairExpr, sentRepairCond, sentRepairReady, sentRepairsFin, flight_has_retry_eq,
                flight_retries_fin_eq, lift, bind_ok, uncurry_apply_pair, unchanged recovery, *]
          · simp [sentRepairExpr, sentRepairCond, sentRepairReady, sentRepairsFin, flight_has_retry_eq,
              lift, bind_ok, *]
        · simp [sentRepairExpr, sentRepairCond, sentRepairReady, sentRepairsFin, flight_has_retry_eq,
            lift, bind_ok, *]
      · simp [sentRepairExpr, sentRepairCond, sentRepairReady, sentRepairsFin, flight_has_retry_eq,
          lift, bind_ok, *]
  · simp [sentRepairExpr, sentRepairsFin, before]

theorem sent_repair_step_to_run {self : conn.Conn B E} {plan : output.Plan} {dataEnd : U64}
    {r : conn.Resend} {a : conn.Agreed} {c : congestion.Congestion} {f : flight.Flight E} {fin : Bool}
    (hde : plan.seq + plan.text = ok dataEnd)
    (h : sentRepairExpr eR eM self plan dataEnd = ok (r, a, c, f, fin)) :
    r = self.incarnation.resend ∧ a = self.incarnation.agreed ∧ c = self.incarnation.congestion ∧
      SentRepairRun eR eM self plan f ∧ fin = sentRepairsFin self plan := by
  rw [sentRepairExpr_eq] at h
  by_cases retransmit : plan.seq < self.incarnation.send.max ∧ plan.text > 0#u64
  · rw [ite_eq_left retransmit] at h
    obtain ⟨tracked, step, result⟩ := Library.bind_ok_inv h
    simp only [Result.ok.injEq, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := result
    by_cases repair : sentRepairCond self plan = true
    · rw [ite_eq_left repair] at step
      exact ⟨rfl, rfl, rfl, .repaired repair hde step, rfl⟩
    · rw [ite_eq_right repair] at step
      obtain ⟨stop, minimum, tracked⟩ := Library.bind_ok_inv step
      obtain ⟨before, text⟩ := retransmit
      exact ⟨rfl, rfl, rfl, .retransmitted before text (Bool.eq_false_iff.mpr repair)
        hde minimum tracked, rfl⟩
  · rw [ite_eq_right retransmit] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, .skip retransmit, rfl⟩

theorem sent_repair_step_of_run {self : conn.Conn B E} {plan : output.Plan} {dataEnd : U64}
    {f : flight.Flight E} (hde : plan.seq + plan.text = ok dataEnd)
    (h : SentRepairRun eR eM self plan f) :
    sentRepairExpr eR eM self plan dataEnd =
      ok (self.incarnation.resend, self.incarnation.agreed, self.incarnation.congestion,
        f, sentRepairsFin self plan) := by
  rw [sentRepairExpr_eq]
  match h with
  | .repaired condition added repaired =>
    obtain rfl := Library.ok_inj (hde.symm.trans added)
    have resend : plan.seq < self.incarnation.send.max ∧ plan.text > 0#u64 := by
      simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at condition
      exact condition.1
    rw [ite_eq_left resend]
    simp only [condition, ↓reduceIte, repaired, bind_ok]
  | .retransmitted before text ordinary added minimum tracked =>
    obtain rfl := Library.ok_inj (hde.symm.trans added)
    simp only [before, text, and_self, ↓reduceIte, ordinary, Bool.false_eq_true, minimum,
      bind_ok, tracked]
  | .skip noRetransmit => rw [ite_eq_right noRetransmit]

/-- The recording stage uses the fixed minimum packet size for retained groups. -/
theorem sentFlightRecordExpr_eq (self self4 : conn.Conn B E) (plan : output.Plan)
    (dataEnd endSeq : U64) :
    sentFlightRecordExpr eR eM self self4 plan dataEnd endSeq =
      if endSeq > self4.incarnation.send.max then do
        let tracked ←
          if plan.text > 16#u64 then
            if plan.seq ≥ self.incarnation.send.max then
              flight.Flight.record_packet eR eM self4.flight plan.seq dataEnd
                self4.incarnation.send.una plan.text
            else
              flight.Flight.record eR eM self4.flight self.incarnation.send.max dataEnd
                self4.incarnation.send.una
          else ok self4.flight
        ok (endSeq, tracked)
      else ok (self4.incarnation.send.max, self4.flight) := by
  simp only [sentFlightRecordExpr, flight_smallest_mss_eq, bind_ok]

theorem sent_flight_record_to_run {self self4 : conn.Conn B E} {plan : output.Plan}
    {dataEnd endSeq maxOut : U64} {f1 : flight.Flight E}
    (h : sentFlightRecordExpr eR eM self self4 plan dataEnd endSeq = ok (maxOut, f1)) :
    maxOut = sentMaxSeq self4 endSeq ∧ SentFlightRecordRun eR eM self self4 plan dataEnd endSeq f1 := by
  rw [sentFlightRecordExpr_eq] at h
  by_cases hgt : endSeq > self4.incarnation.send.max
  · simp only [hgt, ↓reduceIte, sentMaxSeq] at h ⊢
    by_cases hbig : plan.text > 16#u64
    · simp only [hbig, ↓reduceIte] at h
      by_cases hfr : plan.seq ≥ self.incarnation.send.max
      · simp only [hfr, ↓reduceIte] at h; obtain ⟨f2, hf2, hok⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact ⟨rfl, .record_packet hgt hbig hfr hf2⟩
      · simp only [hfr, ↓reduceIte] at h; obtain ⟨f2, hf2, hok⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact ⟨rfl, .record_overlap hgt hbig hfr hf2⟩
    · simp only [hbig, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .small_text hgt hbig⟩
  · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, sentMaxSeq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .no_advance hgt⟩

theorem sent_flight_record_of_run {self self4 : conn.Conn B E} {plan : output.Plan}
    {dataEnd endSeq : U64} {f1 : flight.Flight E}
    (h : SentFlightRecordRun eR eM self self4 plan dataEnd endSeq f1) :
    sentFlightRecordExpr eR eM self self4 plan dataEnd endSeq = ok (sentMaxSeq self4 endSeq, f1) := by
  rw [sentFlightRecordExpr_eq]
  match h with
  | .no_advance hle => simp only [hle, ↓reduceIte, sentMaxSeq]
  | .small_text hgt hsm => simp only [hgt, ↓reduceIte, bind_ok, hsm, sentMaxSeq]
  | .record_packet hgt hbig hfr hf2 => simp only [hgt, ↓reduceIte, bind_ok, hbig, hfr, hf2, sentMaxSeq]
  | .record_overlap hgt hbig hov hf2 => simp only [hgt, ↓reduceIte, bind_ok, hbig, hov, hf2, sentMaxSeq]

end TcpEffect
