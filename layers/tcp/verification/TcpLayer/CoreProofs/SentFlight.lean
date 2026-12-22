import TcpLayer.Effect.Flight.RetriesFin
import FictionetLayerTcp.Groups.output_Conn_resend_waits
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Flight.SmallestMss
import Library
import FictionetLayerTcp.Groups.output_Conn_sent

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

end TcpEffect
