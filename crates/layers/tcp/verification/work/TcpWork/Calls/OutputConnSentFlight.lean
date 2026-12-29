import FictionetLayerTcpCounted.output_Conn_resent
import FictionetLayerTcpCounted.arrive_FIN
import FictionetLayerTcpCounted.output_Conn_after_fin_sent
import FictionetLayerTcpCounted.output_Conn_sent_karn
import TcpWork.RunSplit

/-! # The calls `output.Conn.sent` makes that keep the tables

`resent`, `idle_sent`, `after_fin_sent` and `sent_karn` change other fields
of the row: the flight table and the scoreboard they answer are the ones they were given. The
work of `sent`'s recording, after them, reads this. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

theorem output.Conn.resent_tables (self : conn.Conn B E) (start text max : Std.U64)
    {r : conn.Conn B E} {c : Nat}
    (h : (output.Conn.resent i1 i2 i3 i4 self start text max).run = ok (r, c)) :
    r.flight.len.val = self.flight.len.val ∧ r.sacked.len.val = self.sacked.len.val := by
  unfold output.Conn.resent at h
  run_walk h
  all_goals run_leaf h

theorem alive.Conn.idle_sent_tables (self : conn.Conn B E) (plan : output.Plan) (now : Std.U64)
    {r : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.idle_sent i1 i2 i3 i4 self plan now).run = ok (r, c)) :
    r.flight.len.val = self.flight.len.val ∧ r.sacked.len.val = self.sacked.len.val := by
  unfold alive.Conn.idle_sent at h
  run_walk h
  all_goals run_leaf h

theorem output.Conn.after_fin_sent_tables (self : conn.Conn B E) {r : conn.Conn B E} {c : Nat}
    (h : (output.Conn.after_fin_sent i1 i2 i3 i4 self).run = ok (r, c)) :
    r.flight.len.val = self.flight.len.val ∧ r.sacked.len.val = self.sacked.len.val := by
  unfold output.Conn.after_fin_sent at h
  run_walk h
  all_goals run_leaf h

theorem output.Conn.sent_karn_tables (self : conn.Conn B E) (start «end» max now : Std.U64)
    {r : conn.Conn B E} {c : Nat}
    (h : (output.Conn.sent_karn i1 i2 i3 i4 self start «end» max now).run = ok (r, c)) :
    r.flight.len.val = self.flight.len.val ∧ r.sacked.len.val = self.sacked.len.val := by
  unfold output.Conn.sent_karn at h
  run_walk h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
