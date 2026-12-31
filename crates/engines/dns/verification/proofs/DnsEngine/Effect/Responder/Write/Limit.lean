import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Write.Asked

/-! # `responder::write::limit`, the one place proofs read it

The largest reply a transport carries: over TCP `TCP_LIMIT` (a frame's 65,535
octets, RFC 1035 4.2.2); over UDP the smaller of what the requestor can take
(`asked`) and the server's longest reply `most`, at least 512 (RFC 6891
6.2.5). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The largest TCP reply, a frame's length field's largest value. -/
theorem TCP_LIMIT_eq : responder.write.TCP_LIMIT = 65535#usize := by
  unfold responder.write.TCP_LIMIT; rfl

theorem TCP_LIMIT_val : responder.write.TCP_LIMIT.val = 65535 := by
  rw [TCP_LIMIT_eq]; rfl

/-- A run of `limit`, stated with `asked`. -/
inductive LimitRun (q : responder.read.Query) (most : Std.U16) : responder.Transport → Std.Usize → Prop
  /-- Over UDP: the smaller of `asked` and `most`, at least 512. -/
  | udp {req n : Std.Usize} (ask : responder.write.asked q = ok req) (pick : n.val = min (max most.val 512) req.val) :
      LimitRun q most .Udp n
  /-- Over TCP: `TCP_LIMIT`. -/
  | tcp : LimitRun q most .Tcp responder.write.TCP_LIMIT

/-- The effect lemma of `limit`. -/
theorem limit_spec (on : responder.Transport) (q : responder.read.Query) (most : Std.U16) :
    responder.write.limit on q most ⦃ n => LimitRun q most on n ⦄ := by
  unfold responder.write.limit
  cases on with
  | Tcp => step*; exact .tcp
  | Udp =>
    obtain ⟨req, ask, -⟩ := Lib.ok_of_spec (asked_spec q)
    simp only [ask, bind_ok]
    split <;> step* <;> exact .udp ask (by scalar_tac)

end DnsEffect.Responder.Write
